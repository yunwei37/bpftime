/* SPDX-License-Identifier: MIT
 *
 * Copyright (c) 2026, bpftime contributors
 * All rights reserved.
 */
#ifndef BPFTIME_SHM_REGION_HPP
#define BPFTIME_SHM_REGION_HPP

// NCCL-style per-object flat POSIX shared memory: one named region per
// ring/perf object, shm_open + ftruncate + mmap at offset 0, with no
// allocator, offset pointer or third-party dependency.
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__linux__)
#include <dirent.h>
#endif

namespace bpftime
{

// Longest region name including NUL. shm_open names start with '/'; the
// generated "/bpft_<8 hex>_<kind>_<id>" names stay within Darwin's 31-byte
// PSHMNAMLEN.
constexpr size_t SHM_REGION_NAME_CAP = 32;
constexpr size_t SHM_REGION_CACHE_SLOTS = 1024;

inline uint32_t shm_region_fnv1a(const char *s) noexcept
{
	uint32_t h = 2166136261u;
	for (const char *p = s ? s : ""; *p; ++p) {
		h ^= static_cast<uint8_t>(*p);
		h *= 16777619u;
	}
	return h;
}

// Deterministic per-object name, so every process maps the same segment
// without any handshake.
inline int shm_region_build_name(char *out, size_t cap, const char *base,
				 const char *kind, uint32_t id) noexcept
{
	const int n =
		snprintf(out, cap, "/bpft_%08x_%s_%u", shm_region_fnv1a(base),
			 kind, static_cast<unsigned>(id));
	return (n < 0 || static_cast<size_t>(n) >= cap) ? -ENAMETOOLONG : 0;
}

// Create a zero-filled segment; a stale object from a crashed holder (EEXIST)
// is unlinked and recreated. errno is read but never assigned.
inline void *shm_region_create(const char *name, size_t size) noexcept
{
	int fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
	if (fd < 0) {
		if (errno != EEXIST ||
		    (shm_unlink(name) != 0 && errno != ENOENT))
			return MAP_FAILED;
		fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC,
			      0666);
		if (fd < 0)
			return MAP_FAILED;
	}
	if (ftruncate(fd, static_cast<off_t>(size)) != 0) {
		close(fd);
		(void)shm_unlink(name);
		return MAP_FAILED;
	}
	void *p =
		mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	close(fd);
	if (p == MAP_FAILED)
		(void)shm_unlink(name);
	return p;
}

// Map an existing segment.
inline void *shm_region_map(const char *name, size_t size) noexcept
{
	const int fd = shm_open(name, O_RDWR | O_CLOEXEC, 0666);
	if (fd < 0)
		return MAP_FAILED;
	void *p =
		mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	close(fd);
	return p;
}

// Process-local fixed-size zero-heap mapping table. The SHM-resident owner is
// a stable anchor: first touch maps the region, later touches reuse it. It is
// trivially destructible; the OS reclaims the mappings at process exit.
struct shm_region_cache_entry {
	const void *owner = nullptr;
	void *base = nullptr;
	size_t size = 0;
	// FNV-1a of the name: one integer compare rejects an owner address
	// reused for another region after a crashed or removed holder.
	uint32_t name_hash = 0;
};

inline shm_region_cache_entry g_shm_region_cache[SHM_REGION_CACHE_SLOTS];

inline shm_region_cache_entry *shm_region_slot(const void *owner,
					       bool occupy) noexcept
{
	size_t idx = (reinterpret_cast<uintptr_t>(owner) >> 4) &
		     (SHM_REGION_CACHE_SLOTS - 1);
	for (size_t probe = 0; probe < SHM_REGION_CACHE_SLOTS; ++probe) {
		auto &e = g_shm_region_cache[idx];
		if (e.owner == owner || (occupy && e.owner == nullptr))
			return &e;
		idx = (idx + 1) & (SHM_REGION_CACHE_SLOTS - 1);
	}
	return nullptr;
}

inline void *shm_region_cache_get(const void *owner,
				  uint32_t expected_hash) noexcept
{
	auto *e = shm_region_slot(owner, false);
	return (e != nullptr && e->owner == owner &&
		e->name_hash == expected_hash) ?
		       e->base :
		       nullptr;
}

// Map (create=true creates, false opens) and publish one region for owner.
// First creation is serialized by the caller (map-init or the perf robust
// lock), so a same-owner slot only holds a stale mapping to reclaim.
inline int shm_region_attach(const void *owner, const char *name, size_t size,
			     bool create) noexcept
{
	auto *e = shm_region_slot(owner, true);
	if (e == nullptr)
		return -ENOMEM;
	const uint32_t h = shm_region_fnv1a(name);
	if (e->owner == owner && e->name_hash == h)
		return 0;
	if (e->base != nullptr)
		(void)munmap(e->base, e->size);
	*e = shm_region_cache_entry{};
	void *base = create ? shm_region_create(name, size) :
			      shm_region_map(name, size);
	if (base == MAP_FAILED)
		return -errno;
	e->owner = owner;
	e->base = base;
	e->size = size;
	e->name_hash = h;
	return 0;
}

// Drop the process-local mapping and unlink the named object.
inline void shm_region_detach(const void *owner, const char *name) noexcept
{
	auto *e = shm_region_slot(owner, false);
	if (e == nullptr || e->owner != owner)
		return;
	if (e->base != nullptr)
		(void)munmap(e->base, e->size);
	*e = shm_region_cache_entry{};
	if (name != nullptr && name[0] != '\0')
		(void)shm_unlink(name);
}

// Return the mapping, lazily opening the named segment on first touch.
inline void *shm_region_get_or_open(const void *owner, const char *name,
				    uint32_t hash, size_t size) noexcept
{
	if (void *p = shm_region_cache_get(owner, hash))
		return p;
	if (name[0] == '\0' || shm_region_attach(owner, name, size, false))
		return nullptr;
	return shm_region_cache_get(owner, hash);
}

// True when [addr, addr + len) is inside a mapped region of this process, so
// syscall emulation swallows interior munmap calls.
inline bool shm_region_cache_contains(const void *addr, size_t len) noexcept
{
	const auto a = reinterpret_cast<uintptr_t>(addr);
	for (const auto &e : g_shm_region_cache) {
		if (e.owner == nullptr)
			continue;
		const auto base = reinterpret_cast<uintptr_t>(e.base);
		if (a >= base && a + len <= base + e.size)
			return true;
	}
	return false;
}

#if defined(__linux__)
// Best-effort unlink of every /dev/shm region of one session's base name.
// Live mappings stay valid after unlink; missing files and races are ignored.
inline void shm_region_sweep_base(const char *base) noexcept
{
	DIR *dir = opendir("/dev/shm");
	if (dir == nullptr)
		return;
	char prefix[SHM_REGION_NAME_CAP];
	if (snprintf(prefix, sizeof(prefix), "/bpft_%08x_",
		     shm_region_fnv1a(base)) <= 0) {
		(void)closedir(dir);
		return;
	}
	// Directory entries omit the leading '/' that shm_unlink requires.
	const char *dir_prefix = prefix + 1;
	const size_t prefix_len = strlen(dir_prefix);
	while (dirent *entry = readdir(dir)) {
		if (strncmp(entry->d_name, dir_prefix, prefix_len) != 0)
			continue;
		char named[SHM_REGION_NAME_CAP];
		const int n =
			snprintf(named, sizeof(named), "/%s", entry->d_name);
		if (n > 0 && static_cast<size_t>(n) < sizeof(named))
			(void)shm_unlink(named);
	}
	(void)closedir(dir);
}
#else
inline void shm_region_sweep_base(const char *) noexcept
{
}
#endif

} // namespace bpftime

#endif // BPFTIME_SHM_REGION_HPP
