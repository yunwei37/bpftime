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
#include <atomic>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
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
// is unlinked and recreated. *stamp receives the new file's inode, which
// identifies this creation. errno is read but never assigned.
inline void *shm_region_create(const char *name, size_t size,
			       uint64_t *stamp) noexcept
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
	struct stat st;
	if (ftruncate(fd, static_cast<off_t>(size)) != 0 ||
	    fstat(fd, &st) != 0) {
		close(fd);
		(void)shm_unlink(name);
		return MAP_FAILED;
	}
	void *p =
		mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	close(fd);
	if (p == MAP_FAILED)
		(void)shm_unlink(name);
	else
		*stamp = static_cast<uint64_t>(st.st_ino);
	return p;
}

// Map an existing segment, only if it is the creation identified by stamp
// and at least size bytes long: a recreated or shrunk file is never mapped.
inline void *shm_region_map(const char *name, size_t size,
			    uint64_t stamp) noexcept
{
	const int fd = shm_open(name, O_RDWR | O_CLOEXEC, 0666);
	if (fd < 0)
		return MAP_FAILED;
	struct stat st;
	if (fstat(fd, &st) != 0 || static_cast<uint64_t>(st.st_ino) != stamp ||
	    st.st_size < static_cast<off_t>(size)) {
		close(fd);
		return MAP_FAILED;
	}
	void *p =
		mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	close(fd);
	return p;
}

// Process-local fixed-size zero-heap mapping table, keyed by the SHM-resident
// owner plus the creation stamp the owner records, so an object recreated at
// a reused address never reuses the old (unlinked, maybe smaller) mapping.
// Each slot is a seqlock: seq is odd while one thread, which won the CAS,
// rewrites it; readers never block and retry nothing, they just skip a slot
// that is being rewritten. A published mapping is unmapped only by detach of
// its owner or when its stamp is stale (its owner object was destroyed), so
// concurrent first touches never unmap a mapping another thread is using.
// Trivially destructible; the OS reclaims the mappings at process exit.
struct shm_region_cache_entry {
	std::atomic<uint32_t> seq{ 0 };
	std::atomic<const void *> owner{ nullptr };
	std::atomic<uint64_t> stamp{ 0 };
	std::atomic<void *> base{ nullptr };
	std::atomic<size_t> size{ 0 };
};

struct shm_region_slot_view {
	uint32_t seq;
	const void *owner;
	uint64_t stamp;
	void *base;
	size_t size;
};

inline shm_region_cache_entry g_shm_region_cache[SHM_REGION_CACHE_SLOTS];

inline size_t shm_region_home(const void *owner) noexcept
{
	return (reinterpret_cast<uintptr_t>(owner) >> 4) &
	       (SHM_REGION_CACHE_SLOTS - 1);
}

// Consistent snapshot of a slot; false while a writer holds it.
inline bool shm_region_read_slot(const shm_region_cache_entry &e,
				 shm_region_slot_view &v) noexcept
{
	v.seq = e.seq.load(std::memory_order_acquire);
	if (v.seq & 1u)
		return false;
	v.owner = e.owner.load(std::memory_order_relaxed);
	v.stamp = e.stamp.load(std::memory_order_relaxed);
	v.base = e.base.load(std::memory_order_relaxed);
	v.size = e.size.load(std::memory_order_relaxed);
	std::atomic_thread_fence(std::memory_order_acquire);
	return e.seq.load(std::memory_order_relaxed) == v.seq;
}

// Exclusively rewrite a slot whose snapshot is v; false if it changed.
inline bool shm_region_write_slot(shm_region_cache_entry &e,
				  const shm_region_slot_view &v,
				  const void *owner, uint64_t stamp, void *base,
				  size_t size) noexcept
{
	uint32_t expected = v.seq;
	if (!e.seq.compare_exchange_strong(expected, v.seq + 1,
					   std::memory_order_acquire,
					   std::memory_order_relaxed))
		return false;
	std::atomic_thread_fence(std::memory_order_release);
	e.owner.store(owner, std::memory_order_relaxed);
	e.stamp.store(stamp, std::memory_order_relaxed);
	e.base.store(base, std::memory_order_relaxed);
	e.size.store(size, std::memory_order_relaxed);
	e.seq.store(v.seq + 2, std::memory_order_release);
	return true;
}

inline void *shm_region_cache_get(const void *owner, uint64_t stamp) noexcept
{
	size_t idx = shm_region_home(owner);
	for (size_t probe = 0; probe < SHM_REGION_CACHE_SLOTS; ++probe) {
		shm_region_slot_view v;
		if (shm_region_read_slot(g_shm_region_cache[idx], v) &&
		    v.owner == owner && v.stamp == stamp)
			return v.base;
		idx = (idx + 1) & (SHM_REGION_CACHE_SLOTS - 1);
	}
	return nullptr;
}

// Publish a fresh mapping for (owner, stamp) and return the mapping to use.
// If another thread published the same creation first, the fresh mapping,
// which nobody else has seen, is unmapped and the winner's is returned.
inline void *shm_region_publish(const void *owner, uint64_t stamp, void *base,
				size_t size) noexcept
{
	size_t idx = shm_region_home(owner);
	for (size_t probe = 0; probe < SHM_REGION_CACHE_SLOTS;) {
		auto &e = g_shm_region_cache[idx];
		shm_region_slot_view v;
		if (shm_region_read_slot(e, v)) {
			if (v.owner == owner && v.stamp == stamp) {
				(void)munmap(base, size);
				return v.base;
			}
			// Empty, or a stale creation of a destroyed owner.
			if (v.owner == nullptr || v.owner == owner) {
				if (!shm_region_write_slot(e, v, owner, stamp,
							   base, size))
					continue; // slot changed: re-read it
				if (v.base != nullptr)
					(void)munmap(v.base, v.size);
				return base;
			}
		}
		idx = (idx + 1) & (SHM_REGION_CACHE_SLOTS - 1);
		++probe;
	}
	(void)munmap(base, size);
	return nullptr;
}

// Map (create=true creates and stores its stamp, false opens the creation
// named by *stamp) and publish one region for owner. Returns the mapping, or
// nullptr with *err set to a negative errno.
inline void *shm_region_attach(const void *owner, const char *name, size_t size,
			       bool create, uint64_t *stamp, int *err) noexcept
{
	uint64_t created = 0;
	void *base = create ? shm_region_create(name, size, &created) :
			      shm_region_map(name, size, *stamp);
	if (base == MAP_FAILED) {
		*err = errno != 0 ? -errno : -EIO;
		return nullptr;
	}
	void *mapped = shm_region_publish(owner, create ? created : *stamp,
					  base, size);
	if (mapped == nullptr) {
		*err = -ENOMEM;
		if (create)
			(void)shm_unlink(name);
		return nullptr;
	}
	if (create)
		*stamp = created;
	*err = 0;
	return mapped;
}

// Drop every process-local mapping of owner and unlink the named object.
inline void shm_region_detach(const void *owner, const char *name) noexcept
{
	for (auto &e : g_shm_region_cache) {
		shm_region_slot_view v;
		while (shm_region_read_slot(e, v) && v.owner == owner) {
			if (shm_region_write_slot(e, v, nullptr, 0, nullptr,
						  0)) {
				(void)munmap(v.base, v.size);
				break;
			}
		}
	}
	if (name != nullptr && name[0] != '\0')
		(void)shm_unlink(name);
}

// Return the mapping of the creation named by stamp, lazily opening the named
// segment on first touch.
inline void *shm_region_get_or_open(const void *owner, const char *name,
				    uint64_t stamp, size_t size) noexcept
{
	if (void *p = shm_region_cache_get(owner, stamp))
		return p;
	if (name[0] == '\0' || stamp == 0)
		return nullptr;
	int err = 0;
	return shm_region_attach(owner, name, size, false, &stamp, &err);
}

// True when [addr, addr + len) is inside a mapped region of this process, so
// syscall emulation swallows interior munmap calls.
inline bool shm_region_cache_contains(const void *addr, size_t len) noexcept
{
	const auto a = reinterpret_cast<uintptr_t>(addr);
	for (const auto &e : g_shm_region_cache) {
		shm_region_slot_view v;
		if (!shm_region_read_slot(e, v) || v.owner == nullptr)
			continue;
		const auto base = reinterpret_cast<uintptr_t>(v.base);
		if (a >= base && a + len <= base + v.size)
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
