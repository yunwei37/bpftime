/* SPDX-License-Identifier: MIT
 *
 * Copyright (c) 2026, bpftime contributors
 * All rights reserved.
 */
#include "catch2/catch_test_macros.hpp"
#include "bpf_map/userspace/lpm_trie_map.hpp"
#include "robust_shm_mutex.hpp"
#include "../common_def.hpp"
#include "linux/bpf.h"
#include <boost/interprocess/managed_shared_memory.hpp>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using bpftime::lpm_trie_map_impl;

namespace
{
struct ipv4_key {
	uint32_t prefixlen;
	uint8_t ip[4];
};

ipv4_key k4(uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint32_t plen)
{
	return ipv4_key{ plen, { a, b, c, d } };
}

// Resident shared pages of this process, in KiB. The LPM pool lives in a
// tmpfs-backed shm segment, so every lazily faulted pool page is accounted
// here. stat::st_blocks cannot be used for this: on several kernels tmpfs
// reports the whole shm file size in st_blocks from creation, before any page
// is touched.
long rss_shmem_kb()
{
	std::ifstream status("/proc/self/status");
	std::string line;
	while (std::getline(status, line)) {
		if (line.compare(0, 9, "RssShmem:") == 0)
			return std::stol(line.substr(9));
	}
	return -1;
}

bool value_is(const void *v, uint32_t expected)
{
	return v != nullptr &&
	       std::memcmp(v, &expected, sizeof(expected)) == 0;
}
} // namespace

TEST_CASE("LPM trie reuses freed slots and keeps tmpfs residency flat under "
	  "prefix churn",
	  "[lpm_trie][reuse]")
{
	// 65536 entries -> a 131072-node pool, ~4.5 MiB of node and ring
	// storage. With virgin-first allocation every churn cycle faults a new
	// 32-byte node slot; ring reuse must stop that growth once the free
	// ring holds a full reuse cushion.
	constexpr unsigned MAX_ENTRIES = 65536;
	const std::string name = "LPMReuseRss-" + std::to_string(getpid());
	shm_remove remover{ std::string(name) };
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only, name.c_str(), 8 << 20);
	const long rss_before = rss_shmem_kb();
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), MAX_ENTRIES);
	REQUIRE(trie != nullptr);
	const long built = rss_shmem_kb() - rss_before;
	INFO("RssShmem charged by construction: " << built << " KiB");
	// A value-initializing pool allocation faults the whole ~4.5 MiB arena
	// here; a lazy reserve must only fault segment-manager bookkeeping.
	REQUIRE(built < 256);

	auto k8 = k4(10, 0, 0, 0, 8);
	auto k16 = k4(10, 1, 0, 0, 16);
	uint32_t v = 7;
	REQUIRE(trie->elem_update(&k8, &v, BPF_ANY) == 0);
	v = 16;
	REQUIRE(trie->elem_update(&k16, &v, BPF_ANY) == 0);

	auto churn = [&](uint32_t from, uint32_t to) {
		for (uint32_t i = from; i < to; ++i) {
			auto key = k4(10, 1, static_cast<uint8_t>(i >> 8),
				      static_cast<uint8_t>(i), 32);
			uint32_t value = i;
			if (trie->elem_update(&key, &value, BPF_ANY) != 0)
				return false;
			if (trie->elem_delete(&key) != 0)
				return false;
		}
		return true;
	};

	// Warm up past the reuse cushion so allocation has switched to ring
	// recycling, then require flat residency across another 10,000 cycles.
	REQUIRE(churn(0, 2000));
	const long rss_warm = rss_shmem_kb();
	REQUIRE(churn(2000, 7000));
	const long rss_mid = rss_shmem_kb();
	REQUIRE(churn(7000, 12000));
	const long rss_end = rss_shmem_kb();
	INFO("RssShmem KiB warm=" << rss_warm << " mid=" << rss_mid
				  << " end=" << rss_end);
	// Virgin-first allocation would fault 5,000 more node slots, ~160 KiB
	// of node pages on top of the ring pages; recycling must stay within
	// the ring wrap pages and a small slack.
	REQUIRE(rss_mid - rss_warm <= 128);
	REQUIRE(rss_end - rss_warm <= 128);
	// The whole run stays an order of magnitude under the preallocated
	// pool instead of walking through all 131072 slots.
	REQUIRE(rss_end - rss_before < 768);
	REQUIRE(trie->get_current_entries() == 2);
	shm.destroy_ptr(trie);
}

TEST_CASE("LPM trie ring reuse stays correct with one churning writer and "
	  "four lookup/iteration readers",
	  "[lpm_trie][reuse][lockfree]")
{
	constexpr unsigned MAX_ENTRIES = 4096;
	const std::string name = "LPMReuseStress-" + std::to_string(getpid());
	shm_remove remover{ std::string(name) };
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only, name.c_str(), 4 << 20);
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), MAX_ENTRIES);
	REQUIRE(trie != nullptr);

	auto put = [&](ipv4_key key, uint32_t value) {
		return trie->elem_update(&key, &value, BPF_ANY);
	};
	REQUIRE(put(k4(10, 0, 0, 0, 8), 8) == 0);
	REQUIRE(put(k4(10, 1, 0, 0, 16), 16) == 0);

	const std::vector<std::pair<ipv4_key, uint32_t> > churn = {
		{ k4(10, 1, 5, 0, 24), 24 },
		{ k4(10, 1, 5, 0, 28), 28 },
		{ k4(10, 1, 5, 7, 32), 32 },
		{ k4(10, 1, 4, 0, 24), 1024 },
		{ k4(10, 1, 128, 0, 17), 17 },
	};
	const ipv4_key probes[] = {
		k4(10, 1, 5, 7, 32),
		k4(10, 1, 4, 9, 32),
		k4(10, 3, 0, 1, 32),
	};
	const uint32_t allowed[][4] = {
		{ 16, 24, 28, 32 },
		{ 16, 1024 },
		{ 8 },
	};
	const uint32_t any_real[] = { 8, 16, 17, 24, 28, 32, 1024 };

	const uint64_t skips_before = bpftime::get_shm_trylock_skip_count();
	std::atomic<bool> stop{ false };
	std::atomic<uint64_t> lookups{ 0 }, iterations{ 0 }, bad_lookup{ 0 },
		bad_iteration{ 0 }, null_lookup{ 0 };
	std::vector<std::thread> readers;
	for (int t = 0; t < 4; ++t)
		readers.emplace_back([&]() {
			while (!stop.load(std::memory_order_relaxed)) {
				for (size_t p = 0; p < 3; ++p) {
					const void *v =
						trie->elem_lookup(&probes[p]);
					if (v == nullptr) {
						null_lookup.fetch_add(1,
								      std::memory_order_relaxed);
						continue;
					}
					uint32_t got;
					std::memcpy(&got, v, sizeof(got));
					bool ok = false;
					for (uint32_t a : allowed[p])
						if (got == a)
							ok = true;
					if (!ok)
						bad_lookup.fetch_add(1,
								     std::memory_order_relaxed);
					lookups.fetch_add(1,
							  std::memory_order_relaxed);
				}
				// Iteration must always hand back a key that
				// really exists in the trie.
				ipv4_key next{};
				if (trie->map_get_next_key(nullptr, &next) == 0) {
					const void *v =
						trie->elem_lookup(&next);
					uint32_t got = 0;
					if (v != nullptr)
						std::memcpy(&got, v,
							    sizeof(got));
					bool ok = false;
					for (uint32_t a : any_real)
						if (got == a)
							ok = true;
					if (!ok)
						bad_iteration.fetch_add(
							1,
							std::memory_order_relaxed);
				}
				iterations.fetch_add(1,
						     std::memory_order_relaxed);
			}
		});

	uint64_t write_errors = 0;
	for (int round = 0; round < 15000; ++round) {
		for (const auto &[key, value] : churn)
			if (put(key, value) != 0)
				++write_errors;
		for (size_t i = 0; i < churn.size(); ++i) {
			const auto &key =
				churn[round % 2 ? i : churn.size() - 1 - i]
					.first;
			if (trie->elem_delete(&key) != 0)
				++write_errors;
		}
	}
	stop.store(true);
	for (auto &r : readers)
		r.join();

	INFO("lookups=" << lookups.load() << " nulls=" << null_lookup.load()
		       << " bad_lookup=" << bad_lookup.load()
		       << " iterations=" << iterations.load()
		       << " bad_iteration=" << bad_iteration.load()
		       << " write_errors=" << write_errors
		       << " skips="
		       << bpftime::get_shm_trylock_skip_count() - skips_before);
	REQUIRE(lookups.load() > 100000);
	REQUIRE(iterations.load() > 10000);
	REQUIRE(write_errors == 0);
	REQUIRE(bad_lookup.load() == 0);
	REQUIRE(bad_iteration.load() == 0);
	REQUIRE(null_lookup.load() == 0);
	// Ring recycling must never exhaust the lookup retry budget: the reuse
	// cushion keeps every node a walk can stand on un-rewritten.
	REQUIRE(bpftime::get_shm_trylock_skip_count() == skips_before);
	REQUIRE(trie->get_current_entries() == 2);
	REQUIRE(value_is(trie->elem_lookup(&probes[0]), 16));
	shm.destroy_ptr(trie);
}
