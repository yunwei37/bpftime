/* SPDX-License-Identifier: MIT
 *
 * Copyright (c) 2026, bpftime contributors
 * All rights reserved.
 */

// LPM_TRIE insert/delete/lookup micro-benchmark.
//
// The same source builds against every lpm_trie_map_impl generation: the
// public API is source compatible, so A/B runs compare the previous
// per-node SHM allocation design against the preallocated node pool.
//
// Output is a single line of key=value pairs per scenario, suitable for
// diffing two runs.

#include "bpf_map/userspace/lpm_trie_map.hpp"
#include <boost/interprocess/managed_shared_memory.hpp>
#include <algorithm>
#include <atomic>
#include <exception>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <thread>
#include <unistd.h>
#include <vector>

using bpftime::lpm_trie_map_impl;
using clock_ = std::chrono::steady_clock;

namespace
{
struct ipv4_key {
	uint32_t prefixlen;
	uint8_t ip[4];
};

ipv4_key make_key(uint32_t i, uint32_t /*round*/)
{
	// Identity depends only on i so each round inserts and then deletes the
	// same key. /32 keys are guaranteed unique, so a correct implementation
	// never hits ENOSPC while churn_keys stays below max_entries.
	return ipv4_key{ 32,
			 { 10, (uint8_t)((i >> 16) & 0xff),
			   (uint8_t)((i >> 8) & 0xff), (uint8_t)(i & 0xff) } };
}

// Round-scoped key: a brand-new prefix every round, modelling the per-PID VMA
// churn of a long-running profiler. On a trie that only logically deletes,
// these accumulate in shared memory forever.
ipv4_key make_fresh(uint32_t round, unsigned tid, unsigned i)
{
	return ipv4_key{ 32,
			 { 172, (uint8_t)(round & 0xff), (uint8_t)(tid + 1),
			   (uint8_t)(i & 0xff) } };
}

double ns_per(uint64_t ops,
	      std::chrono::steady_clock::duration elapsed)
{
	return std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed)
		       .count() /
	       (double)ops;
}

struct Counters {
	std::atomic<uint64_t> updates{ 0 }, deletes{ 0 }, lookups{ 0 },
		write_failures{ 0 }, lookup_nulls{ 0 };
};
} // namespace

int main(int argc, char **argv)
{
	const unsigned max_entries = (argc > 1 ? atoi(argv[1]) : 1024);
	const unsigned churn_keys = (argc > 2 ? atoi(argv[2]) : 256);
	const unsigned rounds = (argc > 3 ? atoi(argv[3]) : 200);
	const unsigned writer_threads = (argc > 4 ? atoi(argv[4]) : 1);
	const size_t shm_bytes = (argc > 5 ? (size_t)atol(argv[5]) : 64 << 20);

	const std::string name =
		"LPMBench-" + std::to_string(getpid());
	boost::interprocess::shared_memory_object::remove(name.c_str());
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only, name.c_str(), shm_bytes);
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), max_entries);

	// Anchors stay present for the whole run, so lookup walks always have
	// real data to return.
	for (uint8_t a = 10; a < 14; ++a) {
		auto k = ipv4_key{ 8, { a, 0, 0, 0 } };
		uint32_t v = a;
		trie->elem_update(&k, &v, 0);
	}

	Counters c;

	// Scenario 1/2: single-process churn (writers) plus readers.
	auto writer = [&](unsigned tid) {
		for (unsigned r = 0; r < rounds; ++r) {
			for (unsigned i = 0; i < churn_keys; ++i) {
				auto k = make_key(i + tid * churn_keys, r);
				uint32_t v = r * churn_keys + i;
				if (trie->elem_update(&k, &v, 0) == 0)
					c.updates.fetch_add(1,
						    std::memory_order_relaxed);
				else
					c.write_failures.fetch_add(
						1, std::memory_order_relaxed);
			}
			for (unsigned i = 0; i < churn_keys; ++i) {
				auto k = make_key(i + tid * churn_keys, r);
				if (trie->elem_delete(&k) == 0)
					c.deletes.fetch_add(1,
						    std::memory_order_relaxed);
				else
					c.write_failures.fetch_add(
						1, std::memory_order_relaxed);
			}
		}
	};

	const uint64_t expected_writes =
		(uint64_t)writer_threads * rounds * churn_keys * 2;
	auto t0 = clock_::now();
	std::vector<std::thread> pool;
	for (unsigned t = 0; t < writer_threads; ++t)
		pool.emplace_back(writer, t);
	for (auto &t : pool)
		t.join();
	auto t1 = clock_::now();

	// Reclamation probe: brand-new prefixes every round (per-PID VMA churn).
	// A correct implementation returns every node to the pool and its
	// segment footprint stays flat; a logical-only delete grows it without
	// bound. Bounded so the run also completes on the legacy design within
	// the segment; allocation failures are counted, not fatal.
	const unsigned fresh_rounds = std::min(rounds, 40u);
	const unsigned fresh_keys = std::min(churn_keys, 128u);
	const size_t free_before_fresh = shm.get_free_memory();
	uint64_t fresh_inserts = 0, fresh_deletes = 0, fresh_alloc_fail = 0;
	for (unsigned r = 0; r < fresh_rounds && !fresh_alloc_fail; ++r) {
		for (unsigned i = 0; i < fresh_keys; ++i) {
			ipv4_key k = make_fresh(r, 0, i);
			uint32_t v = r * fresh_keys + i;
			try {
				if (trie->elem_update(&k, &v, 0) != 0 ||
				    trie->elem_delete(&k) != 0)
					++fresh_alloc_fail;
				else {
					++fresh_inserts;
					++fresh_deletes;
				}
			} catch (const std::exception &) {
				// Segment exhausted: the legacy leak made the
				// bounded segment unusable.
				++fresh_alloc_fail;
			}
			if (fresh_alloc_fail)
				break;
		}
	}
	const size_t free_after_fresh = shm.get_free_memory();

	// Scenario 3: pure lookup latency on a populated trie.
	std::vector<ipv4_key> live;
	for (unsigned i = 0; i < churn_keys; ++i) {
		auto k = make_key(i, rounds);
		uint32_t v = i;
		if (trie->elem_update(&k, &v, 0) == 0)
			live.push_back(k);
	}
	if (live.empty())
		return 3;
	const uint64_t lookup_ops = 2'000'000;
	auto tl0 = clock_::now();
	uint64_t nulls = 0;
	for (uint64_t i = 0; i < lookup_ops; ++i) {
		auto k = live[i % live.size()];
		if (trie->elem_lookup(&k) == nullptr)
			++nulls;
	}
	auto tl1 = clock_::now();
	c.lookup_nulls.store(nulls);
	c.lookups.store(lookup_ops);

	const size_t free_after = shm.get_free_memory();
	shm.destroy_ptr(trie);
	boost::interprocess::shared_memory_object::remove(name.c_str());

	printf("max_entries=%u churn_keys=%u rounds=%u writer_threads=%u "
	       "updates=%llu deletes=%llu write_failures=%llu "
	       "write_ns_per_op=%.1f lookups=%llu lookup_ns_per_op=%.2f "
	       "lookup_nulls=%llu fresh_rounds=%u fresh_keys=%u "
	       "fresh_inserts=%llu fresh_alloc_fail=%llu "
	       "fresh_shm_growth_bytes=%lld shm_free_after=%zu shm_bytes=%zu\n",
	       max_entries, churn_keys, rounds, writer_threads,
	       (unsigned long long)c.updates.load(),
	       (unsigned long long)c.deletes.load(),
	       (unsigned long long)c.write_failures.load(),
	       ns_per(expected_writes, t1 - t0),
	       (unsigned long long)lookup_ops,
	       ns_per(lookup_ops, tl1 - tl0),
	       (unsigned long long)nulls, fresh_rounds, fresh_keys,
	       (unsigned long long)fresh_inserts,
	       (unsigned long long)fresh_alloc_fail,
	       (long long)(free_before_fresh - free_after_fresh), free_after,
	       shm_bytes);
	return c.write_failures.load() == 0 ? 0 : 2;
}
