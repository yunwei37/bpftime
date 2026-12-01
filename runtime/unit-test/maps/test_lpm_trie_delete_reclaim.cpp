/* SPDX-License-Identifier: MIT
 *
 * Copyright (c) 2026, bpftime contributors
 * All rights reserved.
 */

// Regression coverage for LPM_TRIE deletion reclamation.
//
// The trie lives on a fixed pool of 2 * max_entries nodes preallocated in
// shared memory: elem_delete must unlink nodes and return them to the pool's
// free ring so continuous insert/delete churn never exhausts the segment and
// never grows its footprint. These tests pin that contract and the
// kernel lpm_trie.c deletion edge cases (root, prefixlen 0, two/one/zero
// children, intermediate collapse, double delete and get_next_key).

#include "catch2/catch_test_macros.hpp"
#include "bpf_map/userspace/lpm_trie_map.hpp"
#include "bpftime_shm.hpp"
#include "../common_def.hpp"
#include "linux/bpf.h"
#include <boost/interprocess/managed_shared_memory.hpp>
#include <atomic>
#include <cerrno>
#include <cstring>
#include <string>
#include <thread>
#include <unistd.h>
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

// Thin wrappers keep every argument in a named local: taking the address of
// a temporary is ill-formed, and the trie API works on raw pointers.
struct trie_ops {
	lpm_trie_map_impl *t;
	long put(ipv4_key k, uint32_t v, uint64_t flags = BPF_ANY) const
	{
		return t->elem_update(&k, &v, flags);
	}
	long erase(ipv4_key k) const
	{
		return t->elem_delete(&k);
	}
	const uint32_t *find(ipv4_key k) const
	{
		return static_cast<const uint32_t *>(t->elem_lookup(&k));
	}
	int next(ipv4_key *out) const
	{
		return t->map_get_next_key(nullptr, out);
	}
};
} // namespace

TEST_CASE("LPM trie deletion reclaims nodes without growing shared memory",
	  "[lpm_trie][reclaim]")
{
	constexpr unsigned MAX_ENTRIES = 64;
	shm_remove remover{ std::string("LPMReclaim-churn-") +
				    std::to_string(getpid()) };
	// A deliberately tight segment: the whole node pool and free ring are
	// allocated at construction, so nothing afterwards may consume it.
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only,
		("LPMReclaim-churn-" + std::to_string(getpid())).c_str(),
		1 << 20);
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), MAX_ENTRIES);
	REQUIRE(trie != nullptr);
	const trie_ops ops{ trie };

	const size_t free_after_construct = shm.get_free_memory();

	// 48 distinct keys under the 64-entry limit. The second octet makes
	// every key unique even after host-bit masking, while the varying
	// prefix lengths keep exercising splits, intermediate nodes,
	// promotions and collapses.
	std::vector<ipv4_key> churned;
	for (uint32_t i = 0; i < 48; ++i)
		churned.push_back(k4(10, (uint8_t)i, (uint8_t)(i * 5),
				     (uint8_t)(i * 11), 16 + (i % 17)));
	REQUIRE(churned.size() == 48);
	REQUIRE(churned.size() < MAX_ENTRIES);

	auto fill_to_capacity = [&]() {
		// A leaked node would surface here as an unexpected ENOMEM:
		// MAX_ENTRIES leaves need the whole 2 * MAX_ENTRIES pool.
		for (unsigned i = 0; i < MAX_ENTRIES; ++i)
			REQUIRE(ops.put(k4(10, 2, 0, (uint8_t)i, 32),
					1000 + i, BPF_NOEXIST) == 0);
		errno = 0;
		REQUIRE(ops.put(k4(10, 3, 0, 1, 32), 0) == -1);
		REQUIRE(errno == ENOSPC);
		for (unsigned i = 0; i < MAX_ENTRIES; ++i)
			REQUIRE(ops.erase(k4(10, 2, 0, (uint8_t)i, 32)) == 0);
		REQUIRE(trie->get_current_entries() == 0);
	};

	for (int round = 0; round < 200; ++round) {
		for (size_t i = 0; i < churned.size(); ++i)
			REQUIRE(ops.put(churned[i],
					(uint32_t)(round * churned.size() +
						   i)) == 0);
		REQUIRE(trie->get_current_entries() == churned.size());
		// Delete in alternating directions so collapse order varies.
		if (round & 1)
			for (const auto &k : churned)
				REQUIRE(ops.erase(k) == 0);
		else
			for (auto it = churned.rbegin(); it != churned.rend();
			     ++it)
				REQUIRE(ops.erase(*it) == 0);

		REQUIRE(trie->get_current_entries() == 0);
		errno = 0;
		REQUIRE(ops.find(k4(10, 9, 9, 9, 32)) == nullptr);
		REQUIRE(errno == ENOENT);
		errno = 0;
		ipv4_key nxt{};
		REQUIRE(ops.next(&nxt) == -1);
		REQUIRE(errno == ENOENT);

		if (round % 25 == 0) {
			// The segment footprint must be byte-for-byte stable.
			REQUIRE(shm.get_free_memory() ==
				free_after_construct);
			fill_to_capacity();
			REQUIRE(shm.get_free_memory() ==
				free_after_construct);
		}
	}
	REQUIRE(shm.get_free_memory() == free_after_construct);
	shm.destroy_ptr(trie);
}

TEST_CASE("LPM trie deletion edge cases follow kernel semantics",
	  "[lpm_trie][reclaim]")
{
	shm_remove remover{ std::string("LPMReclaim-edges-") +
				    std::to_string(getpid()) };
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only,
		("LPMReclaim-edges-" + std::to_string(getpid())).c_str(),
		1 << 20);
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), 100);
	REQUIRE(trie != nullptr);
	const trie_ops ops{ trie };

	SECTION("root leaf deletion empties the trie and is reversible")
	{
		ipv4_key root = k4(192, 168, 0, 0, 16);
		REQUIRE(ops.put(root, 1) == 0);
		REQUIRE(ops.erase(root) == 0);
		REQUIRE(trie->get_current_entries() == 0);
		errno = 0;
		REQUIRE(ops.find(root) == nullptr);
		REQUIRE(errno == ENOENT);
		// Re-insert after the root was returned to the pool.
		REQUIRE(ops.put(root, 2, BPF_NOEXIST) == 0);
		const uint32_t *got = ops.find(k4(192, 168, 7, 7, 32));
		REQUIRE(got != nullptr);
		REQUIRE(*got == 2);
	}

	SECTION("prefixlen zero insert and delete")
	{
		ipv4_key any = k4(0, 0, 0, 0, 0);
		REQUIRE(ops.put(any, 42) == 0);
		const uint32_t *got = ops.find(k4(203, 0, 113, 5, 32));
		REQUIRE(got != nullptr);
		REQUIRE(*got == 42);
		REQUIRE(ops.erase(any) == 0);
		errno = 0;
		REQUIRE(ops.find(k4(203, 0, 113, 5, 32)) == nullptr);
		REQUIRE(errno == ENOENT);
		errno = 0;
		REQUIRE(ops.erase(any) == -1);
		REQUIRE(errno == ENOENT);
	}

	SECTION("two-child node is converted to an intermediate one")
	{
		ipv4_key parent = k4(192, 168, 0, 0, 16);
		ipv4_key left = k4(192, 168, 0, 0, 24);
		ipv4_key right = k4(192, 168, 128, 0, 24);
		REQUIRE(ops.put(parent, 1) == 0);
		REQUIRE(ops.put(left, 2) == 0);
		REQUIRE(ops.put(right, 3) == 0);

		REQUIRE(ops.erase(parent) == 0);
		// Children remain reachable through the now-intermediate node.
		const uint32_t *got_l = ops.find(k4(192, 168, 0, 9, 32));
		const uint32_t *got_r = ops.find(k4(192, 168, 128, 9, 32));
		REQUIRE(got_l != nullptr);
		REQUIRE(*got_l == 2);
		REQUIRE(got_r != nullptr);
		REQUIRE(*got_r == 3);
		// An intermediate node cannot be deleted twice.
		errno = 0;
		REQUIRE(ops.erase(parent) == -1);
		REQUIRE(errno == ENOENT);
		// Writing the prefix again turns it back into a real node.
		REQUIRE(ops.put(parent, 4) == 0);
		const uint32_t *got_p = ops.find(k4(192, 168, 64, 1, 32));
		REQUIRE(got_p != nullptr);
		REQUIRE(*got_p == 4);
	}

	SECTION("one-child node is replaced by its child slot")
	{
		ipv4_key top = k4(10, 0, 0, 0, 8);
		ipv4_key below = k4(10, 1, 0, 0, 16);
		REQUIRE(ops.put(top, 1) == 0);
		REQUIRE(ops.put(below, 2) == 0);

		REQUIRE(ops.erase(top) == 0);
		const uint32_t *got = ops.find(k4(10, 1, 2, 3, 32));
		REQUIRE(got != nullptr);
		REQUIRE(*got == 2);
		REQUIRE(trie->get_current_entries() == 1);
		REQUIRE(ops.erase(below) == 0);
		REQUIRE(trie->get_current_entries() == 0);
	}

	SECTION("leaf deletion collapses the redundant intermediate parent")
	{
		//         /16 (real)
		//        /        \
		//     IM(/24 split) 192.168.128.0/24
		//    /            \
		// 192.168.0.0/24  192.168.1.0/24
		ipv4_key r = k4(192, 168, 0, 0, 16);
		ipv4_key a = k4(192, 168, 0, 0, 24);
		ipv4_key b = k4(192, 168, 1, 0, 24);
		ipv4_key c = k4(192, 168, 128, 0, 24);
		REQUIRE(ops.put(r, 1) == 0);
		REQUIRE(ops.put(a, 2) == 0);
		REQUIRE(ops.put(c, 3) == 0);
		REQUIRE(ops.put(b, 4) == 0);

		REQUIRE(ops.erase(a) == 0);
		REQUIRE(trie->get_current_entries() == 3);
		// Deleting the second leaf promotes its sibling and frees the
		// intermediate parent as well.
		REQUIRE(ops.erase(b) == 0);
		REQUIRE(trie->get_current_entries() == 2);
		const uint32_t *got_c = ops.find(k4(192, 168, 128, 1, 32));
		REQUIRE(got_c != nullptr);
		REQUIRE(*got_c == 3);
		const uint32_t *got_r = ops.find(k4(192, 168, 50, 1, 32));
		REQUIRE(got_r != nullptr);
		REQUIRE(*got_r == 1);
		// The deleted leaves' own values are gone; lookups fall back to
		// the surviving /16 ancestor instead of returning 2 or 4.
		const uint32_t *after_a = ops.find(k4(192, 168, 0, 1, 32));
		REQUIRE(after_a != nullptr);
		REQUIRE(*after_a == 1);
		const uint32_t *after_b = ops.find(k4(192, 168, 1, 1, 32));
		REQUIRE(after_b != nullptr);
		REQUIRE(*after_b == 1);
		// Structural deletion is observable through delete itself.
		errno = 0;
		REQUIRE(ops.erase(a) == -1);
		REQUIRE(errno == ENOENT);
		errno = 0;
		REQUIRE(ops.erase(b) == -1);
		REQUIRE(errno == ENOENT);
	}

	SECTION("double delete and missing delete return ENOENT")
	{
		ipv4_key key = k4(172, 16, 0, 0, 12);
		REQUIRE(ops.put(key, 7) == 0);
		REQUIRE(ops.erase(key) == 0);
		errno = 0;
		REQUIRE(ops.erase(key) == -1);
		REQUIRE(errno == ENOENT);
		errno = 0;
		REQUIRE(ops.erase(k4(8, 8, 8, 8, 32)) == -1);
		REQUIRE(errno == ENOENT);
	}

	SECTION("get_next_key follows deletions")
	{
		struct entry {
			ipv4_key key;
			uint32_t value;
		};
		const entry entries[] = {
			{ k4(10, 0, 0, 0, 8), 1 },
			{ k4(192, 168, 0, 0, 16), 2 },
			{ k4(172, 16, 0, 0, 12), 3 },
		};
		for (const auto &e : entries)
			REQUIRE(ops.put(e.key, e.value, BPF_NOEXIST) == 0);

		ipv4_key nxt{};
		REQUIRE(ops.next(&nxt) == 0);
		REQUIRE(nxt.prefixlen == 8);
		REQUIRE(memcmp(nxt.ip, entries[0].key.ip, 4) == 0);

		REQUIRE(ops.erase(entries[0].key) == 0);
		REQUIRE(ops.next(&nxt) == 0);
		// The new leftmost real node takes over.
		const uint32_t *got = ops.find(nxt);
		REQUIRE(got != nullptr);
		REQUIRE(*got == 3);

		for (const auto &e : entries)
			(void)ops.erase(e.key);
		errno = 0;
		REQUIRE(ops.next(&nxt) == -1);
		REQUIRE(errno == ENOENT);
	}
	shm.destroy_ptr(trie);
}

TEST_CASE("LPM trie concurrent delete churn keeps every lookup well-formed",
	  "[lpm_trie][reclaim]")
{
	constexpr unsigned MAX_ENTRIES = 128;
	shm_remove remover{ std::string("LPMReclaim-threads-") +
				    std::to_string(getpid()) };
	boost::interprocess::managed_shared_memory shm(
		boost::interprocess::create_only,
		("LPMReclaim-threads-" + std::to_string(getpid())).c_str(),
		2 << 20);
	auto *trie = shm.construct<lpm_trie_map_impl>("lpm")(
		shm, sizeof(ipv4_key), sizeof(uint32_t), MAX_ENTRIES);
	REQUIRE(trie != nullptr);
	const trie_ops ops{ trie };

	ipv4_key anchor = k4(10, 0, 0, 0, 8);
	REQUIRE(ops.put(anchor, 99) == 0);

	std::atomic<bool> stop{ false };
	std::atomic<uint64_t> failures{ 0 };
	std::vector<std::thread> writers;
	for (int t = 0; t < 4; ++t)
		writers.emplace_back([&, t]() {
			for (int round = 0; round < 2000 && !stop.load();
			     ++round) {
				for (unsigned i = 0; i < 24; ++i) {
					ipv4_key key = k4(10, (uint8_t)(t + 1),
							 (uint8_t)round,
							 (uint8_t)i, 32);
					if (ops.put(key, (uint32_t)i + 1) != 0)
						failures.fetch_add(1);
				}
				for (unsigned i = 0; i < 24; ++i) {
					ipv4_key key = k4(10, (uint8_t)(t + 1),
							 (uint8_t)round,
							 (uint8_t)i, 32);
					if (ops.erase(key) != 0)
						failures.fetch_add(1);
				}
			}
		});
	std::thread reader([&]() {
		ipv4_key probe = k4(10, 0, 0, 1, 32);
		while (!stop.load()) {
			const uint32_t *got = ops.find(probe);
			if (got == nullptr || *got != 99)
				failures.fetch_add(1);
		}
	});
	for (auto &t : writers)
		t.join();
	stop.store(true);
	reader.join();

	REQUIRE(failures.load() == 0);
	REQUIRE(trie->get_current_entries() == 1);
	// Everything but the anchor was reclaimed: a full fill must fit again.
	for (unsigned i = 0; i < MAX_ENTRIES - 1; ++i)
		REQUIRE(ops.put(k4(10, 9, 0, (uint8_t)i, 32), (uint32_t)i,
				BPF_NOEXIST) == 0);
	shm.destroy_ptr(trie);
}
