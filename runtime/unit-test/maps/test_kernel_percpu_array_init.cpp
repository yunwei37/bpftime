/* SPDX-License-Identifier: MIT
 *
 * Copyright (c) 2022, eunomia-bpf org
 * All rights reserved.
 */
#include <bpf_map/shared/percpu_array_map_kernel_user.hpp>
#include <boost/interprocess/exceptions.hpp>
#include <boost/interprocess/managed_shared_memory.hpp>
#include <catch2/catch_test_macros.hpp>
#include <unit-test/common_def.hpp>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <string>
#include <vector>

#if __linux__
#include <bpf/bpf.h>
#include <bpf/libbpf.h>
#include <cerrno>
#include <unistd.h>
#endif

#if __linux__
TEST_CASE("kernel-user percpu array map initializes its fd and round-trips "
	   "per-cpu values")
{
	constexpr uint32_t value_size = sizeof(uint64_t);
	constexpr uint32_t num_entries = 2;
	const std::string shm_name =
		"_KERNEL_PERCPU_ARRAY_INIT_TEST-" + std::to_string(getpid());

	int map_fd = bpf_map_create(BPF_MAP_TYPE_PERCPU_ARRAY, "ku_pcpu_init",
				    sizeof(uint32_t), value_size, num_entries,
				    nullptr);
	if (map_fd < 0 &&
	    (errno == EPERM || errno == EACCES || errno == ENODEV ||
	     errno == ENOSYS))
		SKIP("privileged BPF map creation unavailable in sandbox (errno="
		     << errno << ")");
	REQUIRE(map_fd >= 0);

	struct bpf_map_info info = {};
	uint32_t info_len = sizeof(info);
	if (bpf_obj_get_info_by_fd(map_fd, &info, &info_len) != 0) {
		close(map_fd);
		FAIL("bpf_obj_get_info_by_fd failed");
	}

	const int ncpu = libbpf_num_possible_cpus();
	REQUIRE(ncpu > 0);
	constexpr size_t stride = (value_size + 7U) & ~7U;

	try {
		shm_remove remover{ std::string(shm_name) };
		auto mem = std::make_unique<
			boost::interprocess::managed_shared_memory>(
			boost::interprocess::create_only, shm_name.c_str(),
			4 << 20);

		{
			bpftime::percpu_array_map_kernel_user_impl map(
				*mem, info.id);

			// Regression core: before the fix the kernel fd was
			// never acquired, so every lookup ran against fd -1 and
			// returned null. A usable map must return a buffer that
			// holds one rounded value per possible CPU.
			uint32_t key = 0;
			auto *got = static_cast<uint8_t *>(
				map.elem_lookup(&key));
			REQUIRE(got != nullptr);

			std::vector<uint64_t> written(ncpu);
			for (int cpu = 0; cpu < ncpu; ++cpu)
				written[cpu] =
					0xaaaa000000000000ULL ^
					static_cast<uint64_t>(cpu + 1);
			REQUIRE(bpf_map_update_elem(map_fd, &key, written.data(),
						    BPF_ANY) == 0);

			auto *via =
				static_cast<uint8_t *>(map.elem_lookup(&key));
			REQUIRE(via != nullptr);
			for (int cpu = 0; cpu < ncpu; ++cpu) {
				uint64_t v = 0;
				std::memcpy(&v, via + cpu * stride, sizeof(v));
				REQUIRE(v == written[cpu]);
			}

			// Writes through the proxy must reach the real kernel
			// map; verify directly through the originating fd.
			const uint32_t other_key = 1;
			std::vector<uint64_t> pushed(ncpu);
			for (int cpu = 0; cpu < ncpu; ++cpu)
				pushed[cpu] =
					0xbbbb000000000000ULL ^
					static_cast<uint64_t>(cpu + 1);
			REQUIRE(map.elem_update(&other_key, pushed.data(),
						BPF_ANY) == 0);
			std::vector<uint64_t> readback(ncpu, 0);
			REQUIRE(bpf_map_lookup_elem(map_fd, &other_key,
						    readback.data()) == 0);
			for (int cpu = 0; cpu < ncpu; ++cpu)
				REQUIRE(readback[cpu] == pushed[cpu]);

			uint32_t next_key = std::numeric_limits<uint32_t>::max();
			REQUIRE(map.map_get_next_key(nullptr, &next_key) == 0);
			REQUIRE(next_key == 0);
		}
		// The proxy destructor closes only its own duplicated fd. The
		// originating fd must remain valid for the lifetime of the map.
		uint32_t key = 0;
		std::vector<uint64_t> after_dtor(ncpu, 0);
		REQUIRE(bpf_map_lookup_elem(map_fd, &key,
					    after_dtor.data()) == 0);
	} catch (const boost::interprocess::interprocess_exception &e) {
		close(map_fd);
		const int ec = e.get_native_error();
		if (ec == EACCES || ec == ENOSPC)
			SKIP("sandbox rejects shared-memory creation: "
			     << e.what());
		throw;
	}
	close(map_fd);
}

TEST_CASE("kernel-user percpu array map fails cleanly on an unknown kernel "
	   "map id")
{
	const std::string shm_name =
		"_KERNEL_PERCPU_ARRAY_BADID_TEST-" + std::to_string(getpid());
	try {
		shm_remove remover{ std::string(shm_name) };
		auto mem = std::make_unique<
			boost::interprocess::managed_shared_memory>(
			boost::interprocess::create_only, shm_name.c_str(),
			4 << 20);

		// An id far beyond any live map; acquisition must fail rather
		// than leave an unvalidated fd or a one-byte scratch buffer.
		constexpr int bogus_id = std::numeric_limits<int32_t>::max();
		bpftime::percpu_array_map_kernel_user_impl map(*mem, bogus_id);

		uint32_t key = 0;
		uint64_t value = 7;
		uint32_t next_key = 0;
		REQUIRE(map.elem_lookup(&key) == nullptr);
		REQUIRE(map.elem_update(&key, &value, BPF_ANY) < 0);
		REQUIRE(map.elem_delete(&key) < 0);
		REQUIRE(map.map_get_next_key(nullptr, &next_key) < 0);

		// Initialization is attempted once: repeated operations keep
		// failing cleanly instead of re-entering the syscall path or
		// throwing, and never expose a stale buffer.
		REQUIRE(map.elem_lookup(&key) == nullptr);
		REQUIRE(map.elem_update(&key, &value, BPF_ANY) < 0);
	} catch (const boost::interprocess::interprocess_exception &e) {
		const int ec = e.get_native_error();
		if (ec == EACCES || ec == ENOSPC)
			SKIP("sandbox rejects shared-memory creation: "
			     << e.what());
		throw;
	}
}
#endif
