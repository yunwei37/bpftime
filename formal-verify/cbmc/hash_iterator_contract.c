/*
 * CBMC bounded model of the fixed-size hash map iterator / invalidation
 * contract (runtime/src/bpf_map/userspace/fix_hash_map.cpp +
 * bpf_map/bpftime_hash_map.hpp).
 *
 * The product container is an open-addressing, linear-probing table with
 * three bucket states (EMPTY/FILLED/DELETED). Every map operation runs under
 * the handler map_lock, so within one get_next_key call the scan cannot race;
 * across calls the lock is released and concurrent mutation may make the
 * iteration skip or revisit elements (kernel-parallel best effort). Two
 * properties are nevertheless mandatory:
 *
 *  R1 reachability: a tombstoned delete must keep every other element's
 *     probe chain intact (deleting to EMPTY would truncate probes);
 *  R2 iterator validity: every slot returned by get_next_key is in range and
 *     still FILLED at return time, and a missing anchor restarts from the
 *     first filled slot.
 *
 * Build variants:
 *   -DHASH_FIXED    three-state machine, FILLED-only iterator
 *   -DHASH_BUGGY    delete writes EMPTY (no tombstone): probe chains break
 *   -DHASH_ABLATED  iterator treats DELETED as returnable (state check removed)
 */
#include <stdint.h>

#define N 6u
#define EMPTY 0u
#define FILLED 1u
#define DELETED 2u

static uint32_t buckets[N];
static uint32_t keys[N];

static void reset_table(void)
{
	for (uint32_t i = 0; i < N; i++) {
		buckets[i] = EMPTY;
		keys[i] = UINT32_MAX;
	}
}

/* Open-addressing lookup; h is the key's hash, all keys hash to bucket 0 in
 * the directed chain scenario. */
static long lookup_slot(uint32_t key, uint32_t h)
{
	uint32_t i = h % N;
	uint32_t start = i;
	do {
		if (buckets[i] == EMPTY)
			return -1;
		if (buckets[i] == FILLED && keys[i] == key)
			return (long)i;
		i = (i + 1u) % N;
	} while (i != start);
	return -1;
}

static int insert_key(uint32_t key, uint32_t h)
{
	uint32_t i = h % N;
	uint32_t start = i;
	uint32_t first_deleted = N;
	do {
		if (buckets[i] == EMPTY) {
			uint32_t slot = first_deleted != N ? first_deleted : i;
			buckets[slot] = FILLED;
			keys[slot] = key;
			return 0;
		}
		if (buckets[i] == DELETED && first_deleted == N)
			first_deleted = i;
		if (buckets[i] == FILLED && keys[i] == key)
			return 0;
		i = (i + 1u) % N;
	} while (i != start);
	if (first_deleted != N) {
		buckets[first_deleted] = FILLED;
		keys[first_deleted] = key;
		return 0;
	}
	return -1;
}

static int delete_key(uint32_t key, uint32_t h)
{
	long s = lookup_slot(key, h);
	if (s < 0)
		return -1;
#if defined(HASH_BUGGY)
	/* Defect: drop the tombstone state; probe chains now truncate. */
	buckets[s] = EMPTY;
#else
	buckets[s] = DELETED;
#endif
	return 0;
}

static long first_filled(void)
{
	for (uint32_t i = 0; i < N; i++) {
#ifdef HASH_ABLATED
		/* Ablation: the FILLED re-check is skipped, tombstones leak. */
		if (buckets[i] != EMPTY)
			return (long)i;
#else
		if (buckets[i] == FILLED)
			return (long)i;
#endif
	}
	return -1;
}

/* get_next_key: locate the anchor, then scan later slots; a missing anchor
 * restarts from the first filled slot (fix_hash_map.cpp:122-126). */
static long next_after(uint32_t anchor_key, uint32_t h)
{
	long s = lookup_slot(anchor_key, h);
	if (s < 0)
		return first_filled();
	for (uint32_t i = (uint32_t)s + 1u; i < N; i++) {
#ifdef HASH_ABLATED
		if (buckets[i] != EMPTY)
			return (long)i;
#else
		if (buckets[i] == FILLED)
			return (long)i;
#endif
	}
	return -1;
}

void harness(void)
{
	/* ---- directed tombstone chain: K1->slot0, K2(hash collision)->slot1 */
	reset_table();
	__CPROVER_assert(insert_key(101, 0) == 0, "hash: K1 inserted at slot 0");
	__CPROVER_assert(insert_key(202, 0) == 0,
			 "hash: K2 inserted via linear probe at slot 1");
	__CPROVER_assert(delete_key(101, 0) == 0, "hash: K1 deleted");

	long k2 = lookup_slot(202, 0);
	__CPROVER_assert(k2 >= 0,
			 "hash: K2 stays reachable after K1 tombstone delete");
	if (k2 >= 0)
		__CPROVER_assert(buckets[k2] == FILLED && keys[k2] == 202,
				 "hash: reachable K2 slot is intact");

	/* ---- iterator validity over a nondet three-state table ---- */
	for (uint32_t i = 0; i < N; i++) {
		uint32_t st = nondet_uint();
		__CPROVER_assume(st == EMPTY || st == FILLED || st == DELETED);
		buckets[i] = st;
		keys[i] = 1000u + i;
	}
	long r = first_filled();
	__CPROVER_assert(r < 0 || (r >= 0 && (uint32_t)r < N),
			 "hash: first-key iterator stays in bounds");
	__CPROVER_assert(r < 0 || buckets[r] == FILLED,
			 "hash: first-key iterator returns a FILLED slot");

	uint32_t anchor = nondet_uint();
	__CPROVER_assume(anchor < N);
	long q = next_after(1000u + anchor, 0);
	__CPROVER_assert(q < 0 || (q >= 0 && (uint32_t)q < N),
			 "hash: next-key iterator stays in bounds");
	__CPROVER_assert(q < 0 || buckets[q] == FILLED,
			 "hash: next-key iterator returns a FILLED slot");

	/* ---- restart equivalence: a missing anchor behaves like NULL ---- */
	long missing = next_after(424242u, 0); /* no key 424242 in the table */
	__CPROVER_assert(missing == first_filled(),
			 "hash: missing anchor restarts from the first slot");

	/* ---- ENOENT only when no filled slot remains ---- */
	long any_filled = -1;
	for (uint32_t i = 0; i < N; i++)
		if (buckets[i] == FILLED)
			any_filled = (long)i;
	__CPROVER_assert((first_filled() < 0) == (any_filled < 0),
			 "hash: ENOENT exactly when the table has no filled slot");
}
