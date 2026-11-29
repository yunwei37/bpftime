/*
 * CBMC bounded model of the userspace array map contract
 * (runtime/src/bpf_map/userspace/array_map.cpp + the map_handler refcount
 * protocol in runtime/src/handler/map_handler.{hpp,cpp}).
 *
 * Two contract families are checked over NONDET configurations:
 *
 *  1. Admission/bounds (array_map_impl):
 *     - elem_lookup: key >= max_entries -> NULL/ENOENT, every returned slot
 *       lies inside the [0, max_entries * value_size) backing window;
 *     - elem_update: BPF_NOEXIST on an existing slot -> EEXIST, an
 *       out-of-range key -> E2BIG, an accepted write targets an in-window
 *       slot of exactly value_size bytes;
 *     - map_get_next_key: NULL/out-of-range key -> 0, the last key ->
 *       ENOENT, every other key -> key+1.
 *
 *  2. Impl refcount (bpf_map_handler):
 *     map_init plants count 1; dup_bpf_map increments; map_free decrements
 *     with acq_rel and destroys the impl exactly when the last reference
 *     drops. While any reference remains the impl must stay alive, and the
 *     count must never underflow.
 *
 * Build variants:
 *   -DARRAY_FIXED    source-faithful guards and refcount protocol
 *   -DARRAY_BUGGY    key bounds guard removed (offset computed unconditionally)
 *   -DARRAY_ABLATED  refcount collapsed: the first free destroys the impl
 *                    even while duplicate references remain
 */
#include <stdint.h>

#define MAX_ENTRIES 8u
#define MAX_VALUE_SIZE 64u

#define BPF_ANY 0u
#define BPF_NOEXIST 1u
#define BPF_EXIST 2u

#define RC_OK 0
#define RC_NOENT 2
#define RC_E2BIG 7
#define RC_EEXIST 17
#define RC_EINVAL 22

static unsigned max_entries;
static unsigned value_size;
static uint8_t store[MAX_ENTRIES * MAX_VALUE_SIZE];

static unsigned refcount;
static int impl_destroyed;

static int valid_flag(unsigned flags)
{
	/* map_common_def.hpp::check_update_flags, low 32 bits only. */
	unsigned base = flags & 0xFFFFFFFFu;
	return base == BPF_ANY || base == BPF_NOEXIST || base == BPF_EXIST;
}

/* Returns the byte offset, or UINT32_MAX when the key is rejected. */
static uint32_t lookup_offset(uint32_t key)
{
#ifdef ARRAY_BUGGY
	/* Defect: array_map.cpp's key >= max_entries guard is missing. */
	uint32_t off = (uint32_t)key * (uint32_t)value_size;
	return off;
#else
	if (key >= max_entries)
		return UINT32_MAX;
	return (uint32_t)key * (uint32_t)value_size;
#endif
}

static long do_update(uint32_t key, unsigned flags)
{
	if (!valid_flag(flags))
		return -RC_EINVAL;
	if (key < max_entries && (flags & 0xFFFFFFFFu) == BPF_NOEXIST)
		return -RC_EEXIST;
#ifdef ARRAY_BUGGY
	uint32_t off = (uint32_t)key * (uint32_t)value_size;
#else
	if (key >= max_entries)
		return -RC_E2BIG;
	uint32_t off = (uint32_t)key * (uint32_t)value_size;
#endif
	/* Accepted write: the destination window must be fully in bounds. The
	 * window assertion covers every byte index in [off, off+value_size);
	 * the single-byte representative keeps the loop-free bounded model. */
	__CPROVER_assert(off + value_size <= max_entries * value_size,
			 "array: accepted update stays inside the backing store");
	store[off] = (uint8_t)value_size;
	return RC_OK;
}

static int do_next_key(uint32_t key, int key_is_null, uint32_t *next_key)
{
	if (key_is_null || key >= max_entries) {
		*next_key = 0;
		return RC_OK;
	}
	if (key == max_entries - 1u)
		return -RC_NOENT;
	*next_key = key + 1u;
	return RC_OK;
}

static void impl_init(void)
{
	refcount = 1;
	impl_destroyed = 0;
}

static void impl_dup(void)
{
	/* map_handler.hpp::inc_map_refcount (fetch_add, relaxed). */
	refcount++;
}

static void impl_free(void)
{
#ifdef ARRAY_ABLATED
	/* Ablation: map_free ignores the shared refcount and frees at once. */
	impl_destroyed = 1;
	refcount = 0;
#else
	/* map_handler.cpp::map_free: fetch_sub(acq_rel), last ref frees. */
	unsigned prev = refcount;
	__CPROVER_assert(prev > 0,
			 "array: free never runs against a zero refcount");
	refcount = prev - 1u;
	if (prev == 1u)
		impl_destroyed = 1;
#endif
}

void harness(void)
{
	/* ---- symbolic map configuration ---- */
	max_entries = nondet_uint();
	value_size = nondet_uint();
	__CPROVER_assume(1 <= max_entries && max_entries <= MAX_ENTRIES);
	__CPROVER_assume(1 <= value_size && value_size <= MAX_VALUE_SIZE);
	const unsigned store_bytes = max_entries * value_size;
	__CPROVER_assert(store_bytes <= sizeof(store),
			 "array: configured store fits the fixed backing array");

	/* ---- A1/A2 lookup admission and bounds ---- */
	uint32_t key = nondet_uint();
	__CPROVER_assume(key <= MAX_ENTRIES); /* one past the last legal key */
	uint32_t off = lookup_offset(key);
	if (off == UINT32_MAX) {
		__CPROVER_assert(key >= max_entries,
				 "array: lookup rejection only for OOR keys");
	} else {
		__CPROVER_assert(key < max_entries,
				 "array: accepted lookup key is in range");
		__CPROVER_assert(off + value_size <= store_bytes,
				 "array: returned slot lies inside the store");
	}

	/* ---- update flag/errno contract ---- */
	unsigned flags = nondet_uint();
	__CPROVER_assume(valid_flag(flags));
	long urc = do_update(key, flags);
	if (key >= max_entries) {
#ifdef ARRAY_BUGGY
		/* The buggy build admits OOR writes; nothing to assert. */
#else
		__CPROVER_assert(urc == -RC_E2BIG,
				 "array: OOR update reports E2BIG");
#endif
	} else if ((flags & 0xFFFFFFFFu) == BPF_NOEXIST) {
		__CPROVER_assert(urc == -RC_EEXIST,
				 "array: NOEXIST on an array slot reports EEXIST");
	} else {
		__CPROVER_assert(urc == RC_OK,
				 "array: in-range ANY/EXIST update succeeds");
	}

	/* ---- get_next_key state machine ---- */
	int key_is_null = nondet_int();
	__CPROVER_assume(key_is_null == 0 || key_is_null == 1);
	uint32_t next = UINT32_MAX;
	int nrc = do_next_key(key, key_is_null, &next);
	if (key_is_null || key >= max_entries) {
		__CPROVER_assert(nrc == RC_OK && next == 0,
				 "array: next_key restarts at 0");
	} else if (key == max_entries - 1u) {
		__CPROVER_assert(nrc == -RC_NOENT,
				 "array: next_key after the last key is ENOENT");
	} else {
		__CPROVER_assert(nrc == RC_OK && next == key + 1u,
				 "array: next_key advances by one");
	}

	/* ---- refcount lifecycle over a bounded dup/free sequence ---- */
	impl_init();
	unsigned dups = nondet_uint();
	__CPROVER_assume(dups <= 3);
	for (unsigned i = 0; i < dups; i++)
		impl_dup();
	unsigned refs = 1u + dups;

	unsigned frees = nondet_uint();
	__CPROVER_assume(frees <= refs); /* every free matches one handler */
	for (unsigned i = 0; i < frees; i++)
		impl_free();

	if (frees == refs) {
		__CPROVER_assert(impl_destroyed == 1 && refcount == 0,
				 "array: impl destroyed exactly on last free");
	} else {
		__CPROVER_assert(impl_destroyed == 0 &&
					 refcount == refs - frees,
				 "array: impl alive while references remain");
	}
}
