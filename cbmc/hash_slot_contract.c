/*
 * CBMC bounded model of the per-thread hash lookup slot pool contract.
 *
 * Counterpart of smt_hash_lookup_slots.py and the
 * fix/kernel-hash-map-lookup-slots patch. The old code used one process-wide
 * value buffer, so concurrent lookups returned aliasing pointers and the
 * second overwrote the first. The fix gives each thread a rotating pool of
 * POOL_SIZE buffers: lookup k returns slot (k mod POOL_SIZE).
 *
 * Contracts checked over a bounded call horizon (0..HORIZON):
 *   C1 distinct-in-window: two distinct calls within POOL_SIZE consecutive
 *      calls never receive the same slot (live pointers stay disjoint);
 *   C2 capacity: every returned slot index is in [0, POOL_SIZE).
 *
 * Build variants:
 *   -DPOOL_FIXED   POOL_SIZE=8, correct modulo   -> both hold (SUCCESSFUL)
 *   -DPOOL_BUGGY   POOL_SIZE=1 (single buffer)   -> C1 fails (aliasing)
 *   -DPOOL_ABLATED POOL_SIZE=8 but modulo removed -> C2 fails (out of range)
 */
#include <stdint.h>

#define HORIZON 64
/* Distinctness window is fixed to the production pool size (8), independent
 * of the variant's own pool, so the BUGGY single-buffer build cannot make the
 * symbolic path infeasible and pass vacuously. */
#define WINDOW 8

#if defined(POOL_FIXED)
#define POOL_SIZE 8
#elif defined(POOL_BUGGY)
#define POOL_SIZE 1
#elif defined(POOL_ABLATED)
#define POOL_SIZE 8
#else
#error "define POOL_FIXED, POOL_BUGGY or POOL_ABLATED"
#endif

/* Correct rotating-pool assignment. */
static unsigned correct_slot(unsigned call_index, unsigned pool) {
  return call_index % pool;
}

/* The assignment under test. ABLATED drops the modulo entirely. */
static unsigned user_slot(unsigned call_index, unsigned pool) {
#ifdef POOL_ABLATED
  return call_index;
#else
  return call_index % pool;
#endif
}

static unsigned udiff(unsigned a, unsigned b) {
  return a > b ? a - b : b - a;
}

void harness(void) {
  unsigned i, j;
  __CPROVER_assume(i < HORIZON && j < HORIZON && i != j);
  __CPROVER_assume(udiff(i, j) < WINDOW); /* one production-pool window */

  /* C1: distinct calls inside the window must not alias one slot. */
  __CPROVER_assert(user_slot(i, POOL_SIZE) != user_slot(j, POOL_SIZE),
                   "hash: distinct lookups in window get disjoint slots");

  /* C2: any lookup index maps inside the pool's range. */
  unsigned k;
  __CPROVER_assume(k < HORIZON);
  __CPROVER_assert(user_slot(k, POOL_SIZE) < POOL_SIZE,
                   "hash: slot index within pool capacity");

  /* Reference identity: the tested assignment equals the correct one. */
  __CPROVER_assert(user_slot(k, POOL_SIZE) == correct_slot(k, POOL_SIZE),
                   "hash: user slot matches correct rotating assignment");
}
