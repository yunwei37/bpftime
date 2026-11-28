/*
 * CBMC bounded model of the ringbuf reserve() admission contract.
 *
 * Counterpart of smt_ringbuf_reserve.py and ringbuf_map.cpp::reserve().
 * Each record occupies
 *     total = round_up(size + HDR_SZ, 8)
 * bytes; free_tail = ring_size - offset. reserve() must accept exactly when
 * the aligned record fits the remaining tail, and a global prefilter
 * (total <= ring_size) guarantees that a wrapping record, reset to position 0,
 * still fits. No accepted record may run past the end of the ring.
 *
 * The ring size is nondeterministic over a bounded set of power-of-two sizes,
 * so small rings paired with large records can genuinely violate the
 * prefilter — otherwise the oversize case would be unreachable and A2 would
 * hold vacuously.
 *
 * Build variants:
 *   -DRING_FIXED    correct total-based tail check, prefilter present
 *   -DRING_BUGGY    tail check uses payload `size`, ignoring header+alignment
 *   -DRING_ABLATED  prefilter removed (oversize records are not excluded)
 */
#include <stdint.h>

#define HDR_SZ 8u
#define MAX_SIZE 512u

static unsigned round_up8(unsigned x) {
  return ((x + 7u) / 8u) * 8u;
}

static int is_power_of_two(unsigned r) {
  return r == 64u || r == 128u || r == 256u || r == 512u ||
         r == 1024u || r == 2048u || r == 4096u;
}

void harness(void) {
  unsigned size;
  unsigned offset;
  unsigned ring_size;
  __CPROVER_assume(1 <= size && size <= MAX_SIZE);
  __CPROVER_assume(is_power_of_two(ring_size));
  __CPROVER_assume(offset < ring_size);

  unsigned total = round_up8(size + HDR_SZ);
  unsigned free_tail = ring_size - offset;

#ifdef RING_FIXED
  /* Global prefilter: no record larger than the whole ring is ever admitted. */
  __CPROVER_assume(total <= ring_size);
  int accept = (total <= free_tail);
#elif defined(RING_BUGGY)
  __CPROVER_assume(total <= ring_size);
  /* Defect: compares the payload size, forgetting header + 8-byte alignment. */
  int accept = (size <= free_tail);
#elif defined(RING_ABLATED)
  /* Prefilter dropped; admission still uses the correct tail test. */
  int accept = (total <= free_tail);
#else
#error "define RING_FIXED, RING_BUGGY or RING_ABLATED"
#endif

  /* A1 tail safety: an accepted record on the current tail never overruns. */
  __CPROVER_assert(!accept || (offset + total <= ring_size),
                   "ringbuf: accepted record fits the remaining tail");

  /* A2 global fit (the prefilter): every record under consideration fits the
   * ring, so a wrap reset to position 0 cannot overflow. */
  __CPROVER_assert(total <= ring_size,
                   "ringbuf: record fits the ring (wrap prefilter)");
}
