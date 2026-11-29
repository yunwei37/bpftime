/*
 * CBMC bounded model of the kernel-user array map stride contract.
 *
 * Mirrors kernel v6.12 kernel/bpf/arraymap.c: the element for `key` is placed
 * at byte offset  key * round_up(value_size, 8), and the backing store is
 * allocated as max_entries * round_up(value_size, 8) bytes.
 *
 * Two implementations are checked against the kernel layout over NONDET
 * value_size in [1,64] and key in [0,MAX_ENTRIES):
 *   FIXED: user offset = key * round_up(value_size, 8)  (== kernel)
 *   BUGGY: user offset = key * value_size               (packed, diverges)
 *
 * Build one variant by defining -DSTRIDE_FIXED or -DSTRIDE_BUGGY.
 */
#include <stdint.h>

#define MAX_ENTRIES 8
#define KERNEL_ROUND 8

/* User-side alignment. The ABLATED build collapses it to 1 (round_up becomes
 * the identity); this must FAIL, proving the 8-byte stride is load-bearing. */
#ifdef STRIDE_ABLATED
#define USER_ROUND 1
#else
#define USER_ROUND 8
#endif

static unsigned round_up(unsigned x, unsigned base) {
  return ((x + (base - 1)) / base) * base;
}

/* Ground-truth kernel addressing: always 8-byte stride. */
static unsigned kernel_offset(unsigned value_size, unsigned key) {
  return key * round_up(value_size, KERNEL_ROUND);
}

#if defined(STRIDE_FIXED) || defined(STRIDE_ABLATED)
static unsigned user_offset(unsigned value_size, unsigned key) {
  return key * round_up(value_size, USER_ROUND);
}
#elif defined(STRIDE_BUGGY)
static unsigned user_offset(unsigned value_size, unsigned key) {
  return key * value_size;
}
#else
#error "define STRIDE_FIXED, STRIDE_BUGGY or STRIDE_ABLATED"
#endif

void harness(void) {
  unsigned value_size;
  unsigned key;

  /* Bounded symbolic domains, matching the z3 SMT model. */
  __CPROVER_assume(1 <= value_size && value_size <= 64);
  __CPROVER_assume(key < MAX_ENTRIES);

  unsigned koff = kernel_offset(value_size, key);
  unsigned uoff = user_offset(value_size, key);

  /* Contract: a userspace access must land on the kernel element's window. */
  __CPROVER_assert(uoff == koff, "stride: user offset equals kernel offset");
}
