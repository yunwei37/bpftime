/*
 * CBMC bounded models of the first-ten kernel-utils helper pointer/buffer
 * contracts (runtime/src/bpf_helper.cpp) against the verifier prototypes
 * pinned by bpftime-verifier (PREVAIL linux/gpl/spec_prototypes.cpp).
 *
 * Three harnesses:
 *   harness_probe_read  bpf_probe_read / probe_read_kernel / probe_read_user
 *                       share one runtime function: negative-size rejection,
 *                       writes bounded to the destination window, and a
 *                       faulting source reported as -EFAULT.
 *   harness_csum_diff   bpf_csum_diff: 4-byte size alignment and the kernel
 *                       rule that a NULL buffer is only legal with size 0.
 *   harness_probe_zero  kernel zero-fill contract: a failed probe read leaves
 *                       no stale bytes in the destination buffer.
 *
 * Build variants (one macro drives every harness):
 *   -DHELPER_FIXED    faithful contract model, all assertions must hold
 *   -DHELPER_BUGGY    defects mirrored from current runtime paths, must fail
 *   -DHELPER_ABLATED  guard removed, must fail (proves the guard is load
 *                     bearing rather than decoration)
 */
#include <stdint.h>

#define EFAULT_NEG (-14)
#define EINVAL_NEG (-22)
#define DST_CAP 64u
#define ZF_CAP 16u

/* ------------------------------------------------------------------ */
/* Harness 1: probe_read pointer writability / buffer-size boundary    */
/* ------------------------------------------------------------------ */

/* Abstract fault-safe backend (process_vm_readv style): returns the number of
 * bytes fetched, always in [0,n]; an invalid source fetches nothing. */
static unsigned backend_fetch(unsigned n, int src_valid) {
  if (n == 0)
    return 0;
  if (!src_valid)
    return 0;
  unsigned got;
  __CPROVER_assume(got <= n);
  return got;
}

/* Mirrors bpftime_probe_read() with the fault-safe probe-read backend. */
static long model_probe_read(long size, int src_valid, unsigned *written) {
#ifdef HELPER_BUGGY
  /* Defect: the negative-size guard is missing, as in the raw-memcpy opt-in
   * backend. A negative s64 argument becomes a huge unsigned transfer. */
  unsigned n = (unsigned)size;
#else
  if (size < 0) {
    *written = 0;
    return EFAULT_NEG;
  }
  unsigned n = (unsigned)size;
#endif
  if (n == 0) {
    *written = 0;
    return 0;
  }
  unsigned got = backend_fetch(n, src_valid);
#ifdef HELPER_ABLATED
  /* Ablation: the full-length/fault check is collapsed to success. */
  *written = n;
  return 0;
#else
  if (got == n) {
    *written = n;
    return 0;
  }
  *written = got; /* partial bytes remain in the destination */
  return EFAULT_NEG;
#endif
}

void harness_probe_read(void) {
  long size;
  int src_valid;
  /* Verifier precondition (PTR_TO_WRITABLE_MEM + CONST_SIZE_OR_ZERO): a
   * valid call's size fits the destination window. Negative sizes are not
   * expressible through verified u32 arguments and only exercise the
   * runtime's own hardening. */
  __CPROVER_assume(size <= (long)DST_CAP);

  unsigned written;
  long rc = model_probe_read(size, src_valid, &written);

  /* A1: every byte written stays inside the destination window. */
  __CPROVER_assert(written <= DST_CAP,
                   "probe_read: write stays within destination buffer");
  /* A2: a faulting source with a nonzero request is reported as an error. */
  __CPROVER_assert(src_valid || size == 0 || rc < 0,
                   "probe_read: invalid source returns a negative errno");
  /* A3: zero size is a successful no-op. */
  __CPROVER_assert(size != 0 || rc == 0,
                   "probe_read: zero size succeeds without a write");
}

/* ------------------------------------------------------------------ */
/* Harness 2: csum_diff NULL/size admission contract                   */
/* ------------------------------------------------------------------ */

/* Mirrors the kernel bpf_csum_diff admission checks (kernel/bpf/helpers.c):
 * sizes are u32 multiples of 4, and a NULL buffer requires size == 0. */
static long model_csum_diff(int from_null, long from_size, int to_null,
                            long to_size) {
#ifdef HELPER_ABLATED
  /* Ablation: size validation removed entirely. */
#else
  if (from_size % 4 != 0 || to_size % 4 != 0)
    return EINVAL_NEG;
  if (from_size < 0 || to_size < 0)
    return EINVAL_NEG;
#endif
#ifdef HELPER_BUGGY
  /* Current runtime behavior (bpftime_csum_diff): NULL pointers are skipped
   * unconditionally, so a nonzero size paired with NULL is accepted and
   * silently contributes no words instead of returning -EINVAL. */
#else
  if ((from_size != 0 && from_null) || (to_size != 0 && to_null))
    return EINVAL_NEG;
#endif
  return 0; /* checksum value is irrelevant to the pointer/size contract */
}

void harness_csum_diff(void) {
  int from_null, to_null;
  long from_size, to_size;
  __CPROVER_assume(from_size >= -8 && from_size <= 64);
  __CPROVER_assume(to_size >= -8 && to_size <= 64);

  long rc = model_csum_diff(from_null, from_size, to_null, to_size);

  int malformed = (from_size % 4 != 0) || (to_size % 4 != 0) ||
                  (from_size < 0) || (to_size < 0);
  __CPROVER_assert(!malformed || rc == EINVAL_NEG,
                   "csum_diff: unaligned or negative size rejected");

  int null_violation =
      (from_size != 0 && from_null) || (to_size != 0 && to_null);
  __CPROVER_assert(!null_violation || rc == EINVAL_NEG,
                   "csum_diff: nonzero size with NULL buffer rejected");
}

/* ------------------------------------------------------------------ */
/* Harness 3: failed probe read zero-fill contract                     */
/* ------------------------------------------------------------------ */

/* Kernel contract (bpf_probe_read/_user/_kernel): on a failed fetch every
 * un-copied destination byte is zeroed, so stale buffer contents never leak
 * into a program observing an -EFAULT return. */
static void model_probe_zero_fill(unsigned char *dst, unsigned size,
                                  int src_valid) {
  unsigned got = src_valid ? size : 0;
#ifdef HELPER_FIXED
  for (unsigned i = got; i < size; i++)
    dst[i] = 0;
#elif defined(HELPER_BUGGY)
  /* Current runtime: a process_vm_readv failure leaves dst untouched. */
#else
  /* Ablation: only the first un-copied byte is cleared, not the whole tail. */
  if (got < size)
    dst[got] = 0;
#endif
}

void harness_probe_zero(void) {
  unsigned char dst[ZF_CAP];
  unsigned size;
  int src_valid;
  __CPROVER_assume(1 <= size && size <= ZF_CAP);
  for (unsigned i = 0; i < ZF_CAP; i++)
    dst[i] = (unsigned char)(i + 1u); /* stale contents before the call */

  model_probe_zero_fill(dst, size, src_valid);

  __CPROVER_assert(src_valid || dst[size - 1u] == 0,
                   "probe_read: failed fetch zero-fills the destination tail");
}
