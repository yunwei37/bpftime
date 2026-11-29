/*
 * CBMC bounded models of helper errno/return-value translation and
 * reentrancy contracts (runtime/src/bpf_helper.cpp).
 *
 * Two harnesses:
 *   harness_map_errno   kernel_map_helper_result(): the BPF-helper boundary
 *                       converts libc-style "-1 + host errno" into a kernel
 *                       negative errno, passes other negatives through and
 *                       normalizes every non-negative result to 0.
 *   harness_tail_depth  the thread_local tail-call depth counter with its
 *                       RAII guard: nesting is bounded by MAX_TAIL_CALL_CNT
 *                       (32), over-limit attempts are rejected, and balanced
 *                       enter/exit sequences leave no residual depth.
 *   harness_tail_limit  deterministic 33-deep sequence proving the limit
 *                       rejects at least one attempt.
 *
 * Build variants (one macro drives every harness):
 *   -DERR_FIXED    faithful contract model
 *   -DERR_BUGGY    raw errno leak / missing RAII decrement (the admission
 *                  limit stays intact, so harness_tail_limit remains green
 *                  in this variant by construction)
 *   -DERR_ABLATED  errno fallback / depth admission check removed
 */
#include <stdint.h>

#define EINVAL_NEG (-22)
#define MAX_DEPTH 32u

/* ------------------------------------------------------------------ */
/* Harness 1: map helper errno translation boundary                    */
/* ------------------------------------------------------------------ */

static long model_map_result(long backend_result, int host_errno) {
#ifdef ERR_BUGGY
  /* Defect: the libc result leaks raw across the BPF-helper boundary:
   * positive backend values are not normalized and -1 is not translated. */
  return backend_result;
#elif defined(ERR_ABLATED)
  if (backend_result >= 0)
    return 0;
  if (backend_result != -1)
    return backend_result;
  /* Defect: the errno==0 fallback collapses a failure to success. */
  return 0;
#else
  if (backend_result >= 0)
    return 0;
  if (backend_result != -1)
    return backend_result;
  return -(host_errno != 0 ? host_errno : 22); /* -EINVAL fallback */
#endif
}

void harness_map_errno(void) {
  long backend_result;
  int host_errno;
  __CPROVER_assume(host_errno >= 0 && host_errno <= 4095);

  long rc = model_map_result(backend_result, host_errno);

  /* E1: every non-negative backend result is normalized to zero. */
  __CPROVER_assert(backend_result < 0 || rc == 0,
                   "map helper: success is normalized to 0");
  /* E2: every failure crosses the boundary as a negative errno. */
  __CPROVER_assert(backend_result >= 0 || rc < 0,
                   "map helper: failure returns a negative errno");
  /* E3: -1 with no host errno deterministically maps to -EINVAL. */
  __CPROVER_assert(
      !(backend_result == -1 && host_errno == 0) || rc == EINVAL_NEG,
      "map helper: -1 with errno 0 maps to -EINVAL");
}

/* ------------------------------------------------------------------ */
/* Harness 2/3: tail-call reentrancy depth state machine               */
/* ------------------------------------------------------------------ */

static unsigned depth = 0;

static long tail_enter(void) {
#ifdef ERR_ABLATED
  /* Ablation: the MAX_TAIL_CALL_CNT admission check is removed. */
#else
  if (depth >= MAX_DEPTH)
    return -1;
#endif
  depth++;
  return 0;
}

static void tail_exit(void) {
#ifdef ERR_BUGGY
  /* Defect: the RAII guard's scope-exit decrement is missing, so each
   * completed nested call leaks one depth level. */
#else
  if (depth > 0)
    depth--;
#endif
}

void harness_tail_depth(void) {
  unsigned n;
  __CPROVER_assume(n <= 40);

  /* Nested semantics: all entries happen before any scope exit, mirroring a
   * chain of tail calls still on the stack. The high-water mark captures the
   * peak nesting while entries are still active. */
  unsigned accepted = 0;
  unsigned max_depth = 0;
  for (unsigned i = 0; i < n; i++) {
    if (tail_enter() == 0) {
      accepted++;
      if (depth > max_depth)
        max_depth = depth;
    }
  }
  for (unsigned i = 0; i < accepted; i++)
    tail_exit();

  /* R1: peak nesting never exceeds the kernel limit. */
  __CPROVER_assert(max_depth <= MAX_DEPTH,
                   "tail_call: nesting bounded by MAX_TAIL_CALL_CNT");
  /* R2: every accepted level is released on scope exit (no leak). */
  __CPROVER_assert(depth == 0,
                   "tail_call: no residual depth after balanced calls");
}

void harness_tail_limit(void) {
  unsigned rejected = 0;
  unsigned accepted = 0;
  for (unsigned i = 0; i < MAX_DEPTH + 1u; i++) {
    if (tail_enter() < 0)
      rejected++;
    else
      accepted++;
  }
  for (unsigned i = 0; i < accepted; i++)
    tail_exit();
  /* R3: a 33-deep nested chain must reject at least one attempt. */
  __CPROVER_assert(rejected >= 1,
                   "tail_call: over-limit nesting attempt is rejected");
}
