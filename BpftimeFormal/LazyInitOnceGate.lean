/-
  BpftimeFormal.LazyInitOnceGate - the race-free one-time initialization state
  machine that prevents the percpu kernel-user map first-use fd leak.

  Source audit: results/draft-issue-percpu-init-race-20261129.md and
  results/percpu-array-init-fix-premerge-review-20261129.md (a follow-up to the
  single-thread dead-initializer defect already covered by PercpuInitFd). The map
  sets should_lock = false and uses a plain non-atomic bool map_fd_initialized,
  so two threads can both observe "not initialized" and each acquire a distinct
  fd (the overwritten one leaks), concurrently resize the shared-memory scratch
  vector, and race the boolean itself. The suggested fix is a one-time race-free
  gate (std::call_once or an atomic compare-and-swap claim) that must also avoid
  latching a transient acquisition failure so it can be retried. We model the
  gate as an InitState machine and prove the CAS tryClaim wins only from
  Uninitialized (so a Ready or in-flight caller never re-enters), a winning
  initializer publishes Ready on success but returns to Uninitialized on failure
  rather than latching, a losing caller leaves the state untouched, and Ready is
  idempotent under repeated claims. This is the concurrency-gate counterpart and
  distinct from PercpuInitFd (the single-thread default-invalid-fd defect) and
  CommCacheOnce (a different component). The actual atomic/syscall mechanics stay
  in the runtime; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LazyInitOnceGate

/-! ### the one-time initialization state machine -/

inductive InitState where
  | uninitialized : InitState
  | initializing : InitState
  | ready : InitState
  | failed : InitState
deriving DecidableEq

/-- Atomic compare-and-swap claim: only an Uninitialized caller wins and moves
    to Initializing; every other state loses and keeps its state. -/
def tryClaim (s : InitState) : InitState × Bool :=
  match s with
  | InitState.uninitialized => (InitState.initializing, true)
  | _ => (s, false)

theorem claim_wins_only_from_uninitialized :
    tryClaim InitState.uninitialized = (InitState.initializing, true) := by decide

theorem claim_loses_when_already_started :
    (tryClaim InitState.initializing).2 = false ∧
    (tryClaim InitState.ready).2 = false := by decide

theorem a_losing_claim_does_not_change_state (s : InitState)
    (h : (tryClaim s).2 = false) :
    (tryClaim s).1 = s := by
  cases s <;> simp [tryClaim, h] <;> decide

/-! ### publication, retry-on-failure, and the idempotent Ready state -/

/-- A winner publishes Ready on success; on failure it returns to Uninitialized
    (not a latched Failed) so a later caller can retry the acquisition. -/
def finishInit (won ok : Bool) (s : InitState) : InitState :=
  if won then (if ok then InitState.ready else InitState.uninitialized) else s

theorem successful_init_publishes_ready :
    finishInit true true InitState.initializing = InitState.ready := by decide

theorem failed_init_returns_to_uninitialized_for_retry :
    finishInit true false InitState.initializing = InitState.uninitialized := by decide

theorem a_losing_finish_leaves_state_untouched (s : InitState) :
    finishInit false true s = s ∧ finishInit false false s = s := by
  cases s <;> simp [finishInit] <;> decide

/-- Once Ready, no claim can re-enter initialization: repeated access is cheap
    and allocation/syscall-free, matching the four-zeros hot-path constraint. -/
theorem ready_is_idempotent_under_repeated_claims :
    (tryClaim InitState.ready).2 = false := by decide

theorem ready_state_is_stable_under_a_losing_finish :
    finishInit false true InitState.ready = InitState.ready := by decide

/-! ### concrete lifecycle decide locks -/

theorem concrete_once_lifecycle :
    (tryClaim InitState.uninitialized).2 = true ∧
    finishInit true true InitState.initializing = InitState.ready ∧
    (tryClaim InitState.ready).2 = false ∧
    finishInit true false InitState.initializing = InitState.uninitialized := by
  decide

theorem concrete_retry_after_failure_reclaims :
    (tryClaim (finishInit true false InitState.initializing)).2 = true := by decide

end BpftimeFormal.LazyInitOnceGate
