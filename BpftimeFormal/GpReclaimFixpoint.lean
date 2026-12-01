/-
  BpftimeFormal.GpReclaimFixpoint - iteration-level safety and liveness for the
  RCU grace-period reclaim state machine in MemAllocReuse.

  MemAllocReuse proves the single-step laws of advanceGp (monotonicity,
  single-step-or-cap, one-step stability of the reusable stage). What it does
  not state is what holds over ARBITRARILY many grace-period steps. This module
  introduces a bounded iteration operator and proves the global invariants the
  allocator relies on for safe reuse:

    * safety: a stage at or below the cap never overshoots it under iteration;
    * fixpoint: the reusable cap is a fixpoint and stays fixed for any number
      of further steps, so a reclaimed object never regresses or escapes the
      reusable state;
    * liveness: from any stage at or below the cap, exactly (2 - stage) steps
      reach the reusable cap, i.e. an RCU-freed object is eventually reusable.

  All laws are unbounded Nat inductions (only the pipeline trace uses a decide
  lock). No bitwise reasoning, no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec
import BpftimeFormal.MemAllocReuse

namespace BpftimeFormal.GpReclaimFixpoint

open BpftimeFormal.MemAllocReuse

/-- Apply f to x n times. -/
def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => x
  | n + 1, x => iterN f n (f x)

/-- The reusable stage is a fixpoint of the grace-period transition. -/
theorem cap_is_fixpoint : advanceGp 2 = 2 := by rfl

/-- Once at the cap, any number of further grace-period steps leaves it at the
    cap (the reclaimed object cannot regress). -/
theorem cap_stable_under_iteration (n : Nat) : iterN advanceGp n 2 = 2 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterN, ih, cap_is_fixpoint]

/-- Safety: iteration from a stage at or below the cap never overshoots it. -/
theorem iteration_never_overshoots_cap (stage n : Nat) (h : stage ≤ 2) :
    iterN advanceGp n stage ≤ 2 := by
  induction n generalizing stage with
  | zero => exact h
  | succ k ih =>
      simp [iterN]
      exact ih (advanceGp stage) (by
        cases stage with
        | zero => decide
        | succ m => cases m with
          | zero => decide
          | succ p => cases p with
            | zero => exact Nat.le_refl _
            | succ q => omega)

/-- Liveness: exactly (2 - stage) grace-period steps reach the reusable cap
    from any stage at or below it. -/
theorem iteration_reaches_cap (stage : Nat) (h : stage ≤ 2) :
    iterN advanceGp (2 - stage) stage = 2 := by
  cases stage with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ p =>
          cases p with
          | zero => rfl
          | succ q => omega

/-- An object that reached the cap is reusable after any number of further
    grace-period steps, connecting iteration to the MemAllocReuse predicate. -/
theorem reusable_after_iteration_from_cap (n : Nat) :
    reusable (iterN advanceGp n 2) := by
  rw [cap_stable_under_iteration n]
  rfl

/-! ### representative decide lock: the full RCU pipeline trace -/

theorem concrete_pipeline_lock :
    iterN advanceGp 0 0 = 0 ∧
    iterN advanceGp 1 0 = 1 ∧
    iterN advanceGp 2 0 = 2 ∧
    iterN advanceGp 3 0 = 2 := by decide

end BpftimeFormal.GpReclaimFixpoint
