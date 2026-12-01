/-
  BpftimeFormal.RepeatedApply - the shared n-fold iteration induction behind the
  repeated-step counters across the codebase.

  Many modules define a "apply the unit step n times" counter and re-prove its
  behaviour: BpfIndexOpenAddr acquireN/closeN (linear-probe steps),
  LocalCallStackBound enterN (call depth), TailCallDepthGuard enterN (RAII
  depth), and any n-grow slot accounting. They all reduce to the same
  higher-order iteration repeatApply f z n. This module factors that pattern and
  proves the stable unbounded core without bitwise lemmas: zero applications is
  the identity, repeating the increment step equals z + n by structural
  induction (add_succ), and each extra application grows the result by exactly
  one, with concrete decide locks. The harder inverse (a decrement balancing an
  increment under Nat saturating subtraction) is intentionally left to the
  domain modules that carry the needed non-underflow precondition, rather than
  forcing a fragile generic proof here. This is a shared induction foundation,
  not a duplicate of any counter-specific module; those keep their step meaning
  while this owns the n-fold iteration laws. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RepeatedApply

/-- Apply f to z, n times. -/
def repeatApply (f : Nat → Nat) (z n : Nat) : Nat :=
  match n with
  | 0 => z
  | n + 1 => f (repeatApply f z n)

/-- The unit increment step shared by every grow-only counter. -/
def inc (x : Nat) : Nat := x + 1

/-! ### zero applications and the increment iteration law -/

theorem zero_applications_is_identity (f : Nat → Nat) (z : Nat) :
    repeatApply f z 0 = z := by
  simp [repeatApply]

theorem repeating_increment_is_addition (z n : Nat) :
    repeatApply inc z n = z + n := by
  induction n with
  | zero => simp [repeatApply]
  | succ n ih =>
    unfold repeatApply
    rw [ih]
    exact Nat.add_succ z n

theorem one_more_application_grows_by_one (z n : Nat) :
    repeatApply inc z (n + 1) = repeatApply inc z n + 1 := by
  simp [repeatApply, inc]

/-- A grow-only counter never decreases as the application count rises. -/
theorem repeated_increment_is_monotone (z n m : Nat) (h : n ≤ m) :
    repeatApply inc z n ≤ repeatApply inc z m := by
  rw [repeating_increment_is_addition, repeating_increment_is_addition]
  omega

/-! ### concrete decide locks -/

theorem concrete_iteration_locks :
    repeatApply inc 10 3 = 13 ∧
    repeatApply inc 0 0 = 0 ∧
    repeatApply inc 5 0 = 5 ∧
    repeatApply inc 0 4 = 4 := by decide

theorem concrete_growth_step_lock :
    repeatApply inc 7 2 = 8 ∧
    repeatApply inc 7 1 = 7 := by decide

end BpftimeFormal.RepeatedApply
