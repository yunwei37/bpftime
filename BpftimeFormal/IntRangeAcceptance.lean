/-
  BpftimeFormal.IntRangeAcceptance - the signed interval membership gate and its
  monotonicity, a shared arithmetic foundation for the XDP window, jump target
  and local-call range checks.

  Several audited gates reduce to the same signed integer predicate: accept a
  target exactly when lo <= target <= hi (XdpPacketWindow tail/head bounds,
  BranchTargetWidthEquiv block-table range, LocalCallStackBound target gate,
  JmpOffset two-sided guard). This module factors that gate into one place and
  proves the unbounded properties every consumer relies on without bitwise
  lemmas: an accepted target satisfies both bounds, a target strictly below lo
  or strictly above hi is rejected, and acceptance is monotone under interval
  widening (lo2 <= lo1 and hi1 <= hi2 imply every target accepted in the narrow
  interval is accepted in the wide one), so relaxing a bound can only turn a
  reject into an accept and never invalidate a prior acceptance. Concrete decide
  locks pin the in-range, below-lo and above-hi cases. This is a general
  arithmetic module rather than a duplicate of any subsystem-specific gate;
  those modules keep their domain framing while this owns the shared Int range
  reasoning. No Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.IntRangeAcceptance

/-- Signed closed-interval membership. -/
def intInRange (target lo hi : Int) : Bool :=
  lo ≤ target && target ≤ hi

/-! ### acceptance implies both bounds -/

theorem accepted_target_satisfies_both_bounds (target lo hi : Int)
    (h : intInRange target lo hi = true) :
    lo ≤ target ∧ target ≤ hi := by
  simp [intInRange] at h
  exact h

theorem accepted_target_above_lower_bound (target lo hi : Int)
    (h : intInRange target lo hi = true) :
    lo ≤ target :=
  (accepted_target_satisfies_both_bounds target lo hi h).1

theorem accepted_target_below_upper_bound (target lo hi : Int)
    (h : intInRange target lo hi = true) :
    target ≤ hi :=
  (accepted_target_satisfies_both_bounds target lo hi h).2

/-! ### the two rejection sides -/

theorem target_below_lo_is_rejected (target lo hi : Int)
    (h : target < lo) :
    intInRange target lo hi = false := by
  simp [intInRange] <;> omega

theorem target_above_hi_is_rejected (target lo hi : Int)
    (h : target > hi) :
    intInRange target lo hi = false := by
  simp [intInRange] <;> omega

/-! ### monotonicity under interval widening -/

/-- A wider interval accepts a superset: widening cannot revoke a prior
    acceptance, it can only admit previously rejected targets. -/
theorem wider_interval_accepts_a_superset (t lo1 hi1 lo2 hi2 : Int)
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : intInRange t lo1 hi1 = true) :
    intInRange t lo2 hi2 = true := by
  have hr : lo1 ≤ t ∧ t ≤ hi1 := by
    simp [intInRange] at h
    exact hr
  simp [intInRange] <;> omega

/-! ### concrete decide locks -/

theorem concrete_membership_locks :
    intInRange 5 0 10 = true ∧
    intInRange 0 0 10 = true ∧
    intInRange 10 0 10 = true := by decide

theorem concrete_rejection_locks :
    intInRange (-1) 0 10 = false ∧
    intInRange 11 0 10 = false := by decide

end BpftimeFormal.IntRangeAcceptance
