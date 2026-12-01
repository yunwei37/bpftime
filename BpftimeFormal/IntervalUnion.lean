/-
  BpftimeFormal.IntervalUnion - the two-interval membership union, dual of
  IntervalIntersection.

  The interval family so far covers a single interval (IntRangeAcceptance), its
  degenerate shapes (IntervalBoundary) and the intersection of two intervals
  (IntervalIntersection). This module closes the set with the union: a guard
  that accepts when either of two independent range conditions holds. We prove
  membership in either operand interval implies union membership, the union is
  rejected only when both operands fail, and the union accepts everything the
  intersection accepts (the union is a superset of the intersection), with
  concrete decide locks covering a point in each operand and a point in neither.
  Fully unbounded Int/Bool proofs; no bitwise lemmas, no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.IntervalUnion

/-- Membership in the union of two closed integer intervals. -/
def inEither (t lo1 hi1 lo2 hi2 : Int) : Bool :=
  (lo1 ≤ t && t ≤ hi1) || (lo2 ≤ t && t ≤ hi2)

/-! ### each operand membership lifts into the union -/

theorem first_interval_lifts_into_union (t lo1 hi1 lo2 hi2 : Int)
    (h : (lo1 ≤ t && t ≤ hi1) = true) :
    inEither t lo1 hi1 lo2 hi2 = true := by
  simp [inEither, h]

theorem second_interval_lifts_into_union (t lo1 hi1 lo2 hi2 : Int)
    (h : (lo2 ≤ t && t ≤ hi2) = true) :
    inEither t lo1 hi1 lo2 hi2 = true := by
  simp [inEither, h]

/-! ### rejection requires both operands to fail -/

theorem union_rejected_only_when_both_intervals_fail (t lo1 hi1 lo2 hi2 : Int)
    (h1 : (lo1 ≤ t && t ≤ hi1) = false)
    (h2 : (lo2 ≤ t && t ≤ hi2) = false) :
    inEither t lo1 hi1 lo2 hi2 = false := by
  simp [inEither, h1, h2]

/-! ### the union is a superset of the intersection -/

theorem union_accepts_every_intersection_point (t lo1 hi1 lo2 hi2 : Int)
    (hb : ((lo1 ≤ t && t ≤ hi1) && (lo2 ≤ t && t ≤ hi2)) = true) :
    inEither t lo1 hi1 lo2 hi2 = true := by
  have h1 : (lo1 ≤ t && t ≤ hi1) = true :=
    (Bool.and_eq_true _ _).mp hb |>.1
  simp [inEither, h1]

/-! ### concrete decide locks -/

theorem concrete_point_in_first_accepted :
    inEither 5 0 10 20 30 = true := by decide

theorem concrete_point_in_second_accepted :
    inEither 25 0 10 20 30 = true := by decide

theorem concrete_point_in_neither_rejected :
    inEither 15 0 10 20 30 = false := by decide

end BpftimeFormal.IntervalUnion
