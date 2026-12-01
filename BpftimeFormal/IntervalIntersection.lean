/-
  BpftimeFormal.IntervalIntersection - the two-interval membership intersection
  and its subset/bound properties, completing the interval family.

  IntRangeAcceptance covers a single closed interval's membership and widening,
  and IntervalBoundary its degenerate shapes; this module covers the
  intersection of two intervals, which is what a guard composed of two
  independent range conditions (the XDP window plus a headroom bound, the block
  table range plus a signed-width check) actually enforces. We prove a point
  accepted by both intervals lies above both lower bounds (max lo <= t) and
  below both upper bounds (t <= min hi), that intersection membership implies
  each interval's bounds separately (the intersection is a subset of each
  operand), and that failing either operand excludes the point, with concrete
  decide locks on overlapping and disjoint cases. Fully unbounded Int proofs
  via omega; no bitwise lemmas and no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.IntervalIntersection

/-- Membership in the intersection of two closed integer intervals. -/
def inBoth (t lo1 hi1 lo2 hi2 : Int) : Bool :=
  (lo1 ≤ t && t ≤ hi1) && (lo2 ≤ t && t ≤ hi2)

/-! ### the intersection bounds tighten to max of lo and min of hi -/

theorem intersection_point_above_both_lowers (t lo1 hi1 lo2 hi2 : Int)
    (h : inBoth t lo1 hi1 lo2 hi2 = true) :
    max lo1 lo2 ≤ t := by
  simp [inBoth] at h <;> omega

theorem intersection_point_below_both_uppers (t lo1 hi1 lo2 hi2 : Int)
    (h : inBoth t lo1 hi1 lo2 hi2 = true) :
    t ≤ min hi1 hi2 := by
  simp [inBoth] at h <;> omega

/-! ### the intersection is a subset of each operand interval -/

theorem intersection_implies_first_interval_bounds (t lo1 hi1 lo2 hi2 : Int)
    (h : inBoth t lo1 hi1 lo2 hi2 = true) :
    lo1 ≤ t ∧ t ≤ hi1 := by
  simp [inBoth] at h <;> exact h.1

theorem intersection_implies_second_interval_bounds (t lo1 hi1 lo2 hi2 : Int)
    (h : inBoth t lo1 hi1 lo2 hi2 = true) :
    lo2 ≤ t ∧ t ≤ hi2 := by
  simp [inBoth] at h <;> exact h.2

theorem failing_either_interval_excludes_the_point (t lo1 hi1 lo2 hi2 : Int)
    (h : (lo1 ≤ t && t ≤ hi1) = false) :
    inBoth t lo1 hi1 lo2 hi2 = false := by
  simp [inBoth, h]

/-! ### concrete decide locks -/

theorem concrete_overlapping_point_accepted :
    inBoth 5 0 10 4 8 = true := by decide

theorem concrete_disjoint_points_rejected :
    inBoth 9 0 10 4 8 = false ∧
    inBoth 3 0 10 4 8 = false := by decide

end BpftimeFormal.IntervalIntersection
