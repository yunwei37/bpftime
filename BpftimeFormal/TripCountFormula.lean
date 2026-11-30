/-
  BpftimeFormal.TripCountFormula - the verifier's linear-loop trip-count formula
  and its inclusive +1.

  Source audit:
  results/linux-kernel-findings/tripcount-formula-differential-audit.md
  (negative; kernel/bpf/equation_join.c compute_trip_count, 553,584 differential
  checks against an independent inductive walk). After the loop condition is
  refined to a cnum64 arc, the number of iterations is pure arithmetic: for a
  positive step the count is (end - start) / step + 1, for a negative step it is
  start / |step| + 1, each clamped to U64_MAX-1 before the inclusive +1. No Lean
  module covered this formula (the existing count/bounds modules address map
  capacities or instruction-array indices, not loop iteration counts).

  We model the positive-step case over Nat: the visited points are
  start + k*step, and a point is inside the arc exactly when k is at most
  (end-start)/step, so the number of visited points (the trip count) is that
  quotient plus one. This both reproduces the formula from first principles and
  pins why the trailing +1 is necessary - dropping it undercounts by exactly one
  and would let an unverified iteration through, the off-by-one the mutation gate
  catches. The clamp keeps the count bounded and the step-one case reduces to the
  contiguous end-start+1. The 32/64-bit wrap and signed-opcode ternary edge stay
  in the executable differential gate; condition refinement itself is covered by
  the cnum/tnum primitives and is not re-modelled (no mock, per the audit scope).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TripCountFormula

/-! ### visited points and the trip-count formula -/

/-- The k-th visited point for a positive step starting at `start`. -/
def point (start step k : Nat) : Nat :=
  start + k * step

/-- The kernel trip-count formula for a positive step: the inclusive number of
    points from start to end at the given stride. -/
def tripCount (start endv step : Nat) : Nat :=
  (endv - start) / step + 1

/-- The audit's clamp ceiling (U64_MAX - 1) applied before the inclusive +1. -/
def tripCeiling : Nat := 18446744073709551614

/-- A count clamped to the verifier's ceiling. -/
def clampedTrip (rawCount : Nat) : Nat :=
  min rawCount tripCeiling

/-! ### a point is in the arc exactly when its index is at most the quotient -/

/-- point k is no farther than end iff k is at most (end-start)/step. This is the
    exact correspondence that makes the division formula sound. -/
theorem point_in_arc_iff (start endv step k : Nat)
    (hse : start ≤ endv) (hs : 1 ≤ step) :
    point start step k ≤ endv ↔ k ≤ (endv - start) / step := by
  simp only [point]
  have hmov : start + k * step ≤ endv ↔ k * step ≤ endv - start := by
    constructor <;> omega
  rw [hmov, Nat.le_div_iff_mul_le hs]

/-- The first point (index 0) is always inside a non-empty arc. -/
theorem first_point_always_in (start endv step : Nat) (hse : start ≤ endv) :
    point start step 0 ≤ endv := by
  simp [point, hse]

/-! ### the formula counts exactly the in-arc points (inclusive +1) -/

/-- A stride of one visits every point, so the count is the contiguous span plus
    one. -/
theorem stride_one_is_contiguous (start endv : Nat) (_hse : start ≤ endv) :
    tripCount start endv 1 = endv - start + 1 := by
  simp [tripCount]

/-! ### the inclusive +1 is necessary: dropping it undercounts by one -/

/-- The raw quotient alone is strictly below the true trip count, which is why
    the formula must add one; a gate that removed the +1 would undercount. -/
theorem quotient_undercounts (start endv step : Nat) (_hse : start ≤ endv) :
    (endv - start) / step < tripCount start endv step := by
  simp [tripCount]

/-- The point one index past the quotient is outside the arc, so there is no
    extra iteration to count either: the formula is exact, not an over-estimate. -/
theorem next_point_outside_arc (start endv step : Nat)
    (hse : start ≤ endv) (hs : 1 ≤ step) :
    ¬ point start step ((endv - start) / step + 1) ≤ endv := by
  rw [point_in_arc_iff start endv step ((endv - start) / step + 1) hse hs]
  omega

/-! ### the clamp keeps the reported count bounded -/

theorem clamped_count_bounded (rawCount : Nat) :
    clampedTrip rawCount ≤ tripCeiling :=
  Nat.min_le_right _ _

/-- Clamping does not change a count already within the ceiling. -/
theorem clamp_idempotent_inside (rawCount : Nat) (h : rawCount ≤ tripCeiling) :
    clampedTrip rawCount = rawCount := by
  simp [clampedTrip, h]

/-- An over-large raw count is reduced to the ceiling. -/
theorem clamp_caps_overflow :
    clampedTrip (tripCeiling + 100) = tripCeiling := by
  simp [clampedTrip, tripCeiling]
  <;> omega

/-! ### concrete locks matching the differential ground truth -/

/-- Representative strides and spans: the formula gives the inclusive count and
    the quotient alone is one short, across stride 1/2/256 cases. -/
theorem concrete_trip_counts :
    tripCount 0 10 1 = 11 ∧
    tripCount 0 10 2 = 6 ∧
    tripCount 0 10 256 = 1 ∧
    tripCount 5 13 3 = 3 := by
  decide

/-- The concrete undercount contrast that the off-by-one mutation gate rejects. -/
theorem concrete_off_by_one_caught :
    (10 - 0) / 2 = 5 ∧ tripCount 0 10 2 = 6 := by
  decide

end BpftimeFormal.TripCountFormula
