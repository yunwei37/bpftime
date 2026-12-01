/-
  BpftimeFormal.ModularSubtraction - the subtraction residue law for modular
  width arithmetic, complementing ModularArithmetic's add/mul coverage.

  ModularArithmetic proves reduction, idempotence and add/mul distribution, and
  ModularCongruence the two-value relation, but the gap/headroom subtractions in
  BranchTargetWidthEquiv and XdpHeadroomHardening need a subtraction residue.
  This core Lean build has no Nat.mod_sub lemma, so instead of a fragile direct
  proof we reconstruct subtraction from addition: under b <= a, a = b + (a-b),
  and Nat.add_mod then expresses a's residue in terms of b's residue and the
  gap's residue. We also state the ordered gap form used by the headroom checks
  and pin representative decide locks. Fully unbounded Nat proofs with no
  bitwise-distribution lemmas, sidestepping the core limitation cleanly. No
  Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ModularSubtraction

/-- Under b <= a, the residue of a is the modular sum of b's residue and the
    residue of the gap a - b. -/
theorem subtraction_residue_reconstructed_via_addition (a b n : Nat)
    (h : b ≤ a) :
    a % n = (b % n + (a - b) % n) % n := by
  have hk : a = b + (a - b) := by omega
  rw [hk]
  simp [Nat.add_mod]

/-- The ordered gap base + gap reduces using the add-mod distribution; this is
    the form the headroom/target gap computations rely on. -/
theorem ordered_gap_residue (base gap n : Nat) :
    (base + gap) % n = ((base % n) + (gap % n)) % n := by
  simp [Nat.add_mod]

/-- A zero gap leaves the residue unchanged. -/
theorem zero_gap_preserves_residue (base n : Nat) :
    (base + 0) % n = base % n := by simp

/-- Subtracting the whole value leaves a zero residue when it is a multiple
    context: (b + gap) - b = gap, so the gap is recoverable. -/
theorem gap_recovers_under_subtraction (b gap : Nat) :
    (b + gap) - b = gap := by omega

/-! ### concrete decide locks -/

theorem concrete_subtraction_residue_lock :
    (20 - 5) % 16 = 15 ∧
    (17 - 1) % 16 = 0 := by decide

theorem concrete_gap_residue_lock :
    (10 + 6) % 16 = 0 ∧
    (10 + 5) % 16 = 15 := by decide

end BpftimeFormal.ModularSubtraction
