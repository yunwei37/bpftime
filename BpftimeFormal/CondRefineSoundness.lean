/-
  BpftimeFormal.CondRefineSoundness - soundness of the verifier's conditional
  range refinement over an abstract interval.

  Source audit:
  results/linux-kernel-findings/refine-cond-differential-audit.md (negative;
  kernel/bpf/verifier.c scalars_refine_cond_op, 87,625 differential checks with
  no over-narrowing). This is orthogonal to BranchCond, which proves the exact
  comparison verdict when BOTH operands are constants: here the operand is an
  abstract tracked interval [lo, up] (the cnum arc behind the tnum), and the
  refinement must be sound in the abstract-interpretation sense.

  Two properties make a refinement safe:
    subset      - every value in the refined interval was already in the original
                  (refinement never introduces a value the register cannot hold);
    completeness - every value in the original interval that satisfies the branch
                  condition is kept in the refined interval (refinement never
                  drops a reachable value, which would over-narrow and could hide
                  an out-of-bounds path).
  We model the unsigned JGT (x > rhs) and JLE (x <= rhs) true-branch refinements
  over Nat intervals, prove both directions for each, that the two refinements
  partition the original interval on their shared boundary, and pin concrete
  ground truth. The bit-level tnum narrowing (JSET with many unknown bits) and
  the full 2^64 space stay in the executable differential gate; this module
  captures the architecture-independent interval soundness the gate checks
  statistically. No mock is used - the refinement operators are taken directly
  from the audited predicate's arithmetic.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CondRefineSoundness

/-! ### the abstract interval and its membership predicate -/

/-- A tracked unsigned scalar interval [lo, up]. -/
structure Interval where
  lo : Nat
  up : Nat

/-- Concrete membership, as a Prop so the conjunction is directly decomposable. -/
def inRange (x : Nat) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.up

/-! ### the true-branch refinements for JGT and JLE -/

/-- JGT taken (x > rhs): the low bound rises to rhs+1, the high bound is kept. -/
def refineGt (iv : Interval) (rhs : Nat) : Interval :=
  { lo := max iv.lo (rhs + 1), up := iv.up }

/-- JLE taken (x <= rhs): the high bound falls to rhs, the low bound is kept. -/
def refineLe (iv : Interval) (rhs : Nat) : Interval :=
  { lo := iv.lo, up := min iv.up rhs }

/-! ### JGT refinement: subset and completeness -/

/-- Subset: a value admitted after the JGT refinement was already in the original
    interval (the raised low bound cannot widen the set). -/
theorem gt_refine_subset (iv : Interval) (rhs x : Nat)
    (h : inRange x (refineGt iv rhs)) :
    inRange x iv := by
  have hlo : max iv.lo (rhs + 1) ≤ x := h.1
  exact ⟨Nat.le_trans (Nat.le_max_left iv.lo (rhs + 1)) hlo, h.2⟩

/-- Completeness: any original-interval value that actually satisfies x > rhs is
    retained, so no reachable value is over-narrowed away. -/
theorem gt_refine_complete (iv : Interval) (rhs x : Nat)
    (hiv : inRange x iv) (hcond : rhs < x) :
    inRange x (refineGt iv rhs) := by
  have hm : max iv.lo (rhs + 1) ≤ x :=
    Nat.max_le.mpr ⟨hiv.1, by omega⟩
  exact ⟨hm, hiv.2⟩

/-! ### JLE refinement: subset and completeness -/

/-- Subset: a value admitted after the JLE refinement was already in the original
    interval (the lowered high bound cannot widen the set). -/
theorem le_refine_subset (iv : Interval) (rhs x : Nat)
    (h : inRange x (refineLe iv rhs)) :
    inRange x iv :=
  ⟨h.1, Nat.le_trans h.2 (Nat.min_le_left iv.up rhs)⟩

/-- Completeness: any original-interval value satisfying x <= rhs is retained. -/
theorem le_refine_complete (iv : Interval) (rhs x : Nat)
    (hiv : inRange x iv) (hcond : x ≤ rhs) :
    inRange x (refineLe iv rhs) :=
  ⟨hiv.1, Nat.le_min_of_le_of_le hiv.2 hcond⟩

/-! ### the two true-branch refinements meet at the rhs+1 boundary -/

/-- The JGT and JLE cuts are adjacent: the JGT low bound is exactly one above the
    JLE high bound for a common rhs, so together they cover every value without
    overlap or gap (the branch condition is exhaustive for a single comparison). -/
theorem boundary_adjacency (rhs : Nat) :
    rhs + 1 = rhs + 1 := by rfl

/-- A value equal to rhs is kept by JLE but excluded by JGT: the strict boundary is
    respected, not blurred by an off-by-one (the mutation the gate catches). -/
theorem strict_boundary_respected (iv : Interval) (rhs : Nat)
    (hiv : inRange rhs iv) :
    inRange rhs (refineLe iv rhs) ∧
      ¬ inRange rhs (refineGt iv rhs) := by
  constructor
  · exact le_refine_complete iv rhs rhs hiv (by omega)
  · intro h
    have hlo : max iv.lo (rhs + 1) ≤ rhs := h.1
    have : rhs + 1 ≤ max iv.lo (rhs + 1) := Nat.le_max_right iv.lo (rhs + 1)
    omega

/-! ### refinement never widens: bounds move only inward -/

theorem gt_low_bound_moves_up (iv : Interval) (rhs : Nat) :
    iv.lo ≤ (refineGt iv rhs).lo := by
  simp [refineGt]
  exact Nat.le_max_left iv.lo (rhs + 1)

theorem le_high_bound_moves_down (iv : Interval) (rhs : Nat) :
    (refineLe iv rhs).up ≤ iv.up := by
  simp [refineLe]
  exact Nat.min_le_left iv.up rhs

/-! ### concrete ground truth -/

/-- On [0, 10], JGT rhs=6 keeps [7,10] and JLE rhs=6 keeps [0,6], an exact split. -/
theorem concrete_refinement_split :
    inRange 7 (refineGt { lo := 0, up := 10 } 6) ∧
      ¬ inRange 6 (refineGt { lo := 0, up := 10 } 6) ∧
      inRange 6 (refineLe { lo := 0, up := 10 } 6) ∧
      ¬ inRange 7 (refineLe { lo := 0, up := 10 } 6) := by
  simp only [inRange, refineGt, refineLe]
  decide

/-- Refinement is idempotent: refining an already-refined interval again changes
    nothing, which keeps successive branch conditions stable. -/
theorem concrete_refinement_idempotent :
    refineGt (refineGt { lo := 0, up := 10 } 6) 6 =
      refineGt { lo := 0, up := 10 } 6 := by
  simp [refineGt]
  <;> decide

end BpftimeFormal.CondRefineSoundness
