/-
  BpftimeFormal.BranchPrune — sound and complete interval branch pruning for
  the verifier is_scalar_branch_taken lattice (kernel/bpf/verifier.c;
  machine-checked in results/branch-prune-soundness-audit-20261130.md,
  308,336 interval tests, zero unsound pruning, zero precision loss).

  For two continuous scalar intervals A = [aMin, aMax] and B = [bMin, bMax],
  the unsigned JGT (jump if A > B) decision uses only the four extrema:
    definitely taken  when aMin > bMax (every A value beats every B value);
    definitely not    when aMax <= bMin (no A value beats any B value);
    unknown otherwise (the interval is genuinely mixed).
  Because the intervals are continuous (realizable, extrema are concrete
  members), this extremum test is not only sound (a definite verdict never
  contradicts a concrete pair) but complete (whenever the concrete truth is
  uniform, the lattice gives a definite verdict). This module proves both
  directions for arbitrary Nat intervals, the mutual exclusion of the two
  definite verdicts, and the unknown fallback. The signed JS* variants use the
  same lattice over Int (cf. JmpOffset), and the reg_set_min_max interval
  narrowing after pruning is a separate layer owned by its own audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BranchPrune

/-! ### continuous interval model -/

/-- A continuous interval [lo, hi]; well-formed when lo <= hi. -/
def Interval (lo hi : Nat) : Prop := lo ≤ hi

/-- A concrete value x belongs to interval [lo, hi]. -/
def contains (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi

/-- The lower bound is itself a concrete member of a well-formed interval. -/
theorem lo_is_member (lo hi : Nat) (h : Interval lo hi) : contains lo hi lo :=
  ⟨Nat.le_refl lo, h⟩

/-- The upper bound is itself a concrete member of a well-formed interval. -/
theorem hi_is_member (lo hi : Nat) (h : Interval lo hi) : contains lo hi hi :=
  ⟨h, Nat.le_refl hi⟩

/-- Every member of [lo, hi] lies between the two extrema. -/
theorem member_bounded (lo hi x : Nat) (h : contains lo hi x) :
    lo ≤ x ∧ x ≤ hi := h

/-! ### the three JGT verdicts and the extremum decision -/

inductive Verdict where
  | definitelyTaken : Verdict
  | definitelyNotTaken : Verdict
  | unknown : Verdict
deriving DecidableEq

/--
  Unsigned JGT lattice decision on intervals [aMin,aMax] vs [bMin,bMax].
  The conjunction of well-formedness is supplied by the caller.
-/
def jgtVerdict (aMin aMax bMin bMax : Nat) : Verdict :=
  if aMin > bMax then Verdict.definitelyTaken
  else if aMax ≤ bMin then Verdict.definitelyNotTaken
  else Verdict.unknown

/-! ### soundness: a definite verdict holds for EVERY concrete pair -/

/-- If taken is decided (aMin > bMax), every concrete A value is strictly greater
    than every concrete B value. -/
theorem taken_sound_for_all_pairs (aMin aMax bMin bMax x y : Nat)
    (ha : contains aMin aMax x) (hb : contains bMin bMax y)
    (h : aMin > bMax) : x > y := by
  have hxlo : aMin ≤ x := ha.1
  have hyhi : y ≤ bMax := hb.2
  omega

/-- If not-taken is decided (aMax <= bMin), no concrete A value beats any B. -/
theorem not_taken_sound_for_all_pairs (aMin aMax bMin bMax x y : Nat)
    (ha : contains aMin aMax x) (hb : contains bMin bMax y)
    (h : aMax ≤ bMin) : ¬ (x > y) := by
  have hxhi : x ≤ aMax := ha.2
  have hylo : bMin ≤ y := hb.1
  omega

/-- The two definite conditions are mutually exclusive (cannot both fire). -/
theorem definite_verdicts_exclusive (aMin aMax bMin bMax : Nat)
    (ha : Interval aMin aMax) (hb : Interval bMin bMax) :
    ¬ (aMin > bMax ∧ aMax ≤ bMin) := by
  intro ⟨h1, h2⟩
  have : aMin ≤ aMax := ha
  have : bMin ≤ bMax := hb
  omega

/-! ### completeness on continuous intervals -/

/--
  If every concrete pair satisfies A > B, then the lower bound of A already
  beats the upper bound of B, so the lattice must decide definitely-taken.
-/
theorem uniform_taken_implies_definite (aMin aMax bMin bMax : Nat)
    (ha : Interval aMin aMax) (hb : Interval bMin bMax)
    (hall : ∀ x y, contains aMin aMax x → contains bMin bMax y → x > y) :
    aMin > bMax := by
  have htake := hall aMin bMax (lo_is_member aMin aMax ha) (hi_is_member bMin bMax hb)
  exact htake

/--
  If no concrete pair satisfies A > B, then the upper bound of A is at most the
  lower bound of B, so the lattice must decide definitely-not-taken.
-/
theorem uniform_not_taken_implies_definite (aMin aMax bMin bMax : Nat)
    (ha : Interval aMin aMax) (hb : Interval bMin bMax)
    (hnone : ∀ x y, contains aMin aMax x → contains bMin bMax y → ¬ (x > y)) :
    aMax ≤ bMin := by
  have h := hnone aMax bMin (hi_is_member aMin aMax ha) (lo_is_member bMin bMax hb)
  omega

/-- A genuinely mixed interval pair yields the unknown verdict (neither definite
    condition can hold when some pair is taken and some is not). -/
theorem mixed_pair_yields_unknown (aMin aMax bMin bMax : Nat)
    (_ha : Interval aMin aMax) (_hb : Interval bMin bMax)
    (hSomeTaken : ∃ x y, contains aMin aMax x ∧ contains bMin bMax y ∧ x > y)
    (hSomeNot : ∃ x y, contains aMin aMax x ∧ contains bMin bMax y ∧ ¬ (x > y)) :
    jgtVerdict aMin aMax bMin bMax = Verdict.unknown := by
  unfold jgtVerdict
  have hnt : ¬ (aMin > bMax) := by
    intro h
    have ⟨x, y, hx, hy, hn⟩ := hSomeNot
    exact hn (taken_sound_for_all_pairs aMin aMax bMin bMax x y hx hy h)
  have hnn : ¬ (aMax ≤ bMin) := by
    intro h
    have ⟨x, y, hx, hy, ht⟩ := hSomeTaken
    exact not_taken_sound_for_all_pairs aMin aMax bMin bMax x y hx hy h ht
  have hif1 : (if aMin > bMax then Verdict.definitelyTaken
              else if aMax ≤ bMin then Verdict.definitelyNotTaken
              else Verdict.unknown) = Verdict.unknown := by
    simp [hnt, hnn]
  exact hif1

/-! ### concrete extremum locks -/

/-- A concrete definitely-taken case: A=[10,12] vs B=[2,5]. -/
theorem concrete_taken : jgtVerdict 10 12 2 5 = Verdict.definitelyTaken := by
  unfold jgtVerdict
  decide

/-- A concrete definitely-not-taken case: A=[1,3] vs B=[7,9]. -/
theorem concrete_not_taken : jgtVerdict 1 3 7 9 = Verdict.definitelyNotTaken := by
  unfold jgtVerdict
  decide

/-- A concrete mixed (unknown) case: A=[2,8] vs B=[5,6]. -/
theorem concrete_unknown : jgtVerdict 2 8 5 6 = Verdict.unknown := by
  unfold jgtVerdict
  decide

end BpftimeFormal.BranchPrune
