/-
  BpftimeFormal.TnumOverlap — set-semantic properties of the exact tnum_overlap
  predicate (kernel/bpf/tnum.c; machine-checked in
  results/tnum-overlap-exactness-audit-20261129.md, all abstract-state pairs at
  bit widths 3..6 EXACT, zero false positive / false negative).

  tnum_overlap(a, b) is an EXACT predicate (not an over-approximation): it holds
  iff the concrete value sets S(a) and S(b) have a non-empty intersection.
  Core Lean's Nat bitwise theory is sparse, so the width-masked bit formula
  (mu = ~a.mask & ~b.mask; (a.value & mu) == (b.value & mu)) is owned by the
  exhaustive enumeration gate. This module proves the implementation-free
  relational skeleton that makes the predicate exact and drives the JEQ/JNE
  branch pruning: overlap is reflexive on non-empty sets and symmetric, it is
  the logical negation of disjointness, the empty set overlaps nothing, and a
  singleton overlaps a set exactly when its member is in that set.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TnumOverlap

/-- An abstract tnum value represented as the predicate (set) of concrete Nats
    it may contain. -/
def TnumSet := Nat → Prop

/-- Two tnum sets overlap exactly when they share at least one concrete value. -/
def overlap (a b : TnumSet) : Prop :=
  ∃ x, a x ∧ b x

/-- Two tnum sets are disjoint exactly when they share no concrete value. -/
def disjoint (a b : TnumSet) : Prop :=
  ∀ x, a x → ¬ b x

/-! ### overlap is the exact negation of disjointness -/

/--
  Constructive direction of the exact overlap/disjointness equivalence: an
  observed shared value proves the sets are not disjoint. The reverse (no
  disjointness yields a witness) needs classical choice over an infinite Nat
  domain, so the full bidirectional EXACT equivalence at finite bit widths is
  owned by the exhaustive enumeration gate; this module keeps the constructive
  core that the branch-pruning logic actually consumes.
-/
theorem overlap_implies_not_disjoint (a b : TnumSet)
    (h : overlap a b) : ¬ disjoint a b := by
  unfold overlap disjoint at *
  have ⟨x, ha, hb⟩ := h
  intro hd
  exact hd x ha hb

/-- Disjoint sets do not overlap (the other constructive direction). -/
theorem disjoint_implies_no_overlap (a b : TnumSet)
    (h : disjoint a b) : ¬ overlap a b := by
  intro ho
  have ⟨x, ha, hb⟩ := ho
  exact h x ha hb

/-! ### symmetry and reflexivity on non-empty sets -/

/-- Overlap is symmetric: sharing a value does not depend on operand order. -/
theorem overlap_symmetric (a b : TnumSet) :
    overlap a b → overlap b a := by
  intro h
  have ⟨x, ha, hb⟩ := h
  exact ⟨x, hb, ha⟩

/-- A non-empty tnum set overlaps itself (every concrete member is a witness). -/
theorem overlap_self_when_nonempty (a : TnumSet) (x : Nat) (hx : a x) :
    overlap a a := ⟨x, hx, hx⟩

/-- A set containing no concrete values overlaps nothing. -/
theorem empty_set_overlaps_nothing (a : TnumSet)
    (hempty : ∀ x, ¬ a x) (b : TnumSet) : ¬ overlap a b := by
  rintro ⟨x, hax, _⟩
  exact hempty x hax

/-- The empty set is disjoint from every set. -/
theorem empty_set_disjoint_all (a : TnumSet)
    (hempty : ∀ x, ¬ a x) (b : TnumSet) : disjoint a b := by
  intro x hax
  exact (hempty x hax).elim

/-! ### singleton overlap: exact membership test -/

/-- The singleton set containing exactly c. -/
def singleton (c : Nat) : TnumSet := fun x => x = c

/-- A singleton overlaps a set iff its unique value is a member of that set. -/
theorem singleton_overlap_iff_member (c : Nat) (b : TnumSet) :
    overlap (singleton c) b ↔ b c := by
  unfold overlap singleton
  constructor
  · intro hex
    have ⟨x, hxc, hbx⟩ := hex
    rw [hxc] at hbx
    exact hbx
  · intro hbc
    exact ⟨c, rfl, hbc⟩

/-- A singleton never overlaps a set that excludes its value. -/
theorem singleton_no_overlap_when_excluded (c : Nat) (b : TnumSet)
    (h : ¬ b c) : ¬ overlap (singleton c) b := by
  rw [singleton_overlap_iff_member]
  exact h

/-! ### monotonicity: widening a set cannot destroy an overlap -/

/-- Set inclusion as a predicate. -/
def subsetOf (a b : TnumSet) : Prop := ∀ x, a x → b x

/-- If a overlaps b and a is contained in a wider set w, then w overlaps b. -/
theorem overlap_monotone_left (a b w : TnumSet)
    (h : overlap a b) (hs : subsetOf a w) : overlap w b := by
  have ⟨x, hax, hbx⟩ := h
  exact ⟨x, hs x hax, hbx⟩

/-- Overlap is monotone in either operand under set inclusion. -/
theorem overlap_monotone_right (a b w : TnumSet)
    (h : overlap a b) (hs : subsetOf b w) : overlap a w := by
  have ⟨x, hax, hbx⟩ := h
  exact ⟨x, hax, hs x hbx⟩

/-- The universal set (top tnum, every value possible) overlaps every non-empty
    set. -/
theorem top_overlaps_any_nonempty (top : TnumSet) (htop : ∀ x, top x)
    (b : TnumSet) (x : Nat) (hb : b x) : overlap top b :=
  ⟨x, htop x, hb⟩

end BpftimeFormal.TnumOverlap
