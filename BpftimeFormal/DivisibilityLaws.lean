/-
  BpftimeFormal.DivisibilityLaws - the shared divisibility relation behind the
  power-of-two width and pool-capacity arithmetic.

  ModularArithmetic and ModularCongruence reason about residues (the x % n view);
  many width and capacity arguments instead use the divisibility view (a ∣ b):
  byte widths divide word widths, a pool sized 2*max_entries relates to the
  2L-1 tree-node peak, and mask boundaries are powers of two. This module
  collects the unbounded Nat divisibility laws those arguments implicitly rely
  on, using the standard library lemmas directly: reflexivity, transitivity
  (dvd_trans), one divides everything, every positive number divides zero, and
  divisibility is preserved under addition of two multiples. Concrete decide
  locks pin representative divides/not-divides cases. It is the divisibility
  counterpart to the residue modules rather than a duplicate, and stays fully
  unbounded with no bitwise-distribution lemmas, so the core Lean limitation does
  not apply. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DivisibilityLaws

/-! ### the divisibility preorder -/

theorem divisibility_is_reflexive (a : Nat) : a ∣ a :=
  Nat.dvd_refl a

theorem divisibility_is_transitive (a b c : Nat)
    (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c :=
  Nat.dvd_trans hab hbc

/-! ### the boundary elements 1 and 0 -/

theorem one_divides_every_natural (a : Nat) : 1 ∣ a := by simp

theorem every_natural_divides_zero (a : Nat) : a ∣ 0 :=
  Nat.dvd_zero a

/-! ### closure under addition of multiples -/

theorem common_divisor_divides_a_sum (a b c : Nat)
    (hab : a ∣ b) (hac : a ∣ c) : a ∣ (b + c) :=
  Nat.dvd_add hab hac

theorem common_divisor_divides_a_difference (a b c : Nat)
    (hab : a ∣ b) (hac : a ∣ c) (h : c ≤ b) : a ∣ (b - c) :=
  Nat.dvd_sub hab hac

/-! ### concrete decide locks -/

theorem concrete_divides_locks :
    (4 ∣ 16) = true ∧
    (2 ∣ 0) = true ∧
    (1 ∣ 7) = true := by decide

theorem concrete_non_dividing_lock :
    (3 ∣ 16) = false := by decide

theorem concrete_transitive_chain_lock :
    (2 ∣ 8) = true ∧ (8 ∣ 16) = true ∧ (2 ∣ 16) = true := by decide

end BpftimeFormal.DivisibilityLaws
