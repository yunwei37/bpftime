/-
  BpftimeFormal.ModularCongruence - congruence preservation under addition and
  multiplication, the relation-level counterpart to ModularArithmetic.

  ModularArithmetic proves how a single value reduces modulo n (domain, fixed
  point, idempotence, add/mul distribution). This module proves the two-value
  congruence relation the width-wrapping ALU and address computations rely on:
  when two numbers share the same residue mod n, adding the same offset or
  multiplying by the same factor keeps them congruent, and any explicit multiple
  of n reduces to zero. These are the unbounded laws behind the cross-width
  branch-target argument (BranchTargetWidthEquiv), the modular ALU operations
  (BasicAluCodegen, AluShiftCodegen) and linear-probe addressing
  (BpfIndexOpenAddr), where equality of wrapped ids must follow from equality of
  the underlying residues. Fully unbounded Nat proofs via add_mod/mul_mod and
  mod_self, with representative decide locks; no bitwise distribution lemmas are
  needed so the core Lean limitation on bit-and/or algebra does not apply. No
  Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ModularCongruence

/-! ### congruence is preserved by the ring operations -/

/-- Equal residues stay equal after adding the same offset. -/
theorem congruence_preserved_under_addition (a b c n : Nat)
    (h : a % n = b % n) :
    (a + c) % n = (b + c) % n := by
  have ha : (a + c) % n = ((a % n) + (c % n)) % n := by
    simp [Nat.add_mod]
  have hb : (b + c) % n = ((b % n) + (c % n)) % n := by
    simp [Nat.add_mod]
  rw [ha, hb, h]

/-- Equal residues stay equal after multiplying by the same factor. -/
theorem congruence_preserved_under_multiplication (a b c n : Nat)
    (h : a % n = b % n) :
    (a * c) % n = (b * c) % n := by
  have ha : (a * c) % n = ((a % n) * (c % n)) % n := by
    simp [Nat.mul_mod]
  have hb : (b * c) % n = ((b % n) * (c % n)) % n := by
    simp [Nat.mul_mod]
  rw [ha, hb, h]

/-! ### explicit multiples reduce to zero -/

theorem multiple_of_modulus_reduces_to_zero (k n : Nat) :
    (k * n) % n = 0 := by
  rw [Nat.mul_mod, Nat.mod_self] <;> simp

theorem zero_is_congruent_only_to_a_multiple (a n : Nat) :
    a % n = 0 ↔ ∃ k : Nat, a = k * n ∨ a = 0 := by
  constructor
  · intro h
    refine ⟨a / n, ?_⟩
    have : a = (a / n) * n + (a % n) := Nat.div_add_mod a n
    rw [h] at this
    omega
  · rintro ⟨k, rfl | rfl⟩
    · exact multiple_of_modulus_reduces_to_zero k n
    · simp

/-! ### concrete decide locks -/

theorem concrete_addition_congruence_lock :
    (17 + 3) % 16 = (1 + 3) % 16 := by decide

theorem concrete_multiplication_congruence_lock :
    (17 * 2) % 16 = (1 * 2) % 16 := by decide

theorem concrete_multiple_zero_lock :
    (4 * 16) % 16 = 0 ∧ (0 * 16) % 16 = 0 := by decide

end BpftimeFormal.ModularCongruence
