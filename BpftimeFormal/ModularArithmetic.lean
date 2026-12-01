/-
  BpftimeFormal.ModularArithmetic - the shared unbounded modular-arithmetic
  foundation behind the width-masking gates across the codebase.

  More than a dozen modules reduce a value modulo a fixed power-of-two width to
  model a width truncation or wrap: CpuMaskValidGate (mod 2^64), StxStoreTruncation
  and AluShiftCodegen (mod 2^32/2^64), TnumNegSemantics (two's-complement mod),
  BpfIndexOpenAddr (mod 2^32 linear probe), LddwImmReconstruction (lo/hi mod),
  AluEndianBswap and BasicAluCodegen (ALU32 store mask). Each re-proves the same
  handful of facts. This module factors them into one place with fully unbounded
  theorems: the residue always stays below a positive modulus, an in-domain value
  is a fixed point, reduction is idempotent, zero is preserved, and reduction
  distributes over addition and multiplication (Nat.add_mod / Nat.mul_mod), so a
  computation can be reduced at each step without changing the final residue.
  Concrete decide locks pin representative mod-16 cases. It is a shared
  arithmetic foundation rather than a duplicate of any width-specific module;
  those keep their domain constants while this owns the generic mod laws. No
  Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ModularArithmetic

/-- Reduction modulo n. -/
def modN (x n : Nat) : Nat := x % n

/-! ### domain, fixed point and idempotence -/

theorem residue_is_below_positive_modulus (x n : Nat) (h : 0 < n) :
    modN x n < n :=
  Nat.mod_lt x h

theorem in_domain_value_is_a_fixed_point (x n : Nat) (h : x < n) :
    modN x n = x :=
  Nat.mod_eq_of_lt h

theorem reduction_is_idempotent (x n : Nat) (h : 0 < n) :
    modN (modN x n) n = modN x n :=
  Nat.mod_mod x n

theorem zero_reduces_to_zero (n : Nat) :
    modN 0 n = 0 := by
  simp [modN]

/-! ### reduction distributes over the ring operations -/

theorem reduction_distributes_over_addition (a b n : Nat) :
    modN (a + b) n = modN (modN a n + modN b n) n := by
  simp [modN, Nat.add_mod]

theorem reduction_distributes_over_multiplication (a b n : Nat) :
    modN (a * b) n = modN (modN a n * modN b n) n := by
  simp [modN, Nat.mul_mod]

/-- Reducing an operand before an addition does not change the reduced result,
    which is why a width-truncated input is safe in a modular ALU. -/
theorem pre_reduced_addition_matches (a b n : Nat) :
    modN (modN a n + b) n = modN (a + b) n := by
  simp [modN, Nat.add_mod, Nat.mod_mod]

/-! ### concrete decide locks -/

theorem concrete_mod16_locks :
    modN 17 16 = 1 ∧
    modN 16 16 = 0 ∧
    modN 5 16 = 5 ∧
    modN 0 16 = 0 := by decide

theorem concrete_distribution_locks :
    modN (17 + 20) 16 = modN (modN 17 16 + modN 20 16) 16 ∧
    modN (6 * 7) 8 = modN (modN 6 8 * modN 7 8) 8 := by decide

end BpftimeFormal.ModularArithmetic
