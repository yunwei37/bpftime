/-
  BpftimeFormal.SdivDivisorTrunc - the llvmbpf ALU64 signed-divide divisor
  truncation codegen defect, formalized on the bit-pattern level.

  Source finding: results/llvmbpf-sdiv64-divisor-truncation-finding-20261129.md
  (llvmbpf compiler.cpp SDIV64/SMOD64 CreateTrunc(i32)+CreateSExt(i64) on the
  divisor; 187/170 divergent pairs, 100 divide-by-zero UB each). The outer
  zero guard inspects the ORIGINAL i64 divisor, but the hardware divide then
  receives the truncated value, so a non-zero divisor whose low 32 bits are
  zero passes the guard and reaches sdiv/srem by zero (UB, host #DE trap).

  We model the truncation on unsigned bit patterns (Nat modulo 2^32). The
  signed/unsigned distinction is irrelevant to the defect: every i32 bit
  pattern lives in [0, 2^32), so "in-i32-domain truncation is identity" is
  exactly x % 2^32 = x for x < 2^32, and the guard bypass is the existence of
  a non-zero x with x % 2^32 = 0. The full-width (untruncated) model keeps the
  guard exact. Verbatim IR emission and the 400-pair reference differential
  stay in the executable checker; this module pins the arithmetic contract.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SdivDivisorTrunc

/-! ### truncation as reduction modulo 2^32 -/

/-- The i32 bit-pattern modulus, 2^32. -/
def i32Modulus : Nat := 4294967296

/-- Reducing an i64 bit pattern to its low 32 bits (the codegen truncation). -/
def trunc32 (x : Nat) : Nat := x % i32Modulus

/-- A truncated value always lands in the i32 bit-pattern range. -/
theorem trunc_in_range (x : Nat) : trunc32 x < i32Modulus :=
  Nat.mod_lt x (by decide)

/-- Inside the i32 domain the truncation is identity: the 32-bit ALU path and
    every in-range divisor are immune. -/
theorem trunc_identity_in_domain (x : Nat) (h : x < i32Modulus) :
    trunc32 x = x :=
  Nat.mod_eq_of_lt h

/-- Truncation is idempotent: truncating again changes nothing. -/
theorem trunc_idempotent (x : Nat) :
    trunc32 (trunc32 x) = trunc32 x :=
  trunc_identity_in_domain (trunc32 x) (trunc_in_range x)

/-! ### the guard bypass: a non-zero divisor can truncate to zero -/

/-- The boundary value 2^32 truncates to exactly zero. -/
theorem power_of_two_truncates_to_zero : trunc32 i32Modulus = 0 :=
  Nat.mod_self i32Modulus

/-- The divisor 2^32 is non-zero (passes the original zero guard) yet truncates
    to zero (reaches sdiv/srem by zero). This is the defect witness. -/
theorem nonzero_divisor_truncated_to_zero :
    i32Modulus ≠ 0 ∧ trunc32 i32Modulus = 0 := by
  constructor
  · decide
  · exact power_of_two_truncates_to_zero

/-- There EXISTS a non-zero divisor that the truncating model turns into zero,
    so the original-value zero guard does not protect the hardware divide. -/
theorem guard_bypass_exists :
    ∃ x : Nat, x ≠ 0 ∧ trunc32 x = 0 :=
  ⟨i32Modulus, by decide, power_of_two_truncates_to_zero⟩

/-- A value just above the domain is folded back into a small, different value
    (the non-UB pure-arithmetic wrong-result class). -/
theorem out_of_domain_folds (x : Nat) :
    trunc32 (i32Modulus + x) = trunc32 x := by
  unfold trunc32
  rw [Nat.add_mod]
  simp

/-! ### where the guard stays precise vs where it fails -/

/-- Inside the i32 domain the truncation is identity, so zero is decided
    precisely: the truncated operand is zero exactly when the original is.
    This is why the 32-bit ALU path and in-range divisors are immune. -/
theorem in_domain_guard_precise (x : Nat) (h : x < i32Modulus) :
    trunc32 x = 0 ↔ x = 0 := by
  rw [trunc_identity_in_domain x h]

/-- Out of domain the equivalence breaks: guard_bypass_exists gives a non-zero
    x with trunc32 x = 0, so the precise zero test cannot hold once the domain
    hypothesis is dropped. The full-width repair removes the truncation,
    making the operand identical to x and restoring the exact zero test for
    every divisor, not just the in-domain ones. -/
theorem defect_is_strictly_out_of_domain :
    (∃ x : Nat, x ≠ 0 ∧ trunc32 x = 0) ∧
    (∀ x : Nat, x < i32Modulus → (trunc32 x = 0 ↔ x = 0)) := by
  constructor
  · exact guard_bypass_exists
  · intro x hx
    exact in_domain_guard_precise x hx

/-! ### concrete locks (boundary bit patterns) -/

/-- 2^32 -> 0 and 2^33 -> 0: both non-zero divisors truncate to zero. -/
theorem concrete_high_divisors_to_zero :
    trunc32 4294967296 = 0 ∧ trunc32 8589934592 = 0 := by decide

/-- 2^32 + 1 folds to 1, a changed but non-zero divisor. -/
theorem concrete_fold_to_one : trunc32 4294967297 = 1 := by decide

/-- The largest i32 bit pattern is in-domain and is left untouched. -/
theorem concrete_in_domain_untouched :
    trunc32 4294967295 = 4294967295 := by
  exact trunc_identity_in_domain 4294967295 (by decide)

end BpftimeFormal.SdivDivisorTrunc
