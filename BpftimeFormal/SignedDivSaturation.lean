/-
  BpftimeFormal.SignedDivSaturation - the kernel signed-division total-function
  contracts for BPF_SDIV / BPF_SMOD (RFC 9669 / kernel core.c).

  AluUniv covers unsigned/universal zero-division and SdivDivisorTrunc models
  the llvmbpf i32 truncation codegen defect, but neither states the kernel's
  signed arithmetic special cases. C/eBPF signed division truncates toward zero
  (unlike Lean's floor Int.ediv for negative quotients), so this module builds
  on the core Int.tdiv/Int.tmod truncated operators and adds the two guards
  that make the kernel operation total:

    * a zero divisor yields 0 with no trap, for both sdiv and smod;
    * INT_MIN / -1 saturates back to INT_MIN (the true negation overflows), and
      INT_MIN % -1 is 0;
    * otherwise the result is exactly the truncating Int.tdiv/Int.tmod, with a
      division identity in the non-negative quadrant (via Nat.div_add_mod).

  The truncation convention is pinned by decide locks over all four sign
  quadrants so it cannot silently diverge from C semantics. No mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SignedDivSaturation

/-- The 64-bit signed minimum. -/
def intMin64 : Int := -9223372036854775808

/-- eBPF signed division: zero divisor -> 0, INT_MIN/-1 saturates, otherwise the
    truncation-toward-zero integer quotient. -/
def sdiv64 (x y : Int) : Int :=
  if y = 0 then 0
  else if x = intMin64 ∧ y = -1 then intMin64
  else Int.tdiv x y

/-- eBPF signed remainder with the same two guards; the remainder carries the
    sign of the dividend under truncation. -/
def smod64 (x y : Int) : Int :=
  if y = 0 then 0
  else if x = intMin64 ∧ y = -1 then 0
  else Int.tmod x y

/-! ### the two total-function guards (unbounded over every dividend) -/

theorem sdiv_zero_divisor_is_zero (x : Int) : sdiv64 x 0 = 0 := by
  simp [sdiv64]

theorem smod_zero_divisor_is_zero (x : Int) : smod64 x 0 = 0 := by
  simp [smod64]

theorem sdiv_int_min_neg1_saturates : sdiv64 intMin64 (-1) = intMin64 := by
  simp [sdiv64]

theorem smod_int_min_neg1_is_zero : smod64 intMin64 (-1) = 0 := by
  simp [smod64]

/-! ### away from the guards, results are the truncated operators -/

theorem sdiv_normal_is_tdiv (x y : Int)
    (hy : y ≠ 0) (h : ¬ (x = intMin64 ∧ y = -1)) :
    sdiv64 x y = Int.tdiv x y := by
  simp [sdiv64, hy, h]

theorem smod_normal_is_tmod (x y : Int)
    (hy : y ≠ 0) (h : ¬ (x = intMin64 ∧ y = -1)) :
    smod64 x y = Int.tmod x y := by
  simp [smod64, hy, h]

/-- Non-negative division identity: quotient * divisor + remainder = dividend,
    reducing to the natural-number div_add_mod in the ofNat quadrant. -/
theorem nat_quadrant_div_mod_identity (a b : Nat) (hb : 0 < b) :
    Int.tdiv (Int.ofNat a) (Int.ofNat b) * Int.ofNat b +
    Int.tmod (Int.ofNat a) (Int.ofNat b) = Int.ofNat a := by
  have hdm : (a / b) * b + (a % b) = a := Nat.div_add_mod a b
  simp [Int.tdiv, Int.tmod, hdm, Nat.mul_comm]
  <;> rfl

/-! ### representative decide locks: truncation across all sign quadrants -/

theorem truncation_quadrant_locks :
    Int.tdiv (10 : Int) 3 = 3 ∧ Int.tmod (10 : Int) 3 = 1 ∧
    Int.tdiv (-10) 3 = -3 ∧ Int.tmod (-10) 3 = -1 ∧
    Int.tdiv (10 : Int) (-3) = -3 ∧ Int.tmod (10 : Int) (-3) = 1 ∧
    Int.tdiv (-10) (-3) = 3 ∧ Int.tmod (-10) (-3) = -1 := by decide

theorem ebpf_signed_division_locks :
    sdiv64 (10 : Int) 0 = 0 ∧
    smod64 (10 : Int) 0 = 0 ∧
    sdiv64 (-10) 3 = -3 ∧
    smod64 (-10) 3 = -1 ∧
    sdiv64 intMin64 (-1) = intMin64 ∧
    smod64 intMin64 (-1) = 0 := by decide

end BpftimeFormal.SignedDivSaturation
