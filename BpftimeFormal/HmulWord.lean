/-
  BpftimeFormal.HmulWord - the BPF v4 high-word multiply family
  (BPF_UHMUL / BPF_SHMUL), the companion to the ordinary low-word BPF_MUL.

  The hmul coverage audit documented Hmul.lean but that file was never landed
  on this branch (confirmed absent from git). Ordinary BPF_MUL keeps the low
  64 bits of a 128-bit product; the high-word family returns the top 64 bits
  and exists only for BPF_ALU64. Modelling the operands as natural numbers
  turns the "high/low word of the product" into exact division/modulo by 2^64,
  which gives STRUCTURAL unbounded proofs (stronger than a finite BitVec SAT
  run) for the whole unsigned family:

    * uhmul a b = (a*b) / 2^64, lowmul a b = (a*b) % 2^64;
    * reconstruction: uhmul*2^64 + lowmul = a*b (Nat.div_add_mod), binding the
      new high-word instruction to ordinary BPF_MUL by one global identity;
    * low word stays below 2^64, small products have a zero high word, bounded
      operands keep the high word inside one word, and high-word extraction is
      monotone in each operand.

  Signed SHMUL applies a bias correction on top of the unsigned high word
  (signed_hi = unsigned_hi - sa*ub - sb*ua mod 2^64). As the audit notes, an
  unbounded proof of the nested sign-extension SAT-explodes, so the signed
  equivalence is pinned honestly by four sign-quadrant representative decide
  locks rather than claimed as a global proof. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HmulWord

/-- One 64-bit word as a modulus; products below it keep a zero high word. -/
def w64 : Nat := 2^64

/-- Unsigned high word of the 128-bit product (bpf_uhmul64). -/
def uhmul (a b : Nat) : Nat := (a * b) / w64

/-- Low word of the product, i.e. ordinary BPF_MUL semantics. -/
def lowmul (a b : Nat) : Nat := (a * b) % w64

/-- w64 is a positive modulus, needed for the modulo bound and division. -/
theorem w64_positive : 0 < w64 := by decide

/-! ### unsigned high/low-word family: fully unbounded Nat proofs -/

/-- The high and low words recombine into the exact 128-bit product. -/
theorem product_reconstructs (a b : Nat) :
    uhmul a b * w64 + lowmul a b = a * b := by
  have h := Nat.div_add_mod (a * b) w64
  simp [uhmul, lowmul, Nat.mul_comm w64] at * <;> exact h

/-- The low word is exactly the product modulo 2^64. -/
theorem low_word_is_mod (a b : Nat) : lowmul a b = (a * b) % w64 := rfl

/-- The low word always fits inside one word. -/
theorem low_word_below_w64 (a b : Nat) : lowmul a b < w64 :=
  Nat.mod_lt (a * b) w64_positive

/-- A product that fits in one word has a zero high word. -/
theorem small_product_high_word_zero (a b : Nat) (h : a * b < w64) :
    uhmul a b = 0 := by
  rw [uhmul, Nat.div_eq_of_lt h]

/-- For word-bounded operands the high word itself stays inside one word. -/
theorem bounded_operands_high_word_fits (a b : Nat)
    (ha : a < w64) (hb : b < w64) : uhmul a b < w64 := by
  have hp : a * b < w64 * w64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact (Nat.div_lt_iff_lt_mul w64_positive).mpr hp

/-- High-word extraction is monotone in the left operand. -/
theorem uhmul_mono_left (a1 a2 b : Nat) (h : a1 ≤ a2) :
    uhmul a1 b ≤ uhmul a2 b := by
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right b h

/-- High-word extraction is monotone in the right operand. -/
theorem uhmul_mono_right (a b1 b2 : Nat) (h : b1 ≤ b2) :
    uhmul a b1 ≤ uhmul a b2 := by
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left a h

/-! ### signed SHMUL bias correction (quadrant decide locks, honest scope) -/

/-- A 64-bit value is negative when its sign bit (bit 63) is set. -/
def isNeg64 (x : Nat) : Bool := x ≥ 2^63

/-- Modular subtraction used for the signed high-word bias correction. -/
def modSub (hi x : Nat) : Nat := (hi + w64 - x) % w64

/-- Signed high word: unsigned high word corrected by one modular subtraction
    per negative operand (signed_hi = uhmul - sa*ub - sb*ua mod 2^64). -/
def shmul64 (a b : Nat) : Nat :=
  let hi := uhmul a b
  let hi1 := if isNeg64 a then modSub hi b else hi
  let hi2 := if isNeg64 b then modSub hi1 a else hi1
  hi2

/-- The four sign quadrants agree with the biased signed reference. The nested
    sign-extension SAT-explodes, so this is an honest representative lock, not
    a global proof; the bias arithmetic itself is plain modular subtraction
    and the unsigned half is globally justified above. -/
theorem signed_quadrant_locks :
    shmul64 3 5 = 0 ∧                                  -- double positive
    shmul64 (w64 - 1) (w64 - 1) = 0 ∧                  -- (-1)*(-1) = +1
    shmul64 (2^63) 2 = w64 - 1 ∧                       -- (-2^63)*2 = -2^64
    shmul64 2 (2^63) = w64 - 1 := by decide            -- mixed, reversed

/-! ### concrete boundary decide locks -/

theorem concrete_hmul_locks :
    uhmul (2^63) 2 = 1 ∧
    lowmul (2^63) 2 = 0 ∧
    uhmul (2^32) (2^32) = 1 ∧
    uhmul (w64 - 1) (w64 - 1) = w64 - 2 := by decide

end BpftimeFormal.HmulWord
