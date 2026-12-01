/-
  BpftimeFormal.MovNegSemantics - register-level MOV and NEG instruction
  semantics for BPF_ALU64/ALU, the width-parametric two's-complement layer that
  complements the abstract tnum domain in TnumNegSemantics.

  The mov-neg coverage audit produced MovNeg.lean in a parallel local checkout
  (local/bpftime-formal) that was never merged into this branch. TnumNegSemantics
  negates only small abstract representatives (modulus 16); the actual NEG
  instruction works over a full register word, and MOV32 must zero-extend while
  NEG32 rewrites only the low word. This module lands those register-level laws
  using pure Nat modular arithmetic (no BitVec dependency), parametric in the
  width w:

    * negW w x = (2^w - x) mod 2^w is the two's-complement negation, with the
      result always in domain, neg(0)=0, neg(1)=all-ones, double negation
      restoring every in-domain value (involution), and the width's INT_MIN
      being a fixed point (the classic signed overflow wrap);
    * MOV32 zero-extends the source into the low 32 bits (modular reduction),
      matching the low-half machinery in LddwImmReconstruction;
    * NEG32 is the width-32 negation whose result stays inside the low word.

  All structural laws are unbounded Nat proofs over an arbitrary width; only
  representative register values use decide locks. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MovNegSemantics

/-- Two's-complement negation at width w (modulus 2^w), as pure Nat arithmetic.
    This is the register-level BPF NEG: dst = 0 - dst modulo the word width. -/
def negW (w x : Nat) : Nat := (2^w - x) % (2^w)

/-- 2^w is a positive modulus for every width. -/
theorem pow2_pos (w : Nat) : 0 < 2^w := @Nat.pow_pos 2 w (by decide)

/-- A negated value always stays inside the representable word. -/
theorem neg_in_domain (w x : Nat) : negW w x < 2^w :=
  Nat.mod_lt _ (pow2_pos w)

/-- Negating zero yields zero (the unique fixed point at the low end). -/
theorem neg_zero_is_zero (w : Nat) : negW w 0 = 0 := by
  simp [negW, Nat.mod_self]

/-- Negating one yields the all-ones word 2^w - 1. -/
theorem neg_one_is_all_ones (w : Nat) : negW w 1 = 2^w - 1 := by
  have h : 2^w - 1 < 2^w := Nat.sub_lt (pow2_pos w) (by decide)
  simp [negW, Nat.mod_eq_of_lt h]

/-- Double negation restores every in-domain value: negW is an involution on
    the word, the register-level counterpart of the tnum representative law. -/
theorem double_neg_restores (w x : Nat) (hx : x < 2^w) :
    negW w (negW w x) = x := by
  by_cases h0 : x = 0
  · rw [h0, neg_zero_is_zero w, neg_zero_is_zero w]
  · have hpos : 0 < x := Nat.pos_of_ne_zero h0
    have hle : x ≤ 2^w := Nat.le_of_lt hx
    have hsub : 2^w - x < 2^w := Nat.sub_lt (pow2_pos w) hpos
    have h1 : negW w x = 2^w - x := by
      simp [negW, Nat.mod_eq_of_lt hsub]
    rw [h1]
    have h2 : negW w (2^w - x) = (2^w - (2^w - x)) % (2^w) := by rfl
    rw [h2, Nat.sub_sub_self hle, Nat.mod_eq_of_lt hx]

/-- The width's signed minimum 2^(w-1) negates to itself (signed overflow wrap:
    -INT_MIN = INT_MIN in two's complement). -/
theorem int_min_at_succ (k : Nat) : negW (k+1) (2^k) = 2^k := by
  have hlt : 2^k < 2^(k+1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_add_of_pos_right (pow2_pos k)
  have hdiff : 2^(k+1) - 2^k = 2^k := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  rw [negW, hdiff, Nat.mod_eq_of_lt hlt]

theorem int_min_self_negating (w : Nat) (hw : 0 < w) :
    negW w (2^(w-1)) = 2^(w-1) := by
  cases w with
  | zero => contradiction
  | succ k =>
      have he : (k+1)-1 = k := by omega
      simp only [he]
      exact int_min_at_succ k

/-! ### MOV32 zero-extension (the same modular reduction as the low half) -/

/-- A 32-bit MOV keeps only the low 32 bits, clearing the high 32 bits. -/
def mov32 (src : Nat) : Nat := src % (2^32)

theorem mov32_stays_in_low_word (src : Nat) : mov32 src < 2^32 :=
  Nat.mod_lt src (pow2_pos 32)

/-- MOV32 is idempotent: a second 32-bit move changes nothing. -/
theorem mov32_idempotent (src : Nat) : mov32 (mov32 src) = mov32 src := by
  simp [mov32, Nat.mod_mod]

/-- NEG32 is the width-32 negation, whose result stays inside the low word and
    therefore leaves the high 32 bits clear. -/
theorem neg32_low_word_in_domain (x : Nat) : negW 32 x < 2^32 :=
  neg_in_domain 32 x

/-! ### representative register decide locks (64-bit and 32-bit) -/

theorem concrete_neg64_locks :
    negW 64 0 = 0 ∧
    negW 64 1 = 2^64 - 1 ∧
    negW 64 (2^63) = 2^63 := by decide

theorem concrete_neg32_locks :
    negW 32 1 = 2^32 - 1 ∧
    negW 32 (2^31) = 2^31 ∧
    mov32 (2^32 + 7) = 7 := by decide

end BpftimeFormal.MovNegSemantics
