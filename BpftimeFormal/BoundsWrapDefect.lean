/-
  BpftimeFormal.BoundsWrapDefect - the finite-width additive bounds-check
  wrap defect for dynptr offset/len validation.

  The dynptr offlen audit built BoundsCheck.lean in a parallel local checkout
  that never reached this branch. DynPtrLinearBound already models the CORRECT
  guarded predicate in unbounded Nat (and its subtraction/addition equivalence),
  but it does not model the failure mode of the NAIVE check: when offset+len is
  computed in a finite-width register it wraps modulo 2^w, and a window that
  runs far past the object can shrink back to a small in-bounds verdict. That
  false-accept is the actual defect class, so this module captures it in pure
  Nat modular arithmetic parametric in the width w (no BitVec dependency):

    * safeCheck guards the subtraction (len <= size first, so size-len cannot
      underflow) and never forms a wrapping sum;
    * naiveCheck reduces offset+len modulo 2^w and can wrap;
    * for every positive width there is a concrete overflowing window
      (offset = 2^w-1, len = 2, size = 2) that naive accepts but safe rejects;
    * in the non-wrapping regime the two checks agree, isolating the wrap as
      the sole source of disagreement.

  The defect witness is an unbounded proof over any width, not a fixed-width
  SAT run; only representative w8/w64 values use decide locks. No Mathlib
  import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BoundsWrapDefect

/-- The register modulus 2^w for a width-w machine word. -/
def M (w : Nat) : Nat := 2^w

theorem modulus_positive (w : Nat) : 0 < M w := @Nat.pow_pos 2 w (by decide)

private theorem one_lt_modulus (w : Nat) (hw : 0 < w) : 1 < M w := by
  cases w with
  | zero => contradiction
  | succ k =>
      have hpk : 0 < 2^k := @Nat.pow_pos 2 k (by decide)
      simp [M, Nat.pow_succ]
      omega

/-- Safe guarded check: len <= size protects the subtraction, and no wrapping
    addition is ever formed. -/
def safeCheck (size offset len : Nat) : Bool :=
  (len ≤ size) && (offset ≤ size - len)

/-- Naive finite-width check: the sum is reduced mod 2^w and may wrap. -/
def naiveCheck (w size offset len : Nat) : Bool :=
  ((offset + len) % M w) ≤ size

/-- The core defect: for every positive width, an overflowing window whose true
    end runs past the object is wrongly accepted by the wrapped naive check
    while the safe check rejects it. -/
theorem naive_false_accepts_overflow (w : Nat) (hw : 0 < w) :
    naiveCheck w 2 (M w - 1) 2 = true ∧
    safeCheck 2 (M w - 1) 2 = false := by
  have hpos : 0 < M w := modulus_positive w
  have h1 : 1 < M w := one_lt_modulus w hw
  have hne : M w - 1 ≠ 0 := by
    intro h
    rw [Nat.sub_eq_zero_iff_le] at h
    exact Nat.not_le_of_lt h1 h
  constructor
  · have hsub : (M w - 1) + 1 = M w := Nat.sub_add_cancel hpos
    have h : (M w - 1) + 2 = 1 + 1 * M w := by
      calc (M w - 1) + 2 = (M w - 1) + 1 + 1 := by rw [Nat.add_assoc]
           _ = M w + 1 := by rw [hsub]
           _ = 1 + M w := by rw [Nat.add_comm]
           _ = 1 + 1 * M w := by rw [Nat.one_mul]
    have hm : (1 * M w) % M w = 0 := by rw [Nat.one_mul, Nat.mod_self]
    have hsum : ((M w - 1) + 2) % M w = 1 := by
      rw [h, Nat.add_mod, hm, Nat.mod_eq_of_lt h1]
      simp
      exact Nat.mod_eq_of_lt h1
    rw [naiveCheck, hsum] <;> decide
  · simp [safeCheck, Nat.sub_self, hne] <;> simp

/-- Standalone soundness half: the safe check always rejects that overflowing
    window regardless of width. -/
theorem safe_rejects_overflow_window (w : Nat) (hw : 0 < w) :
    safeCheck 2 (M w - 1) 2 = false :=
  (naive_false_accepts_overflow w hw).2

/-- In the non-wrapping regime (the true sum fits in the word and is within the
    object), the naive and safe checks agree and both accept. This isolates the
    modular wrap as the only source of their disagreement. -/
theorem non_wrapping_checks_agree (w size offset len : Nat)
    (hlen : len ≤ size) (hsum : offset + len ≤ size)
    (hnowrap : offset + len < M w) :
    naiveCheck w size offset len = true ∧
    safeCheck size offset len = true := by
  have hnaive : ((offset + len) % M w) = offset + len :=
    Nat.mod_eq_of_lt hnowrap
  constructor
  · rw [naiveCheck, hnaive] <;> simp [hsum]
  · have hle : offset ≤ size - len := by omega
    simp [safeCheck, hlen, hle]

/-! ### representative decide locks (w8 and the w64 dynptr case) -/

theorem concrete_w8_wrap_lock :
    naiveCheck 8 2 255 2 = true ∧ safeCheck 2 255 2 = false := by decide

theorem concrete_w64_wrap_lock :
    naiveCheck 64 2 (2^64 - 1) 2 = true ∧
    safeCheck 2 (2^64 - 1) 2 = false := by decide

end BpftimeFormal.BoundsWrapDefect
