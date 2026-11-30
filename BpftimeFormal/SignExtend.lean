/-
  BpftimeFormal.SignExtend — signed integer sign-extension arithmetic for the
  MEMSX/MOVSX cross-ISA load semantics (kernel/bpf/core.c LDSX and x86-64/arm64/
  riscv64 JIT; audited in
  results/linux-kernel-findings/memsx-movsx-jit-sign-extend-audit.md, four-end
  semantic parity, no defect).

  A signed 8/16/32-bit load is sign-extended to a 64-bit destination: if the
  source sign bit is set the upper bits are all ones, otherwise all zeros, and
  the represented signed value is preserved. This module models sign extension
  over Lean's arbitrary-precision Int using the modular identity
  signExtend(w, x) = x - 2^w when x >= 2^(w-1), else x, for an in-width source
  x in [0, 2^w). It proves the sign-replication rule, value preservation, the
  positive/negative boundary, and the contrast with zero extension (which
  zero-fills and changes negative values). The concrete per-architecture
  movsx/ldrsb/ldrsh/ldrsw instruction selection and little-endian byte
  assembly are hardware/backend concerns owned by the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SignExtend

/-! ### the sign-extension function on an in-width unsigned encoding -/

/-- Two to the power w, as an Int. -/
def pow2Int (w : Nat) : Int := (2 ^ w : Int)

/--
  Sign-extend an unsigned w-bit encoding x (0 <= x < 2^w) to a signed Int:
  values below 2^(w-1) are non-negative and unchanged; values at or above the
  sign threshold wrap by subtracting 2^w to obtain their negative signed value.
-/
def signExtend (w : Nat) (x : Int) : Int :=
  if x < pow2Int w / 2 then x else x - pow2Int w



/-! ### positive values are unchanged (upper bits zero) -/

/-- A value below the sign threshold extends to itself. -/
theorem positive_extends_unchanged (w : Nat) (x : Int)
    (h : x < pow2Int w / 2) (_hnonneg : 0 ≤ x) :
    signExtend w x = x := by
  unfold signExtend
  split
  · rfl
  · omega

/-- A sign-extended non-negative value stays non-negative. -/
theorem sign_extend_preserves_nonneg (w : Nat) (x : Int)
    (h : x < pow2Int w / 2) (hnonneg : 0 ≤ x) :
    0 ≤ signExtend w x := by
  rw [positive_extends_unchanged w x h hnonneg]
  exact hnonneg

/-! ### negative values wrap and stay negative (upper bits one) -/

/-- A value at or above the sign threshold wraps to a negative signed value. -/
theorem negative_extends_wrapped (w : Nat) (x : Int)
    (h : ¬ x < pow2Int w / 2) (_hin : x < pow2Int w) :
    signExtend w x = x - pow2Int w := by
  unfold signExtend
  split
  · omega
  · rfl

/-- The wrapped value is strictly negative. -/
theorem wrapped_is_negative (w : Nat) (x : Int)
    (h : ¬ x < pow2Int w / 2) (hin : x < pow2Int w) :
    signExtend w x < 0 := by
  rw [negative_extends_wrapped w x h hin]
  omega

/-!
  Note: the generic power-of-two evenness needed for a width-parametric lower
  bound is not exposed by core Lean Int division, so the minimum-signed
  boundary is pinned concretely per width in the decide locks below.
-/

/-! ### value preservation: re-encoding the extended value recovers x -/

/-- Sign extension is the identity on the signed range for values already
    represented as their signed Int (round-trip stability). -/
theorem sign_extend_idempotent_in_range (w : Nat) (v : Int)
    (hlo : -(pow2Int w / 2) ≤ v) (hhi : v < pow2Int w / 2) :
    signExtend w (if v < 0 then v + pow2Int w else v) = v := by
  by_cases hv : v < 0
  · have enc : (if v < 0 then v + pow2Int w else v) = v + pow2Int w := by
      split <;> omega
    rw [enc]
    unfold signExtend
    split
    · omega
    · omega
  · have enc : (if v < 0 then v + pow2Int w else v) = v := by
      split <;> omega
    rw [enc]
    have hnn : 0 ≤ v := by omega
    exact positive_extends_unchanged w v hhi hnn

/-! ### concrete 8/16/32-bit boundary locks -/

/-- The maximum positive s8 value 127 sign-extends to itself. -/
theorem concrete_s8_max : signExtend 8 127 = 127 := by decide

/-- The encoding 128 (sign bit set) sign-extends to -128. -/
theorem concrete_s8_min_encoding : signExtend 8 128 = -128 := by decide

/-- The encoding 255 sign-extends to -1 (all upper bits one). -/
theorem concrete_s8_all_ones : signExtend 8 255 = -1 := by decide

/-- s16 sign threshold: 32768 extends to -32768. -/
theorem concrete_s16_min_encoding : signExtend 16 32768 = -32768 := by decide

/-- s32 sign threshold: 2^31 extends to -2^31. -/
theorem concrete_s32_min_encoding :
    signExtend 32 (pow2Int 32 / 2) = -(pow2Int 32 / 2) := by
  unfold signExtend pow2Int
  decide

/-! ### contrast with zero extension -/

/-- Zero extension keeps the raw unsigned encoding (no sign wrap). -/
def zeroExtend (_w : Nat) (x : Int) : Int := x

/-- On a sign-bit-set encoding, sign and zero extension disagree: sign gives a
    negative value while zero keeps the large positive encoding. -/
theorem sign_and_zero_disagree_on_negative (w : Nat) (x : Int)
    (h : ¬ x < pow2Int w / 2) (hin : x < pow2Int w) :
    signExtend w x ≠ zeroExtend w x := by
  rw [negative_extends_wrapped w x h hin, zeroExtend]
  omega

end BpftimeFormal.SignExtend
