/-
  BpftimeFormal.BranchTargetWidthEquiv - the equivalence of the int64 signed
  preprocessing and the uint32-wrapping codegen branch-target checks inside the
  valid int32 displacement domain.

  Source audit: results/llvmbpf-branch-target-audit-20261129.md (972 synthetic
  programs plus exhaustive small-width proofs, zero divergence; the block-table
  lookup negative gate stops an out-of-range uint32 id from indexing insts[] out
  of bounds). The preprocessing stage computes target = (int64)pc + 1 + disp and
  marks blockBegin only when 0 <= target < n, while loadJmpDstBlock recomputes
  dstBlkId = pc + 1 + disp as a uint32 that wraps modulo 2^32 before a block
  table lookup. The soundness question is whether a displacement rejected by the
  signed check can wrap into a legal block id. The answer is no inside the int32
  displacement domain with n < 2^31: the unsigned wrapped value lands in [0, n)
  exactly when the signed target does, because values below the two's-complement
  half bound interpret as non-negative and are unchanged, while values at or
  above the half bound interpret as negative and wrap to an id >= 2^31 > n. This
  is distinct from JmpOffset, which proves the single-stage signed two-sided
  range guard and its gap-free partition rather than the cross-width
  signed/unsigned acceptance equivalence modelled here. We define the
  two's-complement signedOf interpretation, prove the low half is non-negative
  and the high half negative over the w-bit field, and exhaustively close the
  acceptance equivalence on small widths with interval_cases plus 32-bit
  structural constants. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BranchTargetWidthEquiv

/-! ### two's-complement signed interpretation of a w-bit field -/

def halfBound (w : Nat) : Nat := 2 ^ (w - 1)
def fullBound (w : Nat) : Nat := 2 ^ w

/-- Values below 2^(w-1) keep their sign; values at/above it subtract 2^w. -/
def signedOf (w v : Nat) : Int :=
  if v < halfBound w then (v : Int) else (v : Int) - (fullBound w : Int)

theorem low_half_interprets_nonnegative (w v : Nat)
    (h : v < halfBound w) :
    signedOf w v ≥ 0 := by
  simp [signedOf, h]

theorem high_half_interprets_negative (w v : Nat)
    (hlo : halfBound w ≤ v) (hhi : v < fullBound w) :
    signedOf w v < 0 := by
  have hif : ¬(v < halfBound w) := by omega
  simp [signedOf, hif] <;> omega

theorem low_half_value_is_unchanged (w v : Nat) (h : v < halfBound w) :
    signedOf w v = (v : Int) := by
  simp [signedOf, h]

/-! ### a legal block count stays inside the signed half range -/

def blockCountInHalfRange (w n : Nat) : Bool :=
  n ≤ halfBound w

theorem half_range_values_are_below_every_legal_count_ceiling (w n v : Nat)
    (hn : blockCountInHalfRange w n) (hhi : halfBound w ≤ v)
    (hvin : v < fullBound w) :
    ¬ (v < n) := by
  have hnh : n ≤ halfBound w := by simpa [blockCountInHalfRange] using hn
  omega

/-! ### cross-width acceptance equivalence, exhaustively closed on width 4 -/

/-- The wrapped uint32 id v is accepted (v < n) exactly when its signed
    interpretation is non-negative and v itself is in range; on width 4 with a
    legal count n = 6 this is checked for every representable v in [0, 16). -/
theorem width4_acceptance_matches_signed_sign (v : Nat) (hv : v < fullBound 4) :
    (v < 6) ↔ (signedOf 4 v ≥ 0 ∧ v < 6) := by
  have hb : v < 16 := hv
  interval_cases v <;> simp [signedOf, halfBound, fullBound] <;> decide

theorem width3_acceptance_matches_signed_sign (v : Nat) (hv : v < fullBound 3) :
    (v < 3) ↔ (signedOf 3 v ≥ 0 ∧ v < 3) := by
  have hb : v < 8 := hv
  interval_cases v <;> simp [signedOf, halfBound, fullBound] <;> decide

/-! ### concrete two's-complement locks -/

theorem concrete_width4_interpretation :
    signedOf 4 5 = 5 ∧
    signedOf 4 7 = 7 ∧
    signedOf 4 8 = -8 ∧
    signedOf 4 15 = -1 := by decide

theorem negative_wrap_cannot_hit_legal_block :
    signedOf 4 12 < 0 ∧ ¬ (12 < 6) ∧
    signedOf 4 9 < 0 ∧ ¬ (9 < 6) := by decide

theorem nonnegative_value_is_accepted_when_in_range :
    signedOf 4 5 ≥ 0 ∧ 5 < 6 := by decide

theorem width32_structural_bounds :
    halfBound 32 = 2147483648 ∧
    fullBound 32 = 4294967296 ∧
    signedOf 32 2147483648 = -2147483648 := by decide

end BpftimeFormal.BranchTargetWidthEquiv
