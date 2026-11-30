/-
  BpftimeFormal.CsumDiff - bpf_csum_diff size-alignment gate and one's-
  complement 16-bit checksum folding.

  Source audit: results/helper-bounds-audit-strncmp-csum-getstack-20261129.md
  (negative). bpftime_csum_diff rejects any size that is not a multiple of
  four up front (-EINVAL), skips NULL from/to buffers, and accumulates into a
  signed int; on an oversized buffer it returns -EINVAL rather than folding the
  one's-complement sum the way the kernel does (a behavioral simplification on
  verifier-size-limited, practically unreachable inputs, not a memory error).

  We formalize the two durable, input-independent facts: the 4-byte alignment
  gate (a non-multiple size is invalid; zero is a valid no-buffer call), and the
  one's-complement carry fold as a pure Nat function. A single fold adds the
  high and low 16-bit halves; it is a fixed point inside the 16-bit range and
  strictly decreases any value above it, so for the verifier-bounded 32-bit
  accumulator domain two folds always land in [0, 65535]. The signed-int EINVAL
  path and the actual buffer walks stay in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CsumDiff

/-! ### 4-byte alignment gate -/

/-- A csum_diff buffer size is valid only when it is a multiple of four. -/
def validCsumSize (size : Nat) : Prop := size % 4 = 0

/-- A size whose remainder is nonzero is rejected by the gate. -/
theorem non_multiple_rejected (size : Nat) (h : size % 4 ≠ 0) :
    ¬ validCsumSize size := by
  unfold validCsumSize
  exact h

/-- Zero is a valid size: a call with no buffers is well-formed. -/
theorem zero_size_valid : validCsumSize 0 := by
  unfold validCsumSize
  decide

/-- Four-byte steps preserve validity: adding four keeps the remainder zero. -/
theorem adding_four_keeps_valid (size : Nat) (h : validCsumSize size) :
    validCsumSize (size + 4) := by
  unfold validCsumSize at *
  omega

/-- The gate is exhaustive: any size either passes or is rejected. -/
theorem size_gate_partition (size : Nat) :
    validCsumSize size ∨ ¬ validCsumSize size := by
  unfold validCsumSize
  by_cases h : size % 4 = 0
  · exact Or.inl h
  · exact Or.inr h

/-! ### one's-complement carry fold -/

/-- The 16-bit modulus, 2^16. -/
def u16Modulus : Nat := 65536

/-- One carry fold: add the high 16-bit half to the low 16-bit half, matching
    the Internet checksum `(sum & 0xffff) + (sum >> 16)` step. -/
def foldOnce (s : Nat) : Nat := s % u16Modulus + s / u16Modulus

/-- Inside the 16-bit range the fold is the identity (no carries remain). -/
theorem fold_once_idempotent_in_range (s : Nat) (h : s < u16Modulus) :
    foldOnce s = s := by
  unfold foldOnce
  rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h] <;> rfl

/-- Above the range the fold strictly decreases the value, guaranteeing
    iteration terminates at the fixed point. -/
theorem fold_once_strictly_decreases (s : Nat) (h : u16Modulus ≤ s) :
    foldOnce s < s := by
  unfold foldOnce u16Modulus
  have id : s = (s / 65536) * 65536 + (s % 65536) :=
    Eq.symm (Nat.div_add_mod' s 65536)
  rw [id]
  have hb : 0 < 65536 := by decide
  have qpos : 0 < s / 65536 := Nat.div_pos h hb
  omega

/-- The fold never increases a value, in or out of range. -/
theorem fold_once_non_increasing (s : Nat) : foldOnce s ≤ s := by
  unfold foldOnce u16Modulus
  have id : s = (s / 65536) * 65536 + (s % 65536) :=
    Eq.symm (Nat.div_add_mod' s 65536)
  rw [id]
  omega

/-! ### two folds bound the verifier-limited 32-bit accumulator domain -/

/-- Helper: any value at most 2b-2 folds back into the 16-bit range in one
    step (the excluded 2b-1 would require one extra fold). -/
theorem fold_once_of_lt_two_b (t : Nat) (h : t ≤ 2 * 65536 - 2) :
    foldOnce t < u16Modulus := by
  unfold foldOnce u16Modulus
  by_cases hq0 : t / 65536 = 0
  · rw [hq0]
    exact Nat.mod_lt t (by decide)
  · have hq1 : t / 65536 = 1 := by
      have h4 : 65536 * (t / 65536) ≤ t := Nat.mul_div_le t 65536
      omega
    have hle : t % 65536 ≤ 65534 := by
      have e2 : t = 65536 + (t % 65536) := by
        have e : 65536 * (t / 65536) + (t % 65536) = t :=
          Nat.div_add_mod t 65536
        calc t
          = 65536 * (t / 65536) + (t % 65536) := e.symm
        _ = 65536 * 1 + (t % 65536) := by rw [hq1]
        _ = 65536 + (t % 65536) := by rw [Nat.mul_one]
      have hc : (2 * 65536 - 2) = 65536 + 65534 := by decide
      rw [e2] at h
      rw [hc] at h
      exact Nat.add_le_add_iff_left.mp h
    rw [hq1]
    have h9 : t % 65536 + 1 ≤ 65535 := Nat.add_le_add hle (Nat.le_refl 1)
    exact Nat.lt_of_le_of_lt h9 (by decide)

/-- For any accumulator below 2^32 (the realistic bounded domain), a second
    fold lands inside the 16-bit range. -/
theorem two_folds_reach_u16 (s : Nat) (h : s < 4294967296) :
    foldOnce (foldOnce s) < u16Modulus := by
  have hrb : s % 65536 < 65536 := Nat.mod_lt s (by decide)
  have hqb : s / 65536 < 65536 := Nat.div_lt_of_lt_mul h
  have hr' : s % 65536 ≤ 65535 := Nat.le_of_lt_succ hrb
  have hq' : s / 65536 ≤ 65535 := Nat.le_of_lt_succ hqb
  have hsum : s % 65536 + s / 65536 ≤ 2 * 65536 - 2 := by
    have hadd := Nat.add_le_add hr' hq'
    have heq : 65535 + 65535 = 2 * 65536 - 2 := by decide
    rw [heq] at hadd
    exact hadd
  have hdef : foldOnce s = s % 65536 + s / 65536 := by
    unfold foldOnce u16Modulus <;> rfl
  rw [hdef]
  exact fold_once_of_lt_two_b (s % 65536 + s / 65536) hsum

/-- Once in range, repeated folding is stable: the checksum reduction is a
    fixed point. -/
theorem folded_value_is_fixed_point (s : Nat) (h : s < u16Modulus) :
    foldOnce (foldOnce s) = s := by
  have h1 : foldOnce s = s := fold_once_idempotent_in_range s h
  rw [h1]
  exact fold_once_idempotent_in_range s h

/-! ### one's-complement checksum is the complement of the folded sum -/

/-- The final transport checksum is the one's complement of the folded sum,
    equivalently u16Modulus - 1 minus the folded value. -/
def checksum16 (folded : Nat) : Nat := (u16Modulus - 1) - folded

/-- For an in-range folded sum the checksum stays inside the 16-bit range. -/
theorem checksum_in_range (folded : Nat) (_h : folded < u16Modulus) :
    checksum16 folded < u16Modulus := by
  unfold checksum16 u16Modulus
  omega

/-- A folded sum of zero yields the all-ones checksum (65535). -/
theorem zero_fold_gives_all_ones : checksum16 0 = 65535 := by decide

/-- The all-ones folded sum yields a zero checksum. -/
theorem all_ones_fold_gives_zero : checksum16 65535 = 0 := by decide

/-! ### concrete decide locks -/

/-- A non-multiple size 6 is rejected while size 8 passes. -/
theorem concrete_alignment_gate :
    (¬ validCsumSize 6) ∧ validCsumSize 8 := by
  unfold validCsumSize
  decide

/-- Folding a value with a carry (0x10001) adds its halves to 2. -/
theorem concrete_fold_carry : foldOnce 65537 = 2 := by decide

/-- Two folds of a carry-heavy value (131071 = 2*65536 - 1) land in range at 1. -/
theorem concrete_two_folds_settle :
    foldOnce (foldOnce 131071) = 1 := by decide

end BpftimeFormal.CsumDiff
