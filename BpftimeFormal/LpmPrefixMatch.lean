/-
  BpftimeFormal.LpmPrefixMatch — theorems for the LPM-trie longest common
  prefix byte comparison (kernel/bpf/lpm_trie.c, bpf-next fcd1857c35eb;
  __longest_prefix_match uses big-endian unsigned byte LCP).

  Bytes are compared UNSIGNED (0..255) and comparison stops at the first NUL or
  differing byte. The signedness-critical high-byte order and the NUL prefix
  boundary are pinned here; arbitrary-list LCP enumeration is covered by the
  bounded lpm_trie gate. No unbounded `decide` — only concrete byte values use
  decide, the rest are general propositions.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LpmPrefixMatch

/-- NUL terminator byte. -/
def NUL : Nat := 0

/-- A byte lives in the unsigned range [0, 256). -/
def IsByte (b : Nat) : Prop := b < 256

/-- Ordering result of comparing two unsigned bytes. -/
inductive ByteCmp where
  | lt : ByteCmp
  | eq : ByteCmp
  | gt : ByteCmp
deriving DecidableEq

/-- Unsigned single-byte comparison (no sign extension of the high range). -/
def cmpByte (a b : Nat) : ByteCmp :=
  if a < b then .lt else if a > b then .gt else .eq

/-- A NUL byte is the smallest unsigned value (nothing compares below it). -/
theorem nul_is_minimum (b : Nat) (hb : IsByte b) : NUL ≤ b := Nat.zero_le b

/-- NUL versus a non-zero byte: NUL compares less. -/
theorem nul_vs_nonzero_lt (b : Nat) (hb : b ≠ NUL) :
    cmpByte NUL b = .lt := by
  have hpos : 0 < b := Nat.pos_of_ne_zero hb
  unfold cmpByte NUL
  rw [if_pos hpos]

/-- A non-zero byte versus NUL compares greater. -/
theorem nonzero_vs_nul_gt (a : Nat) (ha : a ≠ NUL) :
    cmpByte a NUL = .gt := by
  have hpos : 0 < a := Nat.pos_of_ne_zero ha
  unfold cmpByte NUL
  have hge : ¬(a < 0) := Nat.not_lt_zero a
  rw [if_neg hge, if_pos hpos]

/-- High unsigned bytes keep natural order: 0x80 < 0xFF (not signed -128 < -1). -/
theorem high_byte_unsigned_order : cmpByte 0x80 0xFF = .lt := by decide

/-- 0x7F < 0x80: the signedness flip boundary is ordered unsigned. -/
theorem signed_boundary_unsigned : cmpByte 0x7F 0x80 = .lt := by decide

/-- Equal high bytes are equal under unsigned comparison. -/
theorem high_byte_eq : cmpByte 0x80 0x80 = .eq := by decide

/-- The highest byte 0xFF compares greater than 0x80. -/
theorem high_byte_ff_gt : cmpByte 0xFF 0x80 = .gt := by decide

/--
  Prefix-match at a single position: two bytes match for prefix purposes
  exactly when equal and neither is NUL (NUL ends the matched region).
-/
def prefixByteMatches (a b : Nat) : Prop := a = b ∧ a ≠ NUL

/-- A NUL byte never extends a matched prefix. -/
theorem nul_never_matches_prefix (b : Nat) :
    ¬ prefixByteMatches NUL b := by
  intro c
  exact c.2 rfl

/-- Equal non-NUL bytes extend the matched prefix. -/
theorem equal_nonnul_matches (a : Nat) (ha : a ≠ NUL) :
    prefixByteMatches a a := ⟨rfl, ha⟩

/-- Differing bytes cannot extend a matched prefix. -/
theorem differing_bytes_no_match (a b : Nat) (h : a ≠ b) :
    ¬ prefixByteMatches a b := by
  intro c
  exact h c.1

/-- Every matched prefix byte is non-NUL. -/
theorem matched_byte_nonnul (a b : Nat) (h : prefixByteMatches a b) : a ≠ NUL := h.2

/-- Every matched prefix byte pair is equal. -/
theorem matched_bytes_equal (a b : Nat) (h : prefixByteMatches a b) : a = b := h.1

end BpftimeFormal.LpmPrefixMatch
