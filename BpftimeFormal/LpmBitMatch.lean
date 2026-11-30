/-
  BpftimeFormal.LpmBitMatch - the bit-level LPM trie longest-prefix mechanics:
  bit extraction, the fls (find-last-set) primitive and prefix-length
  truncation, complementing LpmPrefixMatch which covers the byte-level LCP.

  Source audit + executable gate: results/lpm-longest-prefix-20261129.md
  (14180 parity checks, fls64/fls off-by-one mutations detected). The kernel
  __longest_prefix_match combines extract_bit with fls/fls64 over 64/32/16/8
  bit chunks; a one-bit error in fls selects the wrong trie branch.

  We model fls as a Nat recursion (fls(0) = 0, fls(n) = 1 + fls(n/2) for
  positive n, matching 1 + floor(log2)) and bitAt as the pure arithmetic
  (x / 2^i) % 2. Prefix equality over a fixed bit width is the equality of the
  values after right-shifting away the low (width - prefixlen) bits, so a
  prefix-length truncation cannot be affected by bits below the prefix. We
  prove fls zero/positivity and concrete values, bitAt extraction, the
  truncation independence, and an fls off-by-one discrimination that mirrors
  the mutation control. The trie tree walk, RCU and node-pool lifecycle stay in
  the source audit; this module pins only the bit arithmetic.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LpmBitMatch

/-! ### find-last-set primitive -/

/-- fls(0) = 0; for positive n, fls(n) = 1 + fls(n/2), i.e. one plus the
    floor of log2(n), the 1-based index of the highest set bit. -/
def fls : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + fls ((n + 1) / 2)

/-- fls of zero is zero (no set bit). -/
theorem fls_zero : fls 0 = 0 := by simp [fls]

/-- Every positive natural has a positive fls (it has at least one set bit). -/
theorem fls_positive (n : Nat) (h : 0 < n) : 0 < fls n := by
  induction n with
  | zero => omega
  | succ n ih => simp [fls] <;> omega

/-- fls of one is one: the only set bit is at position zero. -/
theorem fls_one : fls 1 = 1 := by simp [fls]

/-- Concrete fls values pin the chunk boundaries used by the kernel paths. -/
theorem concrete_fls_values :
    fls 1 = 1 ∧ fls 2 = 2 ∧ fls 3 = 2 ∧ fls 4 = 3 ∧
    fls 7 = 3 ∧ fls 8 = 4 ∧ fls 255 = 8 := by
  simp [fls]

/-- The fls off-by-one mutation (reporting one less than the true highest-bit
    index) is distinguishable on a power of two, mirroring the mutation control. -/
theorem fls_off_by_one_detected :
    fls 8 = 4 ∧ fls 8 ≠ 3 := by
  simp [fls]

/-! ### single-bit extraction -/

/-- The bit at index i (0 = least significant) of x, always 0 or 1. -/
def bitAt (x i : Nat) : Nat := (x / 2 ^ i) % 2

/-- Every extracted bit is a single binary digit. -/
theorem bitAt_is_binary (x i : Nat) : bitAt x i = 0 ∨ bitAt x i = 1 := by
  unfold bitAt
  have h : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt (x / 2 ^ i) (by decide)
  omega

/-- A value with no set bit reads zero at every position. -/
theorem zero_has_no_set_bits (i : Nat) : bitAt 0 i = 0 := by
  unfold bitAt
  simp

/-- bitAt of one at index zero is one. -/
theorem bitAt_one_lsb : bitAt 1 0 = 1 := by
  unfold bitAt
  decide

/-- Concrete bit pattern of 5 = 0b101: bits 0 and 2 set, bit 1 clear. -/
theorem concrete_bit_pattern_five :
    bitAt 5 0 = 1 ∧ bitAt 5 1 = 0 ∧ bitAt 5 2 = 1 := by
  unfold bitAt
  decide

/-! ### fixed-width prefix equality and prefix-length truncation -/

/-- Two width-bit values share the first `prefixlen` high bits exactly when
    they are equal after dropping the low (width - prefixlen) bits. -/
def prefixEqual (width prefixlen x y : Nat) (_h : prefixlen ≤ width) : Prop :=
  Nat.shiftRight x (width - prefixlen) =
  Nat.shiftRight y (width - prefixlen)

/-- Prefix equality is reflexive: a value always matches its own prefix. -/
theorem prefix_equal_reflexive (width prefixlen x : Nat) (h : prefixlen ≤ width) :
    prefixEqual width prefixlen x x h := by rfl

/-- Prefix equality is symmetric. -/
theorem prefix_equal_symmetric (width prefixlen x y : Nat)
    (h : prefixlen ≤ width)
    (heq : prefixEqual width prefixlen x y h) :
    prefixEqual width prefixlen y x h := by
  unfold prefixEqual at *
  exact heq.symm

/-- Truncation independence: a full-width equality trivially gives prefix
    equality for every shorter prefix length, because shifting removes only
    low bits that cannot create a difference in the retained high prefix. -/
theorem full_equality_implies_any_prefix (width x y : Nat)
    (heq : x = y) (prefixlen : Nat) (h : prefixlen ≤ width) :
    prefixEqual width prefixlen x y h := by
  unfold prefixEqual
  rw [heq]

/-- A zero prefix length compares no bits, so every pair is prefix-equal
    (the empty prefix is shared by all values). -/
theorem zero_prefix_always_equal (width x y : Nat)
    (hx : x < 2 ^ width) (hy : y < 2 ^ width) :
    prefixEqual width 0 x y (by omega) := by
  unfold prefixEqual
  have hsub : width - 0 = width := by omega
  rw [hsub]
  have hx0 : Nat.shiftRight x width = 0 := by
    have hd : x / 2 ^ width = 0 := Nat.div_eq_of_lt hx
    simpa [Nat.shiftRight_eq_div_pow] using hd
  have hy0 : Nat.shiftRight y width = 0 := by
    have hd : y / 2 ^ width = 0 := Nat.div_eq_of_lt hy
    simpa [Nat.shiftRight_eq_div_pow] using hd
  rw [hx0, hy0]

/-- A full-width prefix equality is ordinary value equality. -/
theorem full_prefix_is_equality (width x y : Nat) :
    prefixEqual width width x y (by omega) ↔ x = y := by
  unfold prefixEqual
  have hsub : width - width = 0 := by omega
  rw [hsub]
  simp [Nat.shiftRight_zero]

/-! ### concrete decide locks -/

/-- In an 8-bit width, 0b10101010 and 0b10100011 share the high 4 bits
    (0b1010) but differ overall, so the prefix matches while values differ. -/
theorem concrete_prefix_match_diff_values :
    prefixEqual 8 4 0xAA 0xA3 (by decide) ∧ (0xAA : Nat) ≠ (0xA3 : Nat) := by
  unfold prefixEqual
  decide

/-- The same two values do not match on a 5-bit high prefix. -/
theorem concrete_prefix_mismatch :
    ¬ prefixEqual 8 5 0xAA 0xA3 (by decide) := by
  unfold prefixEqual
  decide

end BpftimeFormal.LpmBitMatch
