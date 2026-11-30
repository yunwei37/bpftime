/-
  BpftimeFormal.DirectReadSignExtend - the is_ldsx signed-load sign extension
  that runs through the same unaligned get_unaligned path as unsigned loads.

  Source audit:
  results/linux-kernel-findings/direct-read-unaligned-fix-audit.md (negative;
  bpf_map_direct_read D2). UnalignedLoad covers the little-endian byte assembly
  and the size whitelist, DirectReadAlign the access-width alignment; this module
  is orthogonal and covers the signed interpretation. A signed load of width w
  treats the high bit of the w-bit value as a sign bit: a value below 2^(w-1) is
  positive and returned unchanged, a value at or above 2^(w-1) is negative and
  the upper (64-w) bits are filled with ones, i.e. x + (2^64 - 2^w). We model
  that extension, prove zero extends to zero, positive values stay small,
  negative values reach the upper-filled 64-bit region, and pin the concrete
  s8/s16/s32/s64 positive and negative boundary values including the -1 all-ones
  case. Large concrete powers are first rewritten to numerals (the kernel does
  not expose norm_num) before decide closes the arithmetic. The byte assembly
  itself stays in UnalignedLoad; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DirectReadSignExtend

/-! ### the w-bit to 64-bit sign extension -/

/-- Sign-extend a w-bit unsigned value into a 64-bit Nat representation: when the
    sign bit (bit w-1) is set, fill the upper (64-w) bits with ones. -/
def signExtend (x w : Nat) : Nat :=
  if x ≥ 2 ^ (w - 1) then x + (2 ^ 64 - 2 ^ w) else x

/-! ### zero and the positive/negative split -/

/-- Zero has no sign bit set at any positive width and extends to zero. -/
theorem zero_extends_to_zero (w : Nat) (hw : 0 < w) :
    signExtend 0 w = 0 := by
  cases w with
  | zero => omega
  | succ w' => simp [signExtend] <;> omega

/-- A value below the sign-bit threshold is positive and returned unchanged. -/
theorem positive_value_unchanged (x w : Nat)
    (_hw : 0 < w) (h : x < 2 ^ (w - 1)) :
    signExtend x w = x := by
  simp only [signExtend]
  rw [ite_eq_right (by omega)]

/-- A value at or above the threshold is negative: the result reaches the
    upper-filled region starting at (2^64 - 2^w). -/
theorem negative_value_fills_upper_bits (x w : Nat)
    (_hw : 0 < w) (h : x ≥ 2 ^ (w - 1)) :
    signExtend x w ≥ 2 ^ 64 - 2 ^ w := by
  simp only [signExtend]
  rw [ite_eq_left h]
  omega

/-- For a positive in-range value the signed and unsigned reads agree. -/
theorem positive_signed_equals_unsigned (x w : Nat)
    (hw : 0 < w) (h : x < 2 ^ (w - 1)) :
    signExtend x w = x :=
  positive_value_unchanged x w hw h

/-! ### concrete boundary locks for the four load widths -/

/-- s8: small positive and the 0x7f max positive are unchanged; the first
    negative 0x80 and the all-ones 0xff (-1) fill the upper bits. -/
theorem s8_small_positive :
    signExtend 5 8 = 5 := by simp [signExtend] <;> decide

theorem s8_max_positive :
    signExtend 127 8 = 127 := by simp [signExtend] <;> decide

theorem s8_first_negative :
    signExtend 128 8 = 18446744073709551488 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h8 : 2 ^ 8 = 256 := by decide
  have h7 : 2 ^ 7 = 128 := by decide
  unfold signExtend; rw [h7, h64, h8]; decide

theorem s8_all_ones :
    signExtend 255 8 = 18446744073709551615 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h8 : 2 ^ 8 = 256 := by decide
  have h7 : 2 ^ 7 = 128 := by decide
  unfold signExtend; rw [h7, h64, h8]; decide

/-- s16: the sign threshold is 2^15 and -1 is again all ones. -/
theorem s16_positive_small :
    signExtend 1000 16 = 1000 := by simp [signExtend] <;> decide

theorem s16_max_positive :
    signExtend 32767 16 = 32767 := by simp [signExtend] <;> decide

theorem s16_first_negative :
    signExtend 32768 16 = 18446744073709518848 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h16 : 2 ^ 16 = 65536 := by decide
  have h15 : 2 ^ 15 = 32768 := by decide
  unfold signExtend; rw [h15, h64, h16]; decide

theorem s16_all_ones :
    signExtend 65535 16 = 18446744073709551615 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h16 : 2 ^ 16 = 65536 := by decide
  have h15 : 2 ^ 15 = 32768 := by decide
  unfold signExtend; rw [h15, h64, h16]; decide

/-- s32: positive values stay below 2^31, the first negative enters the upper
    dword. -/
theorem s32_positive_small :
    signExtend 100000 32 = 100000 := by simp [signExtend] <;> decide

theorem s32_max_positive :
    signExtend 2147483647 32 = 2147483647 := by simp [signExtend] <;> decide

theorem s32_first_negative :
    signExtend 2147483648 32 = 18446744071562067968 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h32 : 2 ^ 32 = 4294967296 := by decide
  have h31 : 2 ^ 31 = 2147483648 := by decide
  unfold signExtend; rw [h31, h64, h32]; decide

/-- s64: at the full width there are no upper bits to fill, so the value is its
    own 64-bit representation. -/
theorem s64_full_width_identity :
    signExtend 100 64 = 100 ∧
    signExtend 9223372036854775807 64 = 9223372036854775807 := by
  simp [signExtend] <;> decide

end BpftimeFormal.DirectReadSignExtend
