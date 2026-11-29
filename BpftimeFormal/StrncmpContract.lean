/-
  BpftimeFormal.StrncmpContract — theorems for the kernel bpf_strncmp helper
  contract (kernel/bpf/helpers.c:580, bpf-next fcd1857c35eb; wraps libc
  strncmp(s1, s2, n)).

  The signedness-critical properties are pinned by concrete decide proofs over
  the unsigned byte boundary, plus structural zero-length/empty/NUL-NUL
  theorems. Bytes are compared UNSIGNED (0..255), never sign-extended; the high
  range 0x80..0xFF keeps natural order instead of the signed char interpretation
  (where 0x80 would read as -128).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.StrncmpContract

/-- NUL is the zero byte, the string terminator. -/
def NUL : Nat := 0

/-- Bounded, NUL-aware comparison over byte lists, mirroring strncmp. -/
inductive Cmp where
  | lt : Cmp
  | eq : Cmp
  | gt : Cmp
deriving DecidableEq

def strncmp (s1 s2 : List Nat) (n : Nat) : Cmp :=
  match n with
  | 0 => .eq
  | n + 1 =>
      match s1, s2 with
      | [], [] => .eq
      | [], b :: _ => if b = NUL then .eq else .lt
      | a :: _, [] => if a = NUL then .eq else .gt
      | a :: as', b :: bs' =>
          if a = NUL ∧ b = NUL then .eq
          else if a = NUL then .lt
          else if b = NUL then .gt
          else if a < b then .lt
          else if a > b then .gt
          else strncmp as' bs' n

/-- Zero length always compares equal, regardless of the strings. -/
theorem strncmp_zero_len_eq (s1 s2 : List Nat) :
    strncmp s1 s2 0 = .eq := by
  unfold strncmp <;> rfl

/-- Two empty lists compare equal for any bound. -/
theorem strncmp_empty_eq (n : Nat) : strncmp [] [] n = .eq := by
  cases n with
  | zero => rfl
  | succ _ => unfold strncmp <;> rfl

/-- A NUL byte in both single-byte strings terminates comparison as equal. -/
theorem nul_nul_terminates_eq :
    strncmp [NUL] [NUL] 1 = .eq := by
  unfold strncmp NUL <;> decide

/-- NUL versus a non-zero byte: the NUL-terminated string compares less. -/
theorem nul_vs_nonzero_lt : strncmp [0] [1] 1 = .lt := by decide

/-- A non-zero byte versus NUL compares greater. -/
theorem nonzero_vs_nul_gt : strncmp [1] [0] 1 = .gt := by decide

/-- Signedness boundary: 0x7F < 0x80 unsigned (flips under signed char). -/
theorem boundary_7f_lt_80 : strncmp [0x7F] [0x80] 1 = .lt := by decide

/-- 0x80 < 0xFF unsigned (high bytes keep natural order, not -128 < -1). -/
theorem boundary_80_lt_ff : strncmp [0x80] [0xFF] 1 = .lt := by decide

/-- 0x80 equals itself; the high unsigned byte is a valid comparable value. -/
theorem boundary_80_eq_80 : strncmp [0x80] [0x80] 1 = .eq := by decide

/-- Distinct adjacent high bytes 0x80 vs 0x81 compare in unsigned order. -/
theorem boundary_80_lt_81 : strncmp [0x80] [0x81] 1 = .lt := by decide

/-- The highest byte 0xFF compares greater than 0x80. -/
theorem boundary_ff_gt_80 : strncmp [0xFF] [0x80] 1 = .gt := by decide

/-- A low unsigned byte 0x01 is less than the signed-marker byte 0x80. -/
theorem low_byte_below_signed_marker : strncmp [0x01] [0x80] 1 = .lt := by decide

end BpftimeFormal.StrncmpContract
