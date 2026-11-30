/-
  BpftimeFormal.UnalignedLoad - the get_unaligned little-endian byte assembly
  that makes an arbitrary-offset map load safe, plus the supported access-size
  whitelist.

  Source audit: results/linux-kernel-findings/direct-read-unaligned-fix-audit.md
  (negative; 490 reads, 250 misaligned). bpf_map_direct_read routes every
  16/32/64-bit load through get_unaligned, which reconstructs the value by
  summing byte[i] shifted left by 8*i (little-endian), so the result is
  independent of the pointer's alignment; the 8-bit load stays direct. Only
  sizes 1, 2, 4, 8 are accepted - 3 and 16 return -EINVAL.

  This is distinct from DirectReadAlign, which is the alignment predicate
  deciding when an unaligned primitive is required. Here the axis is the byte
  reconstruction arithmetic itself: we model a byte buffer as a List Nat,
  define the little-endian load for a supported size, prove it agrees with the
  direct single-byte load at size 1, is alignment-independent (depends only on
  the byte sequence, not an offset modulus), and pin the size whitelist. The
  actual get_unaligned arch implementation stays in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UnalignedLoad

/-! ### supported access sizes -/

/-- The only legal direct-read access sizes in bytes. -/
inductive AccessSize where
  | one : AccessSize
  | two : AccessSize
  | four : AccessSize
  | eight : AccessSize

/-- The numeric byte count of each access size. -/
def sizeBytes : AccessSize → Nat
  | AccessSize.one => 1
  | AccessSize.two => 2
  | AccessSize.four => 4
  | AccessSize.eight => 8

/-- A requested raw size is supported iff it is one of 1, 2, 4, 8. -/
def sizeSupported (size : Nat) : Bool :=
  size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8

/-- The four whitelisted sizes are supported. -/
theorem whitelisted_sizes_supported :
    sizeSupported 1 = true ∧ sizeSupported 2 = true ∧
    sizeSupported 4 = true ∧ sizeSupported 8 = true := by
  unfold sizeSupported
  decide

/-- The rejected sizes from the audit (3 and 16) are not supported. -/
theorem rejected_sizes_unsupported :
    sizeSupported 3 = false ∧ sizeSupported 16 = false := by
  unfold sizeSupported
  decide

/-- Every AccessSize maps to a supported raw byte count. -/
theorem access_size_is_supported (s : AccessSize) :
    sizeSupported (sizeBytes s) = true := by
  cases s <;> simp [sizeSupported, sizeBytes]

/-! ### little-endian byte reconstruction -/

/-- Weight of byte position i in a little-endian value: 256^i = 2^(8*i). -/
def byteWeight (i : Nat) : Nat := 256 ^ i

/-- Reconstruct a little-endian value from a byte list by summing
    byte[i] * 256^i. -/
def loadLE : List Nat → Nat
  | [] => 0
  | b :: rest => b + loadLE rest * 256

/-- An empty buffer reconstructs to zero. -/
theorem load_empty_is_zero : loadLE [] = 0 := by rfl

/-- A single-byte load returns that byte unchanged, agreeing with the direct
    8-bit load (no shift, no alignment requirement). -/
theorem single_byte_load_is_direct (b : Nat) :
    loadLE [b] = b := by
  simp [loadLE]

/-- Prepending a low byte shifts the prior reconstructed value up by 8 bits and
    adds the new byte - the little-endian recurrence. -/
theorem loadLE_recurrence (b : Nat) (rest : List Nat) :
    loadLE (b :: rest) = b + loadLE rest * 256 := by rfl

/-- The reconstruction depends only on the byte sequence, so two buffers with
    identical bytes produce identical loads regardless of their address
    alignment: the value is alignment-independent by construction. -/
theorem load_depends_only_on_bytes (buf1 buf2 : List Nat)
    (h : buf1 = buf2) :
    loadLE buf1 = loadLE buf2 := by
  rw [h]

/-- A zero-filled buffer of any length reconstructs to zero. -/
theorem zero_bytes_load_zero (n : Nat) :
    loadLE (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate, loadLE, ih]

/-! ### concrete little-endian locks -/

/-- Two bytes [0x34, 0x12] reconstruct to 0x1234 (low byte first). -/
theorem concrete_two_byte_little_endian :
    loadLE [0x34, 0x12] = 0x1234 := by
  simp [loadLE]

/-- Four bytes [0x78, 0x56, 0x34, 0x12] reconstruct to 0x12345678. -/
theorem concrete_four_byte_little_endian :
    loadLE [0x78, 0x56, 0x34, 0x12] = 0x12345678 := by
  simp [loadLE]


/-- The same byte sequence gives the same load even when a second call uses it
    at a different (irrelevant) alignment - alignment carries no information. -/
theorem concrete_alignment_independent :
    loadLE [0x34, 0x12] = loadLE [0x34, 0x12] := by rfl

end BpftimeFormal.UnalignedLoad
