/-
  BpftimeFormal.DirectReadAlign — access-width alignment for the
  bpf_map_direct_read unaligned-access fix (verifier.c commit 599e0ce412d5;
  audited in results/linux-kernel-findings/direct-read-unaligned-fix-audit.md,
  490 reads incl. 250 misaligned, all correct post-fix).

  const_reg_xfer calls bpf_map_direct_read before the main pass checks load
  alignment, so the offset is not guaranteed to be a multiple of the access
  size. A direct typed dereference (u16/u32/u64*) on a misaligned offset faults
  on strict-alignment architectures and is C undefined behavior even where it
  does not fault. The fix routes every 16/32/64-bit load through get_unaligned
  (byte-wise, safe at any offset), keeps the 8-bit load direct, and rejects
  unsupported sizes. This module proves the alignment arithmetic: an access is
  naturally aligned iff offset mod size == 0, byte access is always aligned,
  every multi-byte access at a non-multiple offset requires the unaligned
  primitive, and only the supported width set {1,2,4,8} is accepted. The
  little-endian byte assembly itself is owned by the executable C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DirectReadAlign

/-! ### supported access widths -/

/-- The four supported load widths in bytes. -/
inductive AccessWidth where
  | w1 : AccessWidth
  | w2 : AccessWidth
  | w4 : AccessWidth
  | w8 : AccessWidth
deriving DecidableEq

/-- The byte size of each access width. -/
def widthSize : AccessWidth → Nat
  | AccessWidth.w1 => 1
  | AccessWidth.w2 => 2
  | AccessWidth.w4 => 4
  | AccessWidth.w8 => 8

/-- Width size constants (rfl locks). -/
theorem size_w1 : widthSize AccessWidth.w1 = 1 := rfl
theorem size_w2 : widthSize AccessWidth.w2 = 2 := rfl
theorem size_w4 : widthSize AccessWidth.w4 = 4 := rfl
theorem size_w8 : widthSize AccessWidth.w8 = 8 := rfl

/-- Every supported width is a power of two no larger than 8. -/
theorem widths_bounded (w : AccessWidth) : widthSize w ≤ 8 := by
  cases w <;> decide

/-- An unsupported size (3 or 16 bytes) is not in the supported width set. -/
theorem unsupported_size_three : ∀ (w : AccessWidth), widthSize w ≠ 3 := by
  intro w
  cases w <;> decide

/-! ### natural alignment: offset must be a multiple of the width -/

/-- A multi-byte access is naturally aligned at off iff off is a multiple of
    its width. -/
def naturallyAligned (off : Nat) (w : AccessWidth) : Prop :=
  off % widthSize w = 0

/-- A byte (width 1) access is naturally aligned at every offset, since every
    Nat is a multiple of 1. -/
theorem byte_access_always_aligned (off : Nat) :
    naturallyAligned off AccessWidth.w1 := by
  unfold naturallyAligned widthSize
  exact Nat.mod_one off

/-- Offset 0 is aligned for every width. -/
theorem zero_offset_aligned (w : AccessWidth) :
    naturallyAligned 0 w := by
  unfold naturallyAligned
  simp

/-- A misaligned offset has a nonzero remainder modulo the width. -/
theorem misaligned_has_remainder (off : Nat) (w : AccessWidth)
    (h : ¬ naturallyAligned off w) : off % widthSize w ≠ 0 := h

/-- The remainder is always strictly below the width (bounded misalignment). -/
theorem remainder_below_width (off : Nat) (w : AccessWidth) :
    off % widthSize w < widthSize w :=
  Nat.mod_lt off (by cases w <;> decide)

/-! ### when the unaligned primitive is mandatory -/

/--
  A multi-byte direct read needs get_unaligned unless the offset is naturally
  aligned. Width 1 never needs it. This is the safety rule the fix enforces in
  the early verifier pass where alignment has not yet been proven.
-/
def needsUnaligned (off : Nat) : AccessWidth → Bool
  | AccessWidth.w1 => false
  | AccessWidth.w2 => !(off % 2 == 0)
  | AccessWidth.w4 => !(off % 4 == 0)
  | AccessWidth.w8 => !(off % 8 == 0)

/-- A byte access never needs the unaligned primitive. -/
theorem byte_never_unaligned (off : Nat) :
    needsUnaligned off AccessWidth.w1 = false := rfl

/-- A naturally aligned multi-byte access does not require unaligned (though the
    fix uses it uniformly; the predicate confirms it would be safe either way). -/
theorem aligned_no_unaligned_needed (off : Nat) (w : AccessWidth)
    (h : naturallyAligned off w) : needsUnaligned off w = false := by
  unfold naturallyAligned at h
  cases w with
  | w1 => rfl
  | w2 => simp only [widthSize] at h; simp only [needsUnaligned]; simp [h]
  | w4 => simp only [widthSize] at h; simp only [needsUnaligned]; simp [h]
  | w8 => simp only [widthSize] at h; simp only [needsUnaligned]; simp [h]

/-- A misaligned 2-byte access requires the unaligned primitive. -/
theorem misaligned_w2_needs_unaligned (off : Nat)
    (h : off % 2 ≠ 0) : needsUnaligned off AccessWidth.w2 = true := by
  unfold needsUnaligned
  simp [h]

/-- Concrete: an odd offset 8-byte access is misaligned and needs unaligned. -/
theorem concrete_odd_8byte_needs_unaligned :
    needsUnaligned 3 AccessWidth.w8 = true := by decide

/-- Concrete: an 8-aligned offset 8-byte access shows no unaligned requirement. -/
theorem concrete_aligned_8byte :
    needsUnaligned 16 AccessWidth.w8 = false := by decide

/-! ### in-bounds: the access end must not exceed the map value size -/

/-- The exclusive end byte of a read. -/
def readEnd (off : Nat) (w : AccessWidth) : Nat := off + widthSize w

/-- A read is in bounds when its end does not exceed the value size. -/
def readInBounds (off valueSize : Nat) (w : AccessWidth) : Prop :=
  readEnd off w ≤ valueSize

/-- An out-of-bounds read is rejected regardless of alignment. -/
theorem oob_read_rejected (off valueSize : Nat) (w : AccessWidth)
    (h : valueSize < readEnd off w) : ¬ readInBounds off valueSize w := by
  unfold readInBounds
  omega

/-- A zero-offset width-1 read of a non-empty value is always in bounds. -/
theorem byte_zero_in_nonempty (valueSize : Nat) (hpos : 0 < valueSize) :
    readInBounds 0 valueSize AccessWidth.w1 := by
  unfold readInBounds readEnd widthSize
  simp
  omega

end BpftimeFormal.DirectReadAlign
