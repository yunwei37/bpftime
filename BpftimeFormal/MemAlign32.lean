/-
  BpftimeFormal.MemAlign32 — 8-byte object header alignment for the BPF
  allocator 32-bit alignment-crash fix (kernel commits 41fb3a63e447 +
  6856b42055e0; audited in
  results/linux-kernel-findings/memalloc-32bit-align-fix-audit.md, pre-fix
  misaligned all 512 32-bit bases, post-fix zero violation).

  Each kmalloc object carries a header holding an llist_node / bpf_mem_cache
  pointer. On a 64-bit kernel the pointer-sized header is already 8 bytes, but
  on a 32-bit kernel it is only 4 bytes, so an 8-aligned kmalloc base plus a
  4-byte header left the payload at 4 mod 8; the verifier still emits BPF_DW
  atomics on the assumed-8-aligned object, faulting arm32 LDREXD/STREXD and
  triggering x86 split-lock. The fix defines the header size as the pointer
  size rounded up to 8, making it 8 on both widths. This module proves the
  alignment arithmetic: a rounded header keeps every payload offset 8-aligned
  regardless of pointer width, the 8-byte header still holds one pointer, and
  the lpm value offset round-up is 8-aligned. Concrete kmalloc addresses and
  the LDREXD machine fault are hardware/integration concerns in the C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemAlign32

/-! ### pointer width and the aligned header size -/

/-- Raw pointer size in bytes: 4 on 32-bit, 8 on 64-bit. -/
inductive PtrWidth where
  | w32 : PtrWidth
  | w64 : PtrWidth
deriving DecidableEq

/-- Raw pointer size for a width. -/
def rawPointerSize : PtrWidth → Nat
  | PtrWidth.w32 => 4
  | PtrWidth.w64 => 8

/-- Round a byte count up to an 8-byte boundary. -/
def roundUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8

/--
  The fixed header size after the fix: ALIGN(pointer_size, 8), which is 8 on
  both 32-bit and 64-bit. This is the single constant that removes the width
  dependence causing the crash.
-/
def alignedHeaderSize (w : PtrWidth) : Nat :=
  roundUp8 (rawPointerSize w)

/-- On 32-bit the raw pointer is 4 bytes but the aligned header is 8. -/
theorem w32_header_aligned_to_eight :
    alignedHeaderSize PtrWidth.w32 = 8 := by
  unfold alignedHeaderSize roundUp8 rawPointerSize
  decide

/-- On 64-bit the header is naturally 8 and stays 8. -/
theorem w64_header_is_eight :
    alignedHeaderSize PtrWidth.w64 = 8 := by
  unfold alignedHeaderSize roundUp8 rawPointerSize
  decide

/-- The header size is width-independent after the fix (both are 8). -/
theorem header_width_independent :
    alignedHeaderSize PtrWidth.w32 = alignedHeaderSize PtrWidth.w64 := by
  rw [w32_header_aligned_to_eight, w64_header_is_eight]

/-- The aligned header is an exact multiple of 8. -/
theorem header_multiple_of_8 (w : PtrWidth) :
    alignedHeaderSize w % 8 = 0 := by
  unfold alignedHeaderSize roundUp8
  rw [Nat.mul_mod] <;> simp

/-- The 8-byte header still has room for at least one pointer on either width. -/
theorem header_holds_a_pointer (w : PtrWidth) :
    rawPointerSize w ≤ alignedHeaderSize w := by
  cases w <;> simp [rawPointerSize, alignedHeaderSize, roundUp8] <;> omega

/-! ### payload offset is 8-aligned for every 8-aligned base -/

/-- The payload starts immediately after the aligned header. -/
def payloadOffset (base headerSize : Nat) : Nat := base + headerSize

/-- Adding an 8-multiple header to an 8-aligned base keeps the payload
    8-aligned. -/
theorem payload_stays_eight_aligned (base : Nat) (headerSize : Nat)
    (hbase : base % 8 = 0) (hhdr : headerSize % 8 = 0) :
    payloadOffset base headerSize % 8 = 0 := by
  unfold payloadOffset
  rw [Nat.add_mod, hbase, hhdr] <;> simp

/-- Concrete 32-bit crash case fixed: base 0x1000 (8-aligned) plus the aligned
    8-byte header lands on an 8-aligned payload, not 4 mod 8. -/
theorem concrete_w32_payload_aligned :
    payloadOffset 4096 (alignedHeaderSize PtrWidth.w32) % 8 = 0 := by
  rw [w32_header_aligned_to_eight]
  unfold payloadOffset
  decide

/-- The pre-fix 4-byte header on that same base would leave a 4-mod-8 payload
    (the misalignment the verifier atomics crashed on). -/
theorem prefix_four_byte_header_misaligns :
    payloadOffset 4096 4 % 8 = 4 := by
  unfold payloadOffset
  decide

/-! ### lpm trie value offset round-up (the companion fix) -/

/-- The lpm value offset is the data-field offset plus size, rounded to 8. -/
def lpmValueOffset (fieldOffset dataSize : Nat) : Nat :=
  roundUp8 (fieldOffset + dataSize)

/-- The lpm value offset is always 8-aligned for any field offset and size. -/
theorem lpm_value_offset_aligned (fieldOffset dataSize : Nat) :
    lpmValueOffset fieldOffset dataSize % 8 = 0 := by
  unfold lpmValueOffset roundUp8
  rw [Nat.mul_mod] <;> simp

/-- Rounding the value offset never shrinks it below the raw end of the data. -/
theorem lpm_offset_not_shrunk (fieldOffset dataSize : Nat) :
    fieldOffset + dataSize ≤ lpmValueOffset fieldOffset dataSize := by
  unfold lpmValueOffset roundUp8
  omega

/-- The rounded value offset adds at most seven bytes of padding. -/
theorem lpm_padding_under_eight (fieldOffset dataSize : Nat) :
    lpmValueOffset fieldOffset dataSize < fieldOffset + dataSize + 8 := by
  unfold lpmValueOffset roundUp8
  omega

end BpftimeFormal.MemAlign32
