/-
  BpftimeFormal.DevMapAlign - the devmap map-value 8-byte alignment fix and the
  arm64 LDAR reachability split.

  Source audit:
  results/linux-kernel-findings/devmap-value-8byte-align-audit.md (negative,
  kernel commit 7846bd82a424 "bpf: Align devmap values to 8 bytes"). This is the
  third leg of the map-value 8-byte alignment series; MemAlign8/MemAlign32 cover
  the allocator header and the lpm_trie value with generic isAligned8/roundUp8
  primitives. This module is orthogonal: it synthesizes the devmap struct field
  layout (the idx field immediately followed by val), pins the concrete pre/post
  offsets, and models the load-acquire reachability distinction that the generic
  alignment modules do not address.

  In struct bpf_dtab_netdev the u32 idx is followed by val (struct
  bpf_devmap_val, two u32, naturally 4-aligned). Pre-fix val lands at offset 52
  (64-bit) / 28 (32-bit), only 4-aligned; the verifier nonetheless assumes every
  map value is 8-aligned and, on a 64-bit program, accepts a 64-bit load-acquire
  that the arm64 JIT lowers to LDAR, which faults (not fixed up -> hard crash) on
  a 4-aligned address without FEAT_LSE2. The __aligned(8) fix moves val to 56 /
  32. On 32-bit the verifier rejects the 64-bit load-acquire, so the arithmetic
  misalignment exists on both widths but the exploitable crash path is 64-bit
  only. The C layout model's offsetof/sizeof ground truth is reproduced here.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DevMapAlign

/-! ### pointer width, alignment and the struct layout synthesis -/

/-- The two kernel pointer widths in the audit. -/
inductive PtrWidth where
  | w32 : PtrWidth
  | w64 : PtrWidth

/-- Round x up to the next multiple of a (a positive). -/
def alignUp (x a : Nat) : Nat :=
  ((x + (a - 1)) / a) * a

/-- x is a-aligned exactly when it is a multiple of a. -/
def isAligned (x a : Nat) : Prop := x % a = 0

/-- The offset just past the pointer/hlist/rcu fields, where the u32 idx begins:
    48 on 64-bit, 24 on 32-bit (the audit's exact field-table ground truth). -/
def prefixOffset : PtrWidth → Nat
  | PtrWidth.w64 => 48
  | PtrWidth.w32 => 24

/-- The idx field is a 4-byte u32, so the first byte after it (where val would
    start with its natural alignment) is prefix + 4. -/
def afterIdx (w : PtrWidth) : Nat := prefixOffset w + 4

/-- Pre-fix val keeps its natural 4-byte alignment. -/
def valOffsetPre (w : PtrWidth) : Nat := alignUp (afterIdx w) 4

/-- Post-fix val is forced to 8-byte alignment by __aligned(8). -/
def valOffsetPost (w : PtrWidth) : Nat := alignUp (afterIdx w) 8

/-! ### concrete offset ground truth (matches the C offsetof model) -/

theorem pre_offsets :
    valOffsetPre PtrWidth.w64 = 52 ∧
    valOffsetPre PtrWidth.w32 = 28 := by
  simp [valOffsetPre, alignUp, afterIdx, prefixOffset]

theorem post_offsets :
    valOffsetPost PtrWidth.w64 = 56 ∧
    valOffsetPost PtrWidth.w32 = 32 := by
  simp [valOffsetPost, alignUp, afterIdx, prefixOffset]

/-- Pre-fix val is 4-aligned on both widths but never 8-aligned: the defect. -/
theorem pre_misaligned_never_8 :
    (52 % 4 = 0 ∧ 52 % 8 ≠ 0) ∧
    (28 % 4 = 0 ∧ 28 % 8 ≠ 0) := by decide

/-- Post-fix val is 8-aligned on both widths: the invariant restored. -/
theorem post_aligned_8 :
    (56 % 8 = 0) ∧ (32 % 8 = 0) := by decide

/-! ### struct size: the alignment requirement also drives the total size -/

/-- The val field occupies 8 bytes. -/
def valSize : Nat := 8

/-- The struct's overall alignment. On 64-bit the pointer fields force 8 with or
    without the fix; on 32-bit the natural maximum is 4 pre-fix and becomes 8
    once val is forced to 8. -/
def structAlign : PtrWidth → Bool → Nat
  | PtrWidth.w64, _ => 8
  | PtrWidth.w32, true => 8   -- post-fix
  | PtrWidth.w32, false => 4  -- pre-fix

/-- Total struct size: round the end of val up to the struct alignment. -/
def structSize (w : PtrWidth) (postFix : Bool) : Nat :=
  let valOff := if postFix then valOffsetPost w else valOffsetPre w
  alignUp (valOff + valSize) (structAlign w postFix)

/-- Ground truth sizes: 64-bit stays 64 either way; 32-bit grows 36 -> 40. -/
theorem struct_size_ground_truth :
    structSize PtrWidth.w64 false = 64 ∧
    structSize PtrWidth.w64 true = 64 ∧
    structSize PtrWidth.w32 false = 36 ∧
    structSize PtrWidth.w32 true = 40 := by
  simp [structSize, structAlign, valOffsetPre, valOffsetPost,
        alignUp, afterIdx, prefixOffset, valSize]

/-! ### the LDAR alignment requirement and the verifier reachability split -/

/-- An 8-byte load-acquire (arm64 LDAR) requires an 8-aligned address; on a
    4-aligned address it raises an alignment exception that is not fixed up. -/
def ldarFaults (addr : Nat) : Bool :=
  !(addr % 8 = 0)

/-- Whether the verifier accepts a 64-bit load-acquire on a map value for this
    width: yes on 64-bit, rejected on 32-bit. -/
def verifierEmitsLoadAcquire : PtrWidth → Bool
  | PtrWidth.w64 => true
  | PtrWidth.w32 => false

/-- The hard-crash path is reachable only when the verifier emits the load-acquire
    AND the target address is not 8-aligned. -/
def crashReachable (w : PtrWidth) (postFix : Bool) : Bool :=
  let valOff := if postFix then valOffsetPost w else valOffsetPre w
  verifierEmitsLoadAcquire w && ldarFaults valOff

/-- Pre-fix on 64-bit: the LDAR reaches a 4-aligned val and faults - the real,
    reachable hard-crash defect. -/
theorem pre_fix_64bit_crash_reachable :
    crashReachable PtrWidth.w64 false = true := by
  simp [crashReachable, ldarFaults, valOffsetPre,
        alignUp, afterIdx, prefixOffset, verifierEmitsLoadAcquire]

/-- Pre-fix on 32-bit: the misalignment is present arithmetically, but the
    verifier rejects the 64-bit load-acquire so the crash path is not reachable. -/
theorem pre_fix_32bit_not_reachable :
    crashReachable PtrWidth.w32 false = false := by
  simp [crashReachable, ldarFaults, valOffsetPre,
        alignUp, afterIdx, prefixOffset, verifierEmitsLoadAcquire]

/-- Post-fix on either width the val address is 8-aligned, so LDAR cannot fault
    even where the verifier does emit it. -/
theorem post_fix_ldar_safe :
    crashReachable PtrWidth.w64 true = false ∧
    crashReachable PtrWidth.w32 true = false := by
  simp [crashReachable, ldarFaults, valOffsetPost,
        alignUp, afterIdx, prefixOffset, verifierEmitsLoadAcquire]

/-! ### the fix is the single control that closes the reachable crash -/

/-- For the 64-bit width where the instruction is emitted, the boolean crash
    condition tracks the fix state exactly: pre-fix reachable, post-fix safe. -/
theorem fix_toggles_64bit_crash :
    crashReachable PtrWidth.w64 false = true ∧
    crashReachable PtrWidth.w64 true = false := by
  simp [crashReachable, ldarFaults, valOffsetPre, valOffsetPost,
        alignUp, afterIdx, prefixOffset, verifierEmitsLoadAcquire]

/-- The 32-bit arithmetic defect (val not 8-aligned pre-fix) is independent of
    reachability: the offset is misaligned but no load-acquire is emitted. -/
theorem defect_vs_reachability_separated :
    (valOffsetPre PtrWidth.w32 % 8 ≠ 0) ∧
    verifierEmitsLoadAcquire PtrWidth.w32 = false := by
  simp [valOffsetPre, alignUp, afterIdx, prefixOffset,
        verifierEmitsLoadAcquire]

end BpftimeFormal.DevMapAlign
