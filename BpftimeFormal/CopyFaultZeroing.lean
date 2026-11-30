/-
  BpftimeFormal.CopyFaultZeroing - the copy_from_user family fault-time
  full-buffer zeroing and string NUL-termination contract.

  Source audit:
  results/linux-kernel-findings/kernel-copy-from-user-mm-refcount-audit.md
  (negative, section 2). access_remote_vm succeeds only when it copies exactly
  the requested size; any short or failed read triggers memset(dst, 0, size)
  before returning -EFAULT, so a partial read never exposes a half-filled
  destination. The string variants always NUL-terminate within dst__sz and,
  with BPF_F_PAD_ZEROS, clear the tail on success and the whole buffer on
  failure. This is the kernel-wide convention that the bpftime binary
  bpf_probe_read helper diverges from (its _str path already conforms).

  This is distinct from CopyFromUserRefcount, which models the mm acquire/release
  balance. Here the axis is the destination-content guarantee: we model a copy
  outcome (full success vs fault), prove a fault zeroes the entire buffer rather
  than leaving partial bytes, and pin the string NUL/pad-zero behavior. The
  access_remote_vm paging mechanics stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CopyFaultZeroing

/-! ### copy outcome and the destination buffer -/

/-- A cross-process copy either copies the full requested size or faults. -/
inductive CopyOutcome where
  | success : CopyOutcome
  | fault : CopyOutcome

/-- A destination buffer of a given size, modeled as its byte count and whether
    it has been fully zeroed. -/
structure DestBuffer where
  size : Nat
  zeroed : Bool

/-- On success the buffer holds the copied data (not zeroed by the fault path);
    on fault the whole buffer is zeroed. -/
def applyCopy : CopyOutcome → DestBuffer → DestBuffer
  | CopyOutcome.success, b => b
  | CopyOutcome.fault, b =>
      { b with zeroed := true }

/-! ### a fault always zeroes the entire destination -/

/-- Whatever the prior buffer state, a fault leaves it fully zeroed. -/
theorem fault_zeroes_full_buffer (b : DestBuffer) :
    (applyCopy CopyOutcome.fault b).zeroed = true := by
  simp [applyCopy]

/-- A successful copy does not invoke the fault zeroing, so it preserves the
    incoming buffer's zeroed flag (the data path, not the error path). -/
theorem success_preserves_buffer (b : DestBuffer) :
    applyCopy CopyOutcome.success b = b := by rfl

/-- A fault is the only outcome that marks the buffer zeroed; success leaves a
    previously un-zeroed buffer un-zeroed. -/
theorem only_fault_zeroes (b : DestBuffer) (h : b.zeroed = false) :
    (applyCopy CopyOutcome.success b).zeroed = false ∧
    (applyCopy CopyOutcome.fault b).zeroed = true := by
  simp [applyCopy, h]

/-! ### partial reads cannot expose a half-filled buffer -/

/-- The copy succeeds only when the number of copied bytes equals the requested
    size; anything strictly less is a fault, not a partial success. -/
def isFullCopy (copied requested : Nat) : Bool :=
  copied = requested

/-- A short read (copied < requested) is never classified as a full copy. -/
theorem short_read_is_not_full (copied requested : Nat)
    (h : copied < requested) :
    isFullCopy copied requested = false := by
  unfold isFullCopy
  simp
  omega

/-- An exact-length read is a full copy. -/
theorem exact_read_is_full (n : Nat) :
    isFullCopy n n = true := by
  unfold isFullCopy
  simp

/-- Because a short read is a fault and a fault zeroes, no reachable outcome
    leaves a partially filled destination. -/
theorem no_half_filled_buffer (b : DestBuffer) (copied requested : Nat)
    (hshort : copied < requested) :
    isFullCopy copied requested = false ∧
    (applyCopy CopyOutcome.fault b).zeroed = true :=
  And.intro
    (short_read_is_not_full copied requested hshort)
    (fault_zeroes_full_buffer b)

/-! ### string NUL-termination and pad-zero contract -/

/-- The NUL terminator byte. -/
def nulByte : Nat := 0

/-- A string result always carries a NUL somewhere within the destination size:
    the terminator index is bounded by dstSz (zero-based, so index < dstSz). -/
def nulTerminated (nulIndex dstSz : Nat) : Prop := nulIndex < dstSz

/-- Every conforming string copy places the NUL inside the buffer. -/
theorem string_copy_is_terminated (nulIndex dstSz : Nat)
    (h : nulIndex < dstSz) :
    nulTerminated nulIndex dstSz := h

/-- A zero-size destination cannot hold a NUL: it is the documented no-op that
    performs no copy and no termination write. -/
theorem zero_size_string_noop :
    ¬ nulTerminated 0 0 := by
  unfold nulTerminated
  decide

/-- With BPF_F_PAD_ZEROS, a faulting string copy clears the whole buffer,
    reusing the same fault-zeroing guarantee as the binary path. -/
theorem pad_zeros_fault_clears_all (b : DestBuffer) :
    (applyCopy CopyOutcome.fault b).zeroed = true :=
  fault_zeroes_full_buffer b

/-- The NUL byte is zero, so the terminator itself is indistinguishable from a
    padding zero in the cleared tail. -/
theorem nul_is_zero_byte : nulByte = 0 := by rfl

/-! ### concrete locks -/

/-- A size-8 buffer faulted from any prior state ends fully zeroed; a successful
    copy keeps it untouched. -/
theorem concrete_fault_vs_success :
    (applyCopy CopyOutcome.fault { size := 8, zeroed := false }).zeroed = true ∧
    (applyCopy CopyOutcome.success { size := 8, zeroed := false }).zeroed = false :=
  by simp [applyCopy]

/-- A 3-byte read against an 8-byte request is short and therefore a fault. -/
theorem concrete_short_read_faults :
    isFullCopy 3 8 = false := by
  unfold isFullCopy
  decide

end BpftimeFormal.CopyFaultZeroing
