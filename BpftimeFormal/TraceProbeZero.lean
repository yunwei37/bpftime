/-
  BpftimeFormal.TraceProbeZero - fault-zeroing contract for the tracing
  probe-read helpers (kernel/trace/bpf_trace.c bpf_probe_read_user/kernel and
  the _str variants; audited in
  results/linux-kernel-findings/kernel-bpf-trace-probe-zeroing-audit.md,
  negative, a second-subsystem witness of the probe-read zeroing contract).

  Every faulting probe read memsets the full destination buffer to zero so a
  BPF program that ignores the negative return code never observes stale
  garbage, and a zero size is an explicit no-op (ARG_MEM_SIZE_OR_ZERO). This
  module models the destination as a byte list and proves the zeroing
  contract structurally: a faulted read yields an all-zero buffer of exactly
  the requested size, a successful read preserves length, zero size produces
  the empty buffer (no-op), and a zeroed buffer contains no nonzero byte. The
  actual copy_from_user_nofault / strncpy mechanics and errno width handling
  are kernel/architecture concerns owned by the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TraceProbeZero

/-! ### byte buffer model -/

/-- A byte buffer is a list of bytes. -/
abbrev Buffer := List Nat

/-- The all-zero buffer of a given size. -/
def zeroBuffer (size : Nat) : Buffer := List.replicate size 0

/-- A probe read outcome: success keeps the supplied bytes, fault zeroes them. -/
inductive ProbeOutcome where
  | success : Buffer → ProbeOutcome
  | fault : ProbeOutcome
deriving DecidableEq

/--
  Resolve a probe read into its destination buffer. On fault the destination
  is the all-zero buffer of the requested size; on success the read bytes are
  kept.
-/
def probeDestination (size : Nat) : ProbeOutcome → Buffer
  | ProbeOutcome.success bytes => bytes
  | ProbeOutcome.fault => zeroBuffer size

/-! ### fault zeroing: full buffer, exact size, no garbage -/

/-- A faulted read produces the all-zero buffer of the requested size. -/
theorem fault_zeroes_full_buffer (size : Nat) :
    probeDestination size ProbeOutcome.fault = zeroBuffer size := rfl

/-- The zeroed destination has exactly the requested length (no over/under-write). -/
theorem zeroed_length_exact (size : Nat) :
    (zeroBuffer size).length = size := by
  unfold zeroBuffer
  rw [List.length_replicate]

/-- Every byte of a zeroed buffer is zero (no stale/garbage byte survives). -/
theorem zeroed_buffer_all_zero (size : Nat) :
    ∀ b : Nat, b ∈ zeroBuffer size → b = 0 := by
  intro b hb
  have hin : b ∈ List.replicate size 0 := hb
  exact (List.eq_of_mem_replicate hin)

/-- A zeroed buffer contains no nonzero byte. -/
theorem zeroed_has_no_nonzero (size : Nat) (b : Nat)
    (h : b ≠ 0) : ¬ (b ∈ zeroBuffer size) := by
  intro hb
  exact h (zeroed_buffer_all_zero size b hb)

/-! ### successful read preserves length -/

/-- A successful read returns exactly the bytes it produced. -/
theorem success_keeps_bytes (bytes : Buffer) (size : Nat) :
    probeDestination size (ProbeOutcome.success bytes) = bytes := rfl

/-- A successful read of a size-length buffer preserves that length. -/
theorem success_preserves_length (bytes : Buffer) (size : Nat)
    (h : bytes.length = size) :
    (probeDestination size (ProbeOutcome.success bytes)).length = size := by
  rw [success_keeps_bytes, h]

/-! ### zero size is an explicit no-op -/

/-- A zero-size zeroed buffer is the empty list. -/
theorem zero_size_empty : zeroBuffer 0 = [] := rfl

/-- A faulted zero-size read writes nothing (no-op). -/
theorem zero_size_fault_noop :
    probeDestination 0 ProbeOutcome.fault = [] := by
  rw [fault_zeroes_full_buffer, zero_size_empty]

/-- The empty zeroed buffer has length zero. -/
theorem empty_zero_length : (zeroBuffer 0).length = 0 := by
  rw [zero_size_empty]
  rfl

/-! ### concrete locks -/

/-- A faulted 4-byte read yields four zero bytes. -/
theorem concrete_fault_four_bytes :
    zeroBuffer 4 = [0, 0, 0, 0] := by decide

/-- A concrete nonzero byte 7 is absent from a zeroed buffer. -/
theorem concrete_no_garbage_byte :
    ¬ (7 ∈ zeroBuffer 4) := zeroed_has_no_nonzero 4 7 (by decide)

/-- A successful concrete buffer is returned unchanged. -/
theorem concrete_success_unchanged :
    probeDestination 3 (ProbeOutcome.success [1, 2, 3]) = [1, 2, 3] := rfl

end BpftimeFormal.TraceProbeZero
