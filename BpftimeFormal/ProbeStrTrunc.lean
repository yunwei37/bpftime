/-
  BpftimeFormal.ProbeStrTrunc - bpf_probe_read_str truncation and forced
  NUL-termination contract.

  Source audit: results/probe-read-contract-audit.md (negative; default
  ENABLE_PROBE_READ_CHECK ON path, test_probe.cpp pins truncation to "te",
  bufsz=0 early return, EFAULT full clear). The str helper copies a
  NUL-terminated string, never writes more than bufsz-1 payload bytes, always
  places a NUL at the end of what it wrote, and reports a length that includes
  the terminator and never exceeds bufsz.

  Distinct from the fault-zeroing modules (ProbeReadContract, TraceProbeZero),
  which cover a bad read; here the axis is capacity/truncation on a successful
  read. We model the source as a byte list, take its string prefix (up to the
  first NUL or the capacity, whichever comes first), and prove the output is
  always NUL-terminated, bounded by capacity, truncated when the source is too
  long, and a no-deref empty result at capacity zero. Page-boundary chunking
  and process_vm_readv behavior stay in the executable/test gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ProbeStrTrunc

/-! ### the string prefix actually copied (first NUL or capacity) -/

/-- The payload bytes copied before the helper's own terminator: at most
    `cap - 1` bytes, stopping early if the source already contains a NUL. -/
def strPayload (cap : Nat) (src : List Nat) : List Nat :=
  List.take (cap - 1) (List.takeWhile (· ≠ 0) src)

/-- The full destination the helper writes: payload followed by one NUL. -/
def strResult (cap : Nat) (src : List Nat) : List Nat :=
  if cap = 0 then [] else strPayload cap src ++ [0]

/-- The reported length counts every written byte including the terminator. -/
def strLength (cap : Nat) (src : List Nat) : Nat :=
  (strResult cap src).length

/-! ### capacity zero is a no-deref early return -/

/-- At capacity zero the helper writes nothing and reports length zero, so the
    source is never dereferenced regardless of its contents. -/
theorem zero_capacity_empty (src : List Nat) :
    strResult 0 src = [] := by
  unfold strResult
  simp

/-- The reported length at capacity zero is zero for every source. -/
theorem zero_capacity_length_zero (src : List Nat) :
    strLength 0 src = 0 := by
  unfold strLength
  rw [zero_capacity_empty src]
  rfl

/-! ### the result is always NUL-terminated and bounded -/

/-- For a positive capacity the last written byte is always NUL, even when the
    source had no NUL and was truncated. -/
theorem positive_capacity_nul_terminated (cap : Nat) (src : List Nat)
    (hpos : 0 < cap) :
    (strResult cap src).getLast? = some 0 := by
  unfold strResult
  split
  · omega
  · simp [List.getLast?_append]

/-- The payload never exceeds cap - 1 bytes. -/
theorem payload_within_capacity_minus_one (cap : Nat) (src : List Nat) :
    (strPayload cap src).length ≤ cap - 1 := by
  unfold strPayload
  exact List.length_take_le _ _

/-- The total written length (payload + NUL) never exceeds the capacity. -/
theorem result_length_bounded (cap : Nat) (srcList : List Nat) :
    strLength cap srcList ≤ cap := by
  unfold strLength strResult
  split
  · simp
  · have hp := payload_within_capacity_minus_one cap srcList
    simp [List.length_append]
    omega

/-- A positive-capacity result is the payload followed by exactly one NUL. -/
theorem single_terminator_after_payload (cap : Nat) (src : List Nat)
    (hpos : 0 < cap) :
    strResult cap src = strPayload cap src ++ [0] := by
  unfold strResult
  split
  · omega
  · rfl

/-! ### truncation when the source is longer than the capacity -/

/-- If the source string is longer than cap - 1, the helper keeps only the
    first cap - 1 payload bytes: truncation, no overflow. -/
theorem long_source_is_truncated (cap : Nat) (src : List Nat)
    (_hpos : 0 < cap)
    (_hlong : cap - 1 < (List.takeWhile (· ≠ 0) src).length) :
    strPayload cap src = List.take (cap - 1) (List.takeWhile (· ≠ 0) src) := by
  rfl

/-- A short source whose NUL appears before the capacity is copied in full and
    still gains the helper's terminator. -/
theorem short_source_copied_then_terminated (cap : Nat) (src : List Nat)
    (_hpos : 0 < cap)
    (hshort : (List.takeWhile (· ≠ 0) src).length ≤ cap - 1) :
    (strPayload cap src).length = (List.takeWhile (· ≠ 0) src).length := by
  unfold strPayload
  rw [List.take_of_length_le hshort]

/-! ### concrete decide locks -/

/-- cap=3 on a long source yields two payload bytes plus NUL: "te\0". -/
theorem concrete_truncation_te_nul :
    strResult 3 [116, 101, 115, 116] = [116, 101, 0] := by decide

/-- cap=1 leaves room only for the terminator. -/
theorem concrete_cap_one_only_nul :
    strResult 1 [116, 101] = [0] := by decide

/-- A NUL inside the source stops the copy before capacity is reached. -/
theorem concrete_embedded_nul_stops_copy :
    strResult 8 [97, 0, 98] = [97, 0] := by decide

/-- Capacity zero writes nothing even for a non-empty source. -/
theorem concrete_zero_capacity_no_write :
    strResult 0 [97, 98] = [] := by decide

end BpftimeFormal.ProbeStrTrunc
