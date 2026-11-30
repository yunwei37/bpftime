/-
  BpftimeFormal.GetStackId — UNBOUNDED stack-depth clipping, storage bounds and
  tail-zeroing theorems for bpf_get_stackid / stack_trace_map
  (runtime/src/bpf_helper.cpp bpftime_get_stackid and
  runtime/src/bpf_map/userspace/stack_trace_map.*; audited in
  results/get-stackid-boundary-audit.md, negative conclusion).

  The walk source can return arbitrarily many frames, but every consumer clips
  to PERF_MAX_STACK_DEPTH = 127 before indexing a fixed array, the map storage
  clips the copied frame count to max_stack_entries = value_size/8, and the
  remaining output bytes are zeroed. The robust_shm trylock (-EBUSY, non-blocking)
  and the hash-collision EEXIST/REUSE policy are behavioural and stay in the
  audit/real tests; this module pins the pure-Nat clipping and bound arithmetic
  for arbitrary source lengths and buffer sizes.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.GetStackId

/-- PERF_MAX_STACK_DEPTH: the fixed frames[127] array capacity. -/
def PERF_MAX_STACK_DEPTH : Nat := 127

/-- The concrete kernel/bpftime stack depth constant. -/
theorem depth_constant : PERF_MAX_STACK_DEPTH = 127 := rfl

/-- Pointwise monotonicity of min over Nat. -/
theorem min_mono (a b c d : Nat) (hac : a ≤ c) (hbd : b ≤ d) :
    min a b ≤ min c d := by
  by_cases hcd : c ≤ d
  · rw [Nat.min_eq_left hcd]
    exact Nat.le_trans (Nat.min_le_left a b) hac
  · have hdc : d < c := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hdc)]
    exact Nat.le_trans (Nat.min_le_right a b) hbd

/-- A walk result is clipped to at most 127 frames before touching the array. -/
def clippedCount (rawLen : Nat) : Nat := min rawLen PERF_MAX_STACK_DEPTH

/-- The clipped count never exceeds the fixed array capacity. -/
theorem clipped_within_capacity (rawLen : Nat) :
    clippedCount rawLen ≤ PERF_MAX_STACK_DEPTH := Nat.min_le_right _ _

/-- The clipped count never exceeds what the walk actually produced. -/
theorem clipped_not_more_than_raw (rawLen : Nat) :
    clippedCount rawLen ≤ rawLen := Nat.min_le_left _ _

/-- A walk at or below the cap keeps every frame (no clipping loss). -/
theorem short_walk_unchanged (rawLen : Nat) (h : rawLen ≤ PERF_MAX_STACK_DEPTH) :
    clippedCount rawLen = rawLen := Nat.min_eq_left h

/-- An over-long walk is clipped exactly to the cap. -/
theorem long_walk_clipped (rawLen : Nat) (h : PERF_MAX_STACK_DEPTH ≤ rawLen) :
    clippedCount rawLen = PERF_MAX_STACK_DEPTH := Nat.min_eq_right h

/-- Clipping is monotone in the raw walk length. -/
theorem clipped_monotone (a b : Nat) (h : a ≤ b) :
    clippedCount a ≤ clippedCount b := by
  unfold clippedCount
  exact min_mono a PERF_MAX_STACK_DEPTH b PERF_MAX_STACK_DEPTH h (Nat.le_refl _)

/-- Every written index i < clippedCount is a valid fixed-array index (< 127). -/
theorem write_index_in_bounds (rawLen i : Nat) (hi : i < clippedCount rawLen) :
    i < PERF_MAX_STACK_DEPTH := by
  have hc : clippedCount rawLen ≤ PERF_MAX_STACK_DEPTH :=
    clipped_within_capacity rawLen
  exact Nat.lt_of_lt_of_le hi hc

/-- The largest written index is at most 126 even for an unbounded walk. -/
theorem max_write_index_bounded (rawLen : Nat) (hpos : 0 < clippedCount rawLen) :
    clippedCount rawLen - 1 < PERF_MAX_STACK_DEPTH := by
  have hc : clippedCount rawLen ≤ PERF_MAX_STACK_DEPTH :=
    clipped_within_capacity rawLen
  omega

/-! ### map storage: value_size/8 capacity and tail zeroing -/

/-- A map value size is valid only when it is a positive multiple of eight. -/
def validValueSize (valueSize : Nat) : Prop :=
  0 < valueSize ∧ valueSize % 8 = 0

/-- Number of frame slots the declared map value can hold. -/
def maxStackEntries (valueSize : Nat) : Nat := valueSize / 8

/-- For a valid value size the entry count times eight reproduces the size. -/
theorem entries_times_eight_is_size (valueSize : Nat) (hv : validValueSize valueSize) :
    maxStackEntries valueSize * 8 = valueSize := by
  unfold maxStackEntries validValueSize at *
  have hm : valueSize % 8 = 0 := hv.2
  omega

/-- The frame count actually copied into the map value. -/
def copiedFrames (storedFrames valueSize : Nat) : Nat :=
  min storedFrames (maxStackEntries valueSize)

/-- The copied frame count never exceeds the declared slot capacity. -/
theorem copied_within_entries (storedFrames valueSize : Nat) :
    copiedFrames storedFrames valueSize ≤ maxStackEntries valueSize :=
  Nat.min_le_right _ _

/-- The copied byte span never exceeds the map value size. -/
theorem copied_bytes_within_value (storedFrames valueSize : Nat)
    (hv : validValueSize valueSize) :
    copiedFrames storedFrames valueSize * 8 ≤ valueSize := by
  have hcap : copiedFrames storedFrames valueSize ≤ maxStackEntries valueSize :=
    copied_within_entries storedFrames valueSize
  have hmul : copiedFrames storedFrames valueSize * 8 ≤
      maxStackEntries valueSize * 8 := Nat.mul_le_mul_right 8 hcap
  rw [entries_times_eight_is_size valueSize hv] at hmul
  exact hmul

/-- Bytes that must be zeroed after the copied frames (short-stack tail clear). -/
def zeroTailBytes (storedFrames valueSize : Nat) : Nat :=
  valueSize - copiedFrames storedFrames valueSize * 8

/-- The zeroed tail is always non-negative-sized (no underflow). -/
theorem zero_tail_nonnegative (storedFrames valueSize : Nat)
    (hv : validValueSize valueSize) :
    0 ≤ zeroTailBytes storedFrames valueSize := Nat.zero_le _

/-- Copied bytes plus the zeroed tail exactly cover the whole value: no stale
    caller bytes remain and the two regions partition the buffer. -/
theorem copied_plus_tail_covers_value (storedFrames valueSize : Nat)
    (hv : validValueSize valueSize) :
    copiedFrames storedFrames valueSize * 8 +
      zeroTailBytes storedFrames valueSize = valueSize := by
  unfold zeroTailBytes
  have hle : copiedFrames storedFrames valueSize * 8 ≤ valueSize :=
    copied_bytes_within_value storedFrames valueSize hv
  omega

/-! ### frames_to_skip underflow guard -/

/-- A skip count at or above the frame count is clamped to zero (no OOB pointer). -/
def effectiveSkip (skip frameCount : Nat) : Nat :=
  if skip ≥ frameCount then 0 else skip

/-- A clamped skip is always strictly below the available frame count. -/
theorem effective_skip_below_count (skip frameCount : Nat)
    (hpos : 0 < frameCount) : effectiveSkip skip frameCount < frameCount := by
  unfold effectiveSkip
  by_cases h : skip ≥ frameCount
  · rw [if_pos h]
    exact hpos
  · rw [if_neg h]
    omega

/-- An out-of-range skip becomes zero rather than walking past the frames. -/
theorem oversized_skip_clamped_to_zero (skip frameCount : Nat)
    (h : skip ≥ frameCount) : effectiveSkip skip frameCount = 0 := by
  unfold effectiveSkip
  rw [if_pos h]

/-- A concrete cap check: the fixed array holds exactly the 127-depth frames. -/
theorem cap_127_array : clippedCount 1000 = 127 := by decide

end BpftimeFormal.GetStackId
