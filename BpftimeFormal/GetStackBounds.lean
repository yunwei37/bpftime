/-
  BpftimeFormal.GetStackBounds - bpf_get_stack skip-guard, min-clamped copy
  window and zero-fill bounds.

  Source audit: results/helper-bounds-audit-strncmp-csum-getstack-20261129.md
  (negative, with mechanized CBMC bounds). The helper validates flags and an
  8-multiple buffer size, then explicitly rejects frames_to_skip >
  frame_count with -EFAULT BEFORE evaluating frame_count - skip (without that
  guard the subtraction would wrap to a huge index); frames_to_copy =
  min(frame_count - skip, size / 8) keeps the source read inside
  stack_walk_data::frames[max_frames=127] and the destination write inside the
  caller buffer; the unused tail is zero-filled, and the no-frame case zeroes
  the whole buffer and returns 0.

  We take the already-computed word capacity as a parameter (the size/8
  alignment gate is the plain divisibility predicate below) and model the copy
  plan as an inductive result: fault when the skip guard fails (no copy), or ok
  carrying copyWords and zeroFillWords. We prove the ok window never exceeds
  either the available source frames or the destination capacity, stays inside
  frames[], exactly fills the caller buffer, and that the empty-stack case
  copies nothing and zero-fills everything. The stack walk stays in the
  executable/CBMC gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.GetStackBounds

/-! ### 8-byte buffer size alignment gate -/

/-- The destination buffer size must be a multiple of eight 64-bit words. -/
def validStackSize (size : Nat) : Prop := size % 8 = 0

/-- A non-multiple size is rejected before any frame work. -/
theorem non_multiple_size_rejected (size : Nat) (h : size % 8 ≠ 0) :
    ¬ validStackSize size := by
  unfold validStackSize
  exact h

/-- Zero is a valid (empty) buffer size. -/
theorem zero_stack_size_valid : validStackSize 0 := by
  unfold validStackSize
  decide

/-! ### copy plan: fault on a bad skip, otherwise a clamped ok -/

/-- The result of planning a bounded stack copy. -/
inductive StackCopyResult where
  | fault : StackCopyResult
  | ok (copyWords zeroFillWords : Nat) : StackCopyResult

/-- Plan the copy: a skip past the available frames faults; otherwise the copy
    is clamped to both the remaining source frames and the word capacity, and
    the rest of the buffer is zero-filled. -/
def planStackCopy (frameCount skip wordCap : Nat) : StackCopyResult :=
  if skip ≤ frameCount then
    let available := frameCount - skip
    let copyWords := Nat.min available wordCap
    StackCopyResult.ok copyWords (wordCap - copyWords)
  else
    StackCopyResult.fault

/-- Under a passing guard the plan unfolds to the explicit clamped ok value. -/
theorem plan_ok_when_guard (frameCount skip wordCap : Nat)
    (h : skip ≤ frameCount) :
    planStackCopy frameCount skip wordCap =
      StackCopyResult.ok (Nat.min (frameCount - skip) wordCap)
        (wordCap - Nat.min (frameCount - skip) wordCap) := by
  unfold planStackCopy
  split
  · rfl
  · omega

/-! ### the skip guard prevents the wrapping subtraction -/

/-- A skip beyond the available frames faults and produces no copy. -/
theorem skip_overflow_faults (frameCount skip wordCap : Nat)
    (h : frameCount < skip) :
    planStackCopy frameCount skip wordCap = StackCopyResult.fault := by
  unfold planStackCopy
  split
  · omega
  · rfl

/-- When the guard passes, the subtraction exactly recovers the remaining frame
    count with no wrap. -/
theorem guarded_subtraction_exact (frameCount skip : Nat) (h : skip ≤ frameCount) :
    skip + (frameCount - skip) = frameCount := by omega

/-! ### ok window is bounded on both source and destination sides -/

/-- An ok result's copy count never exceeds the destination word capacity. -/
theorem ok_copy_within_capacity (frameCount skip wordCap copyWords zf : Nat)
    (h : planStackCopy frameCount skip wordCap =
          StackCopyResult.ok copyWords zf) :
    copyWords ≤ wordCap := by
  by_cases hg : skip ≤ frameCount
  · rw [plan_ok_when_guard frameCount skip wordCap hg] at h
    injection h with hcw _hzf
    exact hcw ▸ Nat.min_le_right _ _
  · have hf := skip_overflow_faults frameCount skip wordCap (by omega)
    rw [hf] at h
    contradiction

/-- An ok result's copy count never exceeds the available source frames. -/
theorem ok_copy_within_available (frameCount skip wordCap copyWords zf : Nat)
    (h : planStackCopy frameCount skip wordCap =
          StackCopyResult.ok copyWords zf) :
    copyWords ≤ frameCount - skip := by
  by_cases hg : skip ≤ frameCount
  · rw [plan_ok_when_guard frameCount skip wordCap hg] at h
    injection h with hcw _hzf
    exact hcw ▸ Nat.min_le_left _ _
  · have hf := skip_overflow_faults frameCount skip wordCap (by omega)
    rw [hf] at h
    contradiction

/-- The read window starting at `skip` stays inside the frame array. -/
theorem ok_read_window_in_bounds (frameCount skip wordCap copyWords zf : Nat)
    (h : planStackCopy frameCount skip wordCap =
          StackCopyResult.ok copyWords zf) :
    skip + copyWords ≤ frameCount := by
  have hg : skip ≤ frameCount := by
    by_cases hc : skip ≤ frameCount
    · exact hc
    · have hf := skip_overflow_faults frameCount skip wordCap (by omega)
      rw [hf] at h
      contradiction
  have hca := ok_copy_within_available frameCount skip wordCap copyWords zf h
  omega

/-! ### copied + zeroed exactly fills the caller buffer -/

/-- In an ok result the copied and zero-filled words sum to the capacity. -/
theorem ok_buffer_exactly_filled (frameCount skip wordCap copyWords zf : Nat)
    (h : planStackCopy frameCount skip wordCap =
          StackCopyResult.ok copyWords zf) :
    copyWords + zf = wordCap := by
  have hg : skip ≤ frameCount := by
    by_cases hc : skip ≤ frameCount
    · exact hc
    · have hf := skip_overflow_faults frameCount skip wordCap (by omega)
      rw [hf] at h
      contradiction
  rw [plan_ok_when_guard frameCount skip wordCap hg] at h
  injection h with hcw hzf
  have hcap : copyWords ≤ wordCap := hcw ▸ Nat.min_le_right _ _
  exact hzf ▸ by omega

/-! ### empty stack copies nothing and zero-fills the whole buffer -/

/-- With no frames and a zero skip, the plan copies zero words and zero-fills
    the entire capacity. -/
theorem empty_stack_zero_fills_all (wordCap : Nat) :
    planStackCopy 0 0 wordCap = StackCopyResult.ok 0 wordCap := by
  unfold planStackCopy
  split
  · dsimp
    have hz : Nat.min 0 wordCap = 0 := Nat.zero_min wordCap
    simp [hz]
  · omega

/-! ### concrete locks (constructor equations discharged by rfl, not decide) -/

/-- skip within range, capacity smaller than available: clamped to capacity. -/
theorem concrete_capacity_clamps :
    planStackCopy 10 2 4 = StackCopyResult.ok 4 0 := by
  unfold planStackCopy
  split
  · rfl
  · omega

/-- available frames smaller than capacity: clamped to available, tail zeroed. -/
theorem concrete_source_clamps :
    planStackCopy 5 2 8 = StackCopyResult.ok 3 5 := by
  unfold planStackCopy
  split
  · rfl
  · omega

/-- skip past frame count faults with no copy. -/
theorem concrete_skip_fault :
    planStackCopy 3 5 8 = StackCopyResult.fault := by
  unfold planStackCopy
  split
  · omega
  · rfl

/-- size 16 is 8-aligned while size 12 is not. -/
theorem concrete_size_alignment :
    validStackSize 16 ∧ ¬ validStackSize 12 := by
  unfold validStackSize
  decide

end BpftimeFormal.GetStackBounds
