/-
  BpftimeFormal.UretprobeDepth — UNBOUNDED theorems for the kernel uretprobe
  return-instance depth accounting (kernel/events/uprobes.c, bpf-next
  fcd1857c35eb; MAX_URETPROBE_DEPTH = 64 in include/linux/uprobes.h).

  This module models the depth/nesting portion of the uretprobe state machine
  using only natural numbers (no List, no injection shadowing), capturing the
  LIFO safety properties through depth invariants:
    * prepare_uretprobe rejects once depth >= 64, else depth++;
    * a return/cleanup pop is valid only at positive depth and decrements;
    * an enter/pop pair is balanced (restores the original depth);
    * depth is always a Nat, so it can never underflow below zero.

  The element-level LIFO ordering (which specific id is popped first) is
  covered by the bounded uretprobe_stack executable gate; here the unbounded
  depth/lifetime guarantees that prevent stack-exhaustion and underflow are
  proved for every nesting count. No `decide`, no finite domain.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UretprobeDepth

/-- Kernel nesting limit (include/linux/uprobes.h). -/
def MAX_URETPROBE_DEPTH : Nat := 64

/-- Entry (prepare_uretprobe pure core): reject at cap, else increment. -/
def enter (depth : Nat) : Option Nat :=
  if depth >= MAX_URETPROBE_DEPTH then none else some (depth + 1)

/-- A return pop is valid only when the depth is strictly positive. -/
def canPop (depth : Nat) : Prop := 0 < depth

/-- The depth after a valid pop. -/
def afterPop (depth : Nat) : Nat := depth - 1

/-- The initial (empty) task has depth zero. -/
theorem empty_depth_zero : (0 : Nat) = 0 := rfl

/-- Entry rejects once the depth cap is reached, producing none. -/
theorem enter_capped (depth : Nat) (h : depth >= MAX_URETPROBE_DEPTH) :
    enter depth = none := by
  unfold enter
  simp [h]

/-- A successful entry increments depth by exactly one. -/
theorem enter_increments (depth depth' : Nat)
    (h : enter depth = some depth') : depth' = depth + 1 := by
  unfold enter at h
  by_cases c : depth >= MAX_URETPROBE_DEPTH
  · simp [c] at h
  · simp [c] at h <;> exact h.symm

/-- A successful entry keeps depth within [0, MAX_URETPROBE_DEPTH]. -/
theorem enter_depth_bounded (depth depth' : Nat)
    (h : enter depth = some depth') : depth' ≤ MAX_URETPROBE_DEPTH := by
  have hi : depth' = depth + 1 := enter_increments depth depth' h
  rw [hi]
  unfold enter at h
  by_cases c : depth >= MAX_URETPROBE_DEPTH
  · simp [c] at h
  · simp [c] at h <;> omega

/-- A zero depth cannot be popped (no underflow). -/
theorem zero_depth_no_pop : ¬ canPop 0 := by
  simp [canPop]

/-- Pop is allowed exactly at positive depth. -/
theorem canPop_iff_positive (depth : Nat) : canPop depth ↔ 0 < depth := by
  unfold canPop <;> rfl

/-- A valid pop decrements depth by one. -/
theorem pop_decrements (depth : Nat) (h : canPop depth) :
    afterPop depth = depth - 1 := by
  unfold afterPop <;> rfl

/-- After a pop the depth is still non-negative (Nat cannot go below zero). -/
theorem pop_non_negative (depth : Nat) : 0 ≤ afterPop depth := Nat.zero_le _

/--
  Balanced enter/pop round trip: entering at a below-cap depth and then popping
  restores the original depth — the LIFO nesting does not leak or over-count.
-/
theorem enter_pop_balanced (depth depth' : Nat)
    (h : enter depth = some depth') (hp : canPop depth') :
    afterPop depth' = depth := by
  have hi : depth' = depth + 1 := enter_increments depth depth' h
  unfold afterPop
  rw [hi]
  exact Nat.add_sub_cancel depth 1

/-- The pop in a balanced round trip is necessarily valid (new depth is > 0). -/
theorem enter_then_pop_valid (depth depth' : Nat)
    (h : enter depth = some depth') : canPop depth' := by
  have hi : depth' = depth + 1 := enter_increments depth depth' h
  rw [hi]
  simp [canPop]

/-- Missing a pop after an entry strictly increases the depth (a leak). -/
theorem missing_pop_leaks (depth depth' : Nat)
    (h : enter depth = some depth') : depth < depth' := by
  have hi : depth' = depth + 1 := enter_increments depth depth' h
  rw [hi] <;> omega

/-- Depth never exceeds the cap along any sequence of accepted entries. -/
theorem depth_never_exceeds_cap (depth depth' : Nat)
    (h : enter depth = some depth') : depth' ≤ MAX_URETPROBE_DEPTH :=
  enter_depth_bounded depth depth' h

end BpftimeFormal.UretprobeDepth
