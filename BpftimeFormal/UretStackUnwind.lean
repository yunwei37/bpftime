/-
  BpftimeFormal.UretStackUnwind - the trap-backend uretprobe return stack,
  LIFO discipline and longjmp / exception-unwind frame reclamation.

  Source audit: results/trap-uretprobe-audit.md (negative). handle_hit pushes a
  frame onto the bounded uret_stack (URET_STACK_DEPTH = 128) before redirecting
  the return address to the trampoline; handle_return pops and restores
  orig_ret. The distinct, non-depth mechanism is longjmp handling: instead of
  relying on every probed function returning normally, handle_return compares
  stack pointers and actively drops frames skipped by the unwind
  (`frame.sp + 8 < sp` => depth--), so a bypassed function cannot leave a stale
  return frame. Resource exhaustion only skips the probe and restores the
  original instruction rather than aborting.

  This complements UretprobeDepth (kernel depth accounting at limit 64): here
  the stack is a List of frame stack pointers (head = top), the limit is 128,
  and the modeled axis is bounded LIFO order plus the sp-threshold unwind. We
  prove the bounded push, LIFO pop, that after an unwind the surviving top
  frame is never a skipped one, that unwinding only shortens the stack, and
  that the unwind stops at the first non-skipped frame. The signal re-entry,
  SIGTRAP forwarding and detach lifetime machinery stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UretStackUnwind

/-! ### bounded stack, push and LIFO pop -/

/-- The trap-backend uret_stack frame limit. -/
def uretStackDepth : Nat := 128

/-- Push a frame (its sp) unless the stack is full; on exhaustion the push is
    skipped so the bound is kept. The list head is the top frame. -/
def pushFrame (stack : List Nat) (sp : Nat) : List Nat :=
  if stack.length < uretStackDepth then sp :: stack else stack

/-- Pop the top frame; an empty stack pop is a safe no-op. -/
def popFrame : List Nat → List Nat
  | [] => []
  | _ :: rest => rest

/-- The push never crosses the bounded depth. -/
theorem push_keeps_depth_bound (stack : List Nat) (sp : Nat)
    (hb : stack.length ≤ uretStackDepth) :
    (pushFrame stack sp).length ≤ uretStackDepth := by
  unfold pushFrame uretStackDepth
  split
  · rw [List.length_cons] <;> omega
  · exact hb

/-- When room remains, a push grows the stack by one and puts the frame on top. -/
theorem push_grows_when_room (stack : List Nat) (sp : Nat)
    (h : stack.length < uretStackDepth) :
    pushFrame stack sp = sp :: stack := by
  unfold pushFrame
  split
  · rfl
  · omega

/-- A full stack rejects the push and is unchanged. -/
theorem push_full_stack_unchanged (stack : List Nat) (sp : Nat)
    (h : uretStackDepth ≤ stack.length) :
    pushFrame stack sp = stack := by
  unfold pushFrame
  split
  · omega
  · rfl

/-- Pop removes exactly the most recently pushed frame (LIFO). -/
theorem pop_after_push_is_original (stack : List Nat) (sp : Nat)
    (h : stack.length < uretStackDepth) :
    popFrame (pushFrame stack sp) = stack := by
  rw [push_grows_when_room stack sp h]
  rfl

/-! ### longjmp unwind: discard frames skipped by the stack-pointer restore -/

/-- A frame is skipped by an unwind to `targetSp` when its sp+8 is below the
    target (the audit's `frame.sp + 8 < sp` condition). -/
def isSkipped (targetSp sp : Nat) : Prop := sp + 8 < targetSp

/-- Drop leading skipped frames, stopping at the first frame that is not
    skipped (kept together with everything below it). -/
def discardSkipped : Nat → List Nat → List Nat
  | _targetSp, [] => []
  | targetSp, sp :: rest =>
      if sp + 8 < targetSp then discardSkipped targetSp rest else sp :: rest

/-- After an unwind, either the stack is empty or its surviving top frame is
    above the skip threshold (a skipped frame can never be the return frame). -/
def topNotSkipped (targetSp : Nat) (stack : List Nat) : Prop :=
  match stack with
  | [] => True
  | sp :: _ => ¬ isSkipped targetSp sp

/-- Unwinding an empty stack yields the empty stack. -/
theorem discard_nil (targetSp : Nat) :
    discardSkipped targetSp [] = [] := by
  simp [discardSkipped]

/-- Soundness core: the surviving top after an unwind is never skipped. -/
theorem discard_top_not_skipped (targetSp : Nat) (stack : List Nat) :
    topNotSkipped targetSp (discardSkipped targetSp stack) := by
  induction stack with
  | nil =>
    rw [discard_nil]
    unfold topNotSkipped
    trivial
  | cons sp rest ih =>
    simp only [discardSkipped]
    split
    · exact ih
    · unfold topNotSkipped isSkipped <;> omega

/-- Unwinding only removes frames: the result is no longer than the input. -/
theorem discard_only_shortens (targetSp : Nat) (stack : List Nat) :
    (discardSkipped targetSp stack).length ≤ stack.length := by
  induction stack with
  | nil => simp [discardSkipped]
  | cons sp rest ih =>
    simp only [discardSkipped]
    split
    · exact Nat.le_trans ih (by simp)
    · simp

/-- A non-skipped top frame stops the unwind immediately (identity). -/
theorem discard_stops_at_first_kept (targetSp sp : Nat) (rest : List Nat)
    (h : ¬ sp + 8 < targetSp) :
    discardSkipped targetSp (sp :: rest) = sp :: rest := by
  simp only [discardSkipped]
  split
  · omega
  · rfl

/-- A skipped top frame is removed and the unwind continues below it. -/
theorem discard_removes_skipped_top (targetSp sp : Nat) (rest : List Nat)
    (h : sp + 8 < targetSp) :
    discardSkipped targetSp (sp :: rest) = discardSkipped targetSp rest := by
  simp only [discardSkipped]
  split
  · rfl
  · omega

/-! ### concrete locks -/

/-- A fresh push then pop on a non-full stack restores the stack (LIFO). -/
theorem concrete_push_pop_lifo :
    popFrame (pushFrame [5, 3] 7) = [5, 3] := by
  rw [push_grows_when_room [5, 3] 7 (by decide)]
  rfl

/-- Frames below the target are skipped until the safe return frame is found. -/
theorem concrete_unwind_drops_skipped :
    discardSkipped 25 [10, 20, 200] = [20, 200] := by
  simp [discardSkipped]

/-- When the top frame is already above the threshold nothing is discarded. -/
theorem concrete_unwind_identity_when_safe :
    discardSkipped 100 [95, 10] = [95, 10] := by simp [discardSkipped]

/-- Unwinding an empty stack is empty. -/
theorem concrete_unwind_empty :
    discardSkipped 100 [] = [] := by
  rfl

end BpftimeFormal.UretStackUnwind
