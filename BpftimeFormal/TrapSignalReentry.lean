/-
  BpftimeFormal.TrapSignalReentry - signal reentry, host-handler preservation
  and exception containment for the riscv64 trap_uprobe attach backend.

  Source audit: results/trap-uretprobe-audit.md (negative; section 1). The
  SIGTRAP handler is installed with SA_NODEFER, so a trap raised inside the
  callback re-enters the same handler: an in_handler flag together with
  claim_thread_slot makes a nested signal early-exit instead of being processed
  twice. The handler saves the previous SIGTRAP disposition and on teardown
  restores it only while the current disposition is still its own, so a host
  handler installed in the meantime is never clobbered; otherwise the callback
  forwards to the host handler. handle_hit wraps the user callback so a thrown
  exception is caught, counted and the handler returns normally instead of
  escaping through the signal frame. This is distinct from UretStackUnwind /
  UretprobeDepth (the bounded return-address stack and longjmp frame discard,
  audit section 2) and from the kernel uprobe_multi link modules. Pure
  state-machine facts; no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TrapSignalReentry

/-! ### the in_handler reentry gate -/

structure HandlerState where
  inHandler : Bool
  excCount : Nat
deriving DecidableEq

inductive EnterResult where
  | processed : EnterResult
  | reentrantSkip : EnterResult
deriving DecidableEq

/-- A signal enters only when no handler is active; a nested signal is skipped. -/
def tryEnter (s : HandlerState) : HandlerState × EnterResult :=
  if s.inHandler then
    (s, EnterResult.reentrantSkip)
  else
    ({ s with inHandler := true }, EnterResult.processed)

/-- Leaving the handler clears the flag so the next signal is processed. -/
def exitHandler (s : HandlerState) : HandlerState :=
  { s with inHandler := false }

theorem nested_signal_is_skipped (s : HandlerState)
    (h : s.inHandler = true) :
    (tryEnter s).2 = EnterResult.reentrantSkip := by
  simp [tryEnter, h]

theorem skipped_reentry_leaves_state_untouched (s : HandlerState)
    (h : s.inHandler = true) :
    (tryEnter s).1 = s := by
  simp [tryEnter, h]

theorem idle_signal_is_processed (s : HandlerState)
    (h : s.inHandler = false) :
    (tryEnter s).2 = EnterResult.processed := by
  simp [tryEnter, h]

theorem processed_entry_sets_flag (s : HandlerState)
    (h : s.inHandler = false) :
    (tryEnter s).1.inHandler = true := by
  simp [tryEnter, h]

theorem exit_clears_the_handler_flag (s : HandlerState)
    (h : s.inHandler = false) :
    exitHandler (tryEnter s).1 = { s with inHandler := false } := by
  simp [tryEnter, exitHandler, h]

/-- A complete enter/exit cycle returns the handler to idle without losing the
    accumulated exception count. -/
theorem full_cycle_returns_to_idle (s : HandlerState)
    (h : s.inHandler = false) :
    (exitHandler (tryEnter s).1).inHandler = false ∧
    (exitHandler (tryEnter s).1).excCount = s.excCount := by
  simp [tryEnter, exitHandler, h]

/-! ### host SIGTRAP disposition preservation -/

inductive HandlerOwner where
  | none : HandlerOwner
  | host : HandlerOwner
  | ours : HandlerOwner
deriving DecidableEq

/-- Teardown restores the previous disposition only if the current handler is
    still our own; a host handler that took over must not be overwritten. -/
def shouldRestore (current : HandlerOwner)
    (_previous : HandlerOwner) : Bool :=
  current == HandlerOwner.ours

theorem restore_runs_while_handler_is_ours (current previous : HandlerOwner)
    (h : current = HandlerOwner.ours) :
    shouldRestore current previous = true := by
  simp [shouldRestore, h]

theorem host_takeover_blocks_restore (previous : HandlerOwner) :
    shouldRestore HandlerOwner.host previous = false := by
  simp [shouldRestore]

theorem empty_disposition_blocks_restore (previous : HandlerOwner) :
    shouldRestore HandlerOwner.none previous = false := by
  simp [shouldRestore]

/-! ### exception containment inside the signal handler -/

inductive HitOutcome where
  | ok : HitOutcome
  | caughtException : HitOutcome
deriving DecidableEq

/-- handle_hit always returns: a throwing callback is caught and counted rather
    than escaping through the signal frame. -/
def handleHit (raises : Bool) (s : HandlerState) :
    HandlerState × HitOutcome :=
  if raises then
    ({ s with excCount := s.excCount + 1 }, HitOutcome.caughtException)
  else
    (s, HitOutcome.ok)

theorem thrown_exception_is_caught_and_counted (s : HandlerState) :
    (handleHit true s).2 = HitOutcome.caughtException ∧
    (handleHit true s).1.excCount = s.excCount + 1 := by
  simp [handleHit]

theorem normal_callback_is_ok (s : HandlerState) :
    (handleHit false s).2 = HitOutcome.ok := by
  simp [handleHit]

theorem exception_does_not_touch_reentry_flag (s : HandlerState)
    (raises : Bool) :
    (handleHit raises s).1.inHandler = s.inHandler := by
  cases raises <;> simp [handleHit]

/-! ### concrete locks -/

theorem concrete_reentry_locks :
    (tryEnter ⟨true, 0⟩).2 = EnterResult.reentrantSkip ∧
    (tryEnter ⟨false, 2⟩).2 = EnterResult.processed ∧
    (tryEnter ⟨false, 2⟩).1 = ⟨true, 2⟩ := by
  decide

theorem concrete_restore_locks :
    shouldRestore HandlerOwner.ours HandlerOwner.host = true ∧
    shouldRestore HandlerOwner.host HandlerOwner.ours = false := by
  decide

theorem concrete_exception_locks :
    handleHit true ⟨true, 4⟩ = (⟨true, 5⟩, HitOutcome.caughtException) ∧
    handleHit false ⟨false, 0⟩ = (⟨false, 0⟩, HitOutcome.ok) := by
  decide

end BpftimeFormal.TrapSignalReentry
