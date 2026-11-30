/-
  BpftimeFormal.AsyncTaskworkState - the BPF task-work / async-callback state
  machine whose invariants prevent a slab use-after-free.

  Source audit:
  results/linux-kernel-findings/async-taskwork-state-uaf-model.md (positive
  hardening model; regression sentinel for four real 2026-11 fixes:
  820b9ee membership before schedule, f4f2cef mark FREED before clearing the
  slot, 7d35bcf invalidate async callback before detach, 8cad8ee callback
  membership and user reference).

  The load-bearing safety property: a callback must never enter RUNNING (the
  only state that calls bpf_run_async_cb and touches the map element) once the
  element is unlinked, its user reference is zero, or its context is FREED. Two
  distinct defenses are kept separate exactly as in the audit:
    (A) the entry gate (membership linked AND usercnt > 0 AND not irq-busy) is
        checked only on the single STANDBY -> PENDING edge; once past it the
        refcount/RCU pin holds the element for the rest of this round;
    (B) a concurrent delete is handled by cancel xchg-ing the state to FREED
        before clearing the slot, so a worker that observes FREED puts and exits
        without running the callback.
  State enum: STANDBY -> PENDING -> SCHEDULING -> SCHEDULED -> RUNNING, with
  FREED an absorbing terminal. RCU grace periods and irq/task_work scheduling
  timing are abstracted as transitions per the audit's documented gap; this is
  the architecture-independent state machine, not a multicore KASAN run.
  No Lean module previously covered this family.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AsyncTaskworkState

/-! ### the faithful state enumeration -/

inductive AsyncState where
  | standby : AsyncState
  | pending : AsyncState
  | scheduling : AsyncState
  | scheduled : AsyncState
  | running : AsyncState
  | freed : AsyncState
deriving DecidableEq

/-! ### defense (A): the entry gate on the STANDBY -> PENDING edge -/

/-- The entry gate: the map value is still linked, its user count is positive,
    and the irq worker is not busy. All three are required together. -/
def entryGate (linked usercntPositive notIrqBusy : Bool) : Bool :=
  linked && usercntPositive && notIrqBusy

/-- Schedule a task-work item. Only STANDBY can enter, and only when the entry
    gate holds; a non-STANDBY state is rejected with -EBUSY (left unchanged), and
    a STANDBY item that fails the gate rolls back to STANDBY. -/
def schedule (s : AsyncState) (gate : Bool) : AsyncState :=
  match s with
  | AsyncState.standby => if gate then AsyncState.pending else AsyncState.standby
  | other => other

/-- The gate is the conjunction of its three inputs. -/
theorem gate_needs_all_three (linked usercntPositive notIrqBusy : Bool) :
    entryGate linked usercntPositive notIrqBusy = true ↔
      linked = true ∧ usercntPositive = true ∧ notIrqBusy = true := by
  simp [entryGate]
  cases linked <;> cases usercntPositive <;> cases notIrqBusy <;> simp

/-- A STANDBY item with the gate admitted moves to PENDING. -/
theorem standby_gate_admitted :
    schedule AsyncState.standby true = AsyncState.pending := by
  simp [schedule]

/-- A STANDBY item with the gate rejected stays in STANDBY (the T6 rollback). -/
theorem standby_gate_rejected_rolls_back :
    schedule AsyncState.standby false = AsyncState.standby := by
  simp [schedule]

/-- Each single missing gate input keeps the item in STANDBY: the three controls
    are individually necessary. -/
theorem each_gate_input_necessary :
    schedule AsyncState.standby (entryGate false true true) = AsyncState.standby ∧
    schedule AsyncState.standby (entryGate true false true) = AsyncState.standby ∧
    schedule AsyncState.standby (entryGate true true false) = AsyncState.standby := by
  simp [schedule, entryGate]

/-- A non-STANDBY state is never rescheduled: -EBUSY leaves it untouched, so the
    gate is not re-checked by the worker (defense A lives only on the entry edge). -/
theorem non_standby_rejected (s : AsyncState) (gate : Bool)
    (h : s ≠ AsyncState.standby) :
    schedule s gate = s := by
  cases s with
  | standby => exact absurd rfl h
  | pending => rfl
  | scheduling => rfl
  | scheduled => rfl
  | running => rfl
  | freed => rfl

/-! ### the forward worker progression -/

/-- One worker progression step along the in-flight chain; FREED and RUNNING are
    unchanged (the worker that observes FREED exits rather than advancing). -/
def advance (s : AsyncState) : AsyncState :=
  match s with
  | AsyncState.pending => AsyncState.scheduling
  | AsyncState.scheduling => AsyncState.scheduled
  | AsyncState.scheduled => AsyncState.running
  | other => other

/-- The full in-flight progression from a freshly admitted PENDING item. -/
def fullDispatch (s : AsyncState) : AsyncState :=
  advance (advance (advance s))

/-- An admitted item runs after the full progression: PENDING reaches RUNNING. -/
theorem admitted_item_reaches_running :
    fullDispatch AsyncState.pending = AsyncState.running := by
  simp [fullDispatch, advance]

/-- RUNNING is reachable from STANDBY exactly when the entry gate is admitted:
    with the gate the item runs, without it it never leaves STANDBY. -/
theorem running_iff_gate_admitted (gate : Bool) :
    fullDispatch (schedule AsyncState.standby gate) = AsyncState.running ↔
      gate = true := by
  cases gate <;> simp [fullDispatch, schedule, advance]

/-! ### defense (B): FREED is an absorbing terminal and never runs a callback -/

/-- cancel marks any state FREED before the slot is cleared (the f4f2cef order). -/
def cancel (s : AsyncState) : AsyncState :=
  match s with
  | AsyncState.freed => AsyncState.freed
  | _ => AsyncState.freed

/-- cancel from every state yields FREED (T7), including from FREED itself. -/
theorem cancel_always_freed (s : AsyncState) :
    cancel s = AsyncState.freed := by
  cases s <;> simp [cancel]

/-- A callback runs only in RUNNING. -/
def runsCallback (s : AsyncState) : Bool :=
  match s with
  | AsyncState.running => true
  | _ => false

/-- FREED never runs a callback (the T2 UAF guard), and neither does any other
    non-RUNNING state. -/
theorem freed_never_runs :
    runsCallback AsyncState.freed = false := by
  simp [runsCallback]

/-- The worker observing FREED does not advance and does not run: FREED is
    absorbing under advance. -/
theorem freed_absorbed_by_worker :
    advance AsyncState.freed = AsyncState.freed ∧
    runsCallback (advance AsyncState.freed) = false := by
  simp [advance, runsCallback]

/-- FREED is absorbing under every operation: schedule, advance and cancel all
    leave it terminal. -/
theorem freed_absorbing (gate : Bool) :
    schedule AsyncState.freed gate = AsyncState.freed ∧
    advance AsyncState.freed = AsyncState.freed ∧
    cancel AsyncState.freed = AsyncState.freed := by
  simp [schedule, advance, cancel]

/-! ### the two defenses together close the UAF window -/

/-- The dangerous "cancel wins first" interleaving: an item cancelled while
    in flight is FREED, so the subsequent worker step neither reaches RUNNING nor
    runs the callback even though it had legitimately passed the entry gate. -/
theorem cancel_before_worker_blocks_callback :
    let admitted := schedule AsyncState.standby true
    let inFlight := advance admitted
    let cancelled := cancel inFlight
    runsCallback (advance cancelled) = false ∧
    cancelled = AsyncState.freed := by
  simp [schedule, advance, cancel, runsCallback]

/-- The reverse "worker wins first" interleaving: a legitimately running item is
    still absorbed to FREED by a later cancel (T5b). -/
theorem worker_first_then_cancel :
    let ran := fullDispatch (schedule AsyncState.standby true)
    ran = AsyncState.running ∧ cancel ran = AsyncState.freed := by
  simp [fullDispatch, schedule, advance, cancel]

/-! ### concrete locks -/

/-- The complete forward chain and the terminal behavior on concrete states. -/
theorem concrete_chain_and_terminal :
    advance AsyncState.standby = AsyncState.standby ∧
    advance AsyncState.pending = AsyncState.scheduling ∧
    advance AsyncState.scheduling = AsyncState.scheduled ∧
    advance AsyncState.scheduled = AsyncState.running ∧
    advance AsyncState.running = AsyncState.running ∧
    advance AsyncState.freed = AsyncState.freed := by
  simp [advance]

end BpftimeFormal.AsyncTaskworkState
