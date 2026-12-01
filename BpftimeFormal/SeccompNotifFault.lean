/-
  BpftimeFormal.SeccompNotifFault - the response-liveness contract of the
  seccomp USER_NOTIF worker with explicit faulty-transition witnesses.

  SeccompNotifier models the CORRECT recv/respond lifecycle and proves the
  exception fallback still produces a response. What it does not model are the
  two fault modes and how each breaks a different conjunct of the liveness
  contract. The parallel SeccompNotif.lean modelled this but never reached the
  branch; this is the pure Nat/List rebuild (no BitVec), with the traces proved
  by induction over arbitrary finite input lists.

  A worker iteration that dequeues a notification must answer it exactly once.
  The invariant Inv = (responses <= received) ∧ (pending = 0) captures no
  over-send and no abandoned (blocked) notification. Three transitions:

    * stepFixed: production; both the normal and received-guarded catch answer
      once, preserving Inv and the exact responses=received pairing for every
      finite trace;
    * stepBuggy: the catch drops its fallback, so a dequeued-then-throwing
      notification is never answered (liveness failure: pending > 0), while the
      over-send guard still holds;
    * stepAblated: the catch ignores the received guard and emits an extra
      response (over-send failure: responses > received), while nothing is
      left pending.

  The two faults land on disjoint conjuncts, witnessed by concrete
  counter-traces. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SeccompNotifFault

/-- Per-worker counters accumulated over an arbitrary number of iterations. -/
structure NotifState where
  received : Nat
  responses : Nat
  pending : Nat

/-- A worker starts having acquired and answered nothing. -/
def initState : NotifState := ⟨0, 0, 0⟩

/-- Answering clears one pending notification and counts one response. -/
def answerOnce (x : NotifState) : NotifState :=
  { x with responses := x.responses + 1, pending := x.pending - 1 }

/-- Acquiring bumps both the received count and the pending set. -/
def acquire (s : NotifState) : NotifState :=
  { s with received := s.received + 1, pending := s.pending + 1 }

/-- Production transition: an acquired notification is answered exactly once on
    either the normal or the received-guarded catch path. -/
def stepFixed (s : NotifState) (recv : Bool) : NotifState :=
  if !recv then s else answerOnce (acquire s)

/-- Fault: the catch swallows the exception without the fallback response. -/
def stepBuggy (s : NotifState) (recv threw : Bool) : NotifState :=
  if !recv then s
  else if !threw then answerOnce (acquire s)
  else acquire s

/-- Fault: the catch over-responds instead of honoring the received guard. -/
def stepAblated (s : NotifState) (recv threw : Bool) : NotifState :=
  if !recv then s
  else if !threw then answerOnce (acquire s)
  else { (acquire s) with responses := s.responses + 2, pending := s.pending }

/-- Liveness + no-over-send: nothing pending, responses bounded by received. -/
def Inv (s : NotifState) : Prop :=
  s.responses ≤ s.received ∧ s.pending = 0

/-- Exact one-to-one pairing of responses and received notifications. -/
def Balanced (s : NotifState) : Prop := s.responses = s.received

def Input := Bool × Bool

theorem init_invariant : Inv initState := by simp [Inv, initState]
theorem init_balanced : Balanced initState := by simp [Balanced, initState]

/-- One production step preserves the conjunctive invariant from any state. -/
theorem step_fixed_invariant (s : NotifState) (recv : Bool) (h : Inv s) :
    Inv (stepFixed s recv) := by
  cases recv
  · exact h
  · simp [Inv, stepFixed, answerOnce, acquire] at * <;> omega

/-- One production step keeps responses and received exactly in step. -/
theorem step_fixed_balanced (s : NotifState) (recv : Bool) (h : Balanced s) :
    Balanced (stepFixed s recv) := by
  cases recv
  · exact h
  · simp [Balanced, stepFixed, answerOnce, acquire] at * <;> omega

def runFixed (xs : List Input) : NotifState :=
  xs.foldl (fun st p => stepFixed st p.1) initState

theorem fold_fixed_inv (xs : List Input) (s : NotifState) (h : Inv s) :
    Inv (xs.foldl (fun st p => stepFixed st p.1) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons p xs ih =>
      simp only [List.foldl_cons]
      exact ih (stepFixed s p.1) (step_fixed_invariant s p.1 h)

theorem fold_fixed_bal (xs : List Input) (s : NotifState) (h : Balanced s) :
    Balanced (xs.foldl (fun st p => stepFixed st p.1) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons p xs ih =>
      simp only [List.foldl_cons]
      exact ih (stepFixed s p.1) (step_fixed_balanced s p.1 h)

/-- Unbounded liveness + no-over-send for every finite trace. -/
theorem run_fixed_invariant (xs : List Input) : Inv (runFixed xs) :=
  fold_fixed_inv xs initState init_invariant

/-- Unbounded exact pairing for every finite trace. -/
theorem run_fixed_balanced (xs : List Input) : Balanced (runFixed xs) :=
  fold_fixed_bal xs initState init_balanced

/-- No acquired notification is ever left without a response (no hang). -/
theorem fixed_no_abandoned (xs : List Input) : (runFixed xs).pending = 0 :=
  (run_fixed_invariant xs).2

/-- A response is never sent without an owning notification. -/
theorem fixed_no_over_response (xs : List Input) :
    (runFixed xs).responses ≤ (runFixed xs).received :=
  (run_fixed_invariant xs).1

def runBuggy (xs : List Input) : NotifState :=
  xs.foldl (fun st p => stepBuggy st p.1 p.2) initState
def runAblated (xs : List Input) : NotifState :=
  xs.foldl (fun st p => stepAblated st p.1 p.2) initState

/-! ### fault witnesses: a single acquired-then-throwing iteration -/

/-- Buggy path leaves one notification pending (the worker thread stays
    blocked): the liveness conjunct fails. -/
theorem buggy_trace_leaves_pending :
    (runBuggy [(true, true)]).pending = 1 := by decide

/-- But the buggy path never over-responds: the other conjunct still holds. -/
theorem buggy_keeps_over_send_guard :
    (runBuggy [(true, true)]).responses ≤ (runBuggy [(true, true)]).received := by decide

theorem buggy_violates_invariant : ¬ Inv (runBuggy [(true, true)]) := by
  intro h
  have hp : (runBuggy [(true, true)]).pending = 1 := by decide
  have hz : (runBuggy [(true, true)]).pending = 0 := h.2
  rw [hp] at hz
  simp at hz

/-- Ablated path answers twice for one notification: the over-send conjunct
    fails, while nothing is left pending (liveness still holds). -/
theorem ablated_trace_oversends :
    (runAblated [(true, true)]).responses = 2 ∧
    (runAblated [(true, true)]).received = 1 := by decide

theorem ablated_keeps_liveness : (runAblated [(true, true)]).pending = 0 := by decide

theorem ablated_violates_invariant : ¬ Inv (runAblated [(true, true)]) := by
  intro h
  have ho := ablated_trace_oversends
  have hle : (runAblated [(true, true)]).responses ≤
      (runAblated [(true, true)]).received := h.1
  rw [ho.1, ho.2] at hle
  simp at hle

end BpftimeFormal.SeccompNotifFault
