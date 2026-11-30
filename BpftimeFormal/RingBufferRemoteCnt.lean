/-
  BpftimeFormal.RingBufferRemoteCnt - termination of the ftrace ring-buffer
  rb_check_pages self-check, driven by the per-cpu link-modification counter.

  Source audit:
  results/linux-kernel-findings/ringbuf-remote-cnt-infinite-loop-audit.md
  (negative; kernel 76a0a6d58318, kernel/trace/ring_buffer.c). This is the
  ftrace tracing ring buffer, a separate implementation from the BPF ringbuf
  (kernel/bpf/ringbuf.c) covered by the RingBuf* modules, and the property here
  is liveness/termination rather than reserve admission or memory ordering, so
  there is no overlap.

  rb_check_pages snapshots the head page and cnt under the reader lock, drops
  the lock, and on each re-lock compares the current cnt against the snapshot:
  if cnt changed the ring was relinked while the lock was dropped, so it restarts
  (goto again, at most three attempts) with a fresh in-ring head; if cnt is
  unchanged it walks tmp->next and finishes when it returns to the snapshot
  head. The remote reader-page swap relinks the ring and moves the old head out
  of the ring; pre-fix that link change missed cpu_buffer->cnt++, so the check
  never restarted and walked forever without meeting the now out-of-ring
  snapshot head (an infinite loop / soft lockup). The fix adds the missing
  cnt++, so the next re-lock observes the change and restarts with a valid head.

  We model the protocol as a structurally-recursive check over a bounded attempt
  budget (equational definition, so the old core's termination checker accepts
  it without a decreasing_by clause): the bookkeeping invariant "a link change
  bumps cnt exactly once" connects a swap to a restart, and a head that is still
  in the ring is what lets an unchanged-cnt walk terminate. Real soft-lockup
  scheduling and the full prev/next pointer surgery stay abstracted in the audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufferRemoteCnt

/-! ### the link-change bookkeeping invariant -/

/-- A remote swap relinks the ring: it moves the snapshot head out of the ring
    (oldHeadInRing becomes false) and brings a new head into the ring. -/
structure LinkEvent where
  swapped : Bool
  /-- Whether the implementation incremented cnt for this link change. -/
  bumped : Bool

/-- The T3 accounting invariant: a link modification is accompanied by exactly
    one cnt increment, so swap and bump agree. -/
def accounted (e : LinkEvent) : Bool :=
  e.swapped == e.bumped

/-- The fixed implementation always bumps cnt when it swaps. -/
def fixedEvent (swapped : Bool) : LinkEvent :=
  { swapped := swapped, bumped := swapped }

/-- The pre-fix implementation swaps without bumping cnt. -/
def buggyEvent (swapped : Bool) : LinkEvent :=
  { swapped := swapped, bumped := false }

/-- The fixed event is always correctly accounted. -/
theorem fixed_event_accounted (swapped : Bool) :
    accounted (fixedEvent swapped) = true := by
  simp [accounted, fixedEvent]

/-- A buggy swap is mis-accounted (the missing cnt++), while no-swap stays fine. -/
theorem buggy_swap_misaccounted :
    accounted (buggyEvent true) = false ∧
    accounted (buggyEvent false) = true := by
  simp [accounted, buggyEvent]

/-- Under correct accounting, a swap changes cnt, the signal the re-lock
    comparison watches for. -/
def cntChanged (e : LinkEvent) : Bool :=
  e.bumped

theorem fixed_swap_changes_cnt :
    cntChanged (fixedEvent true) = true := by
  simp [cntChanged, fixedEvent]

theorem buggy_swap_keeps_cnt :
    cntChanged (buggyEvent true) = false := by
  simp [cntChanged, buggyEvent]

/-! ### the bounded check protocol -/

/-- The outcome of one self-check run. -/
inductive CheckResult where
  | done : CheckResult
  | nonterm : CheckResult
deriving DecidableEq

/-- The self-check over a remaining restart budget. `changed` is whether cnt
    moved since the snapshot; `headInRing` is whether the snapshot head is still
    reachable. On a change it restarts once with a fresh in-ring head (budget
    decreases by one); with no change it finishes when the head is in the ring
    and is non-terminating when the head has left the ring. -/
def check : Nat → Bool → Bool → CheckResult
  | 0, headInRing, _ =>
      if headInRing then CheckResult.done else CheckResult.nonterm
  | n + 1, headInRing, changed =>
      if changed then
        check n true false
      else if headInRing then
        CheckResult.done
      else
        CheckResult.nonterm

/-! ### an unchanged-cnt walk terminates exactly when the head is in the ring -/

theorem inring_head_finishes (attemptsLeft : Nat) :
    check attemptsLeft true false = CheckResult.done := by
  induction attemptsLeft with
  | zero => rfl
  | succ n _ => simp [check]

theorem outring_head_nonterminates (attemptsLeft : Nat) :
    check attemptsLeft false false = CheckResult.nonterm := by
  induction attemptsLeft with
  | zero => rfl
  | succ n _ => simp [check]

/-! ### the fixed path restarts once and then finishes -/

/-- A correctly accounted swap is observed as a cnt change; with any positive
    restart budget the check restarts with a fresh in-ring head and finishes. -/
theorem fixed_swap_terminates (n : Nat) :
    check (n + 1) false (cntChanged (fixedEvent true)) = CheckResult.done := by
  rw [fixed_swap_changes_cnt]
  simp [check]
  exact inring_head_finishes n

/-- The concrete three-attempt budget from the source finishes for the fixed run. -/
theorem fixed_three_attempt_done :
    check 3 false (cntChanged (fixedEvent true)) = CheckResult.done := by
  rw [fixed_swap_changes_cnt]
  decide

/-! ### the buggy path never restarts and never terminates -/

/-- The mis-accounted swap leaves cnt unchanged and the snapshot head out of the
    ring, so no restart happens and the walk is non-terminating at every budget. -/
theorem buggy_swap_nonterminates (attemptsLeft : Nat) :
    check attemptsLeft false (cntChanged (buggyEvent true)) = CheckResult.nonterm := by
  rw [buggy_swap_keeps_cnt]
  exact outring_head_nonterminates attemptsLeft

/-! ### the fix is the single control separating termination from the lockup -/

/-- With at least one attempt of budget the fixed run finishes while the buggy
    run is non-terminating: the exact liveness contrast for one swap. -/
theorem fixed_done_buggy_nonterm (n : Nat) :
    check (n + 1) false (cntChanged (fixedEvent true)) = CheckResult.done ∧
    check (n + 1) false (cntChanged (buggyEvent true)) = CheckResult.nonterm :=
  And.intro
    (fixed_swap_terminates n)
    (buggy_swap_nonterminates (n + 1))

/-- For an out-of-ring snapshot head the two accountings give opposite verdicts
    whenever a restart budget remains. -/
theorem fix_toggles_termination (n : Nat) :
    check (n + 1) false (cntChanged (fixedEvent true)) ≠
    check (n + 1) false (cntChanged (buggyEvent true)) := by
  rw [fixed_swap_terminates n, buggy_swap_nonterminates (n + 1)]
  <;> decide

/-! ### concrete locks -/

/-- The three-attempt protocol: a clean no-concurrency baseline (in-ring head, no
    change) finishes directly, the fixed swap restarts and finishes, the buggy
    swap is non-terminating. -/
theorem concrete_three_attempt_protocol :
    check 3 true false = CheckResult.done ∧
    check 3 false (cntChanged (fixedEvent true)) = CheckResult.done ∧
    check 3 false (cntChanged (buggyEvent true)) = CheckResult.nonterm := by
  rw [fixed_swap_changes_cnt, buggy_swap_keeps_cnt]
  decide

end BpftimeFormal.RingBufferRemoteCnt
