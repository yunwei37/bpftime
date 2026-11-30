/-
  BpftimeFormal.RingBufWakeup - the producer-to-consumer wakeup decision made
  when a BPF ringbuf record is committed.

  Source audit:
  results/linux-kernel-findings/ringbuf-wakeup-contract-model.md (positive
  contract model of stable code, not a defect fix; kernel/bpf/ringbuf.c
  bpf_ringbuf_commit / bpf_ringbuf_notify). This is distinct from
  RingBufMemoryOrder, which covers the reserve-to-commit release/acquire happens-
  before chain; here the axis is the irq_work queue decision after commit.

  The verbatim predicate is
    if (flags & BPF_RB_FORCE_WAKEUP)            irq_work_queue();  -- unconditional
    else if (cons_pos == rec_pos && !(flags & BPF_RB_NO_WAKEUP))
                                                irq_work_queue();  -- consumer caught up
  with BPF_RB_NO_WAKEUP = 1<<0 and BPF_RB_FORCE_WAKEUP = 1<<1. The priority matters:
  FORCE must dominate NO_WAKEUP even when both bits are set (flags == 3). We model
  the boolean decision, prove the five contract invariants, and pin the buggy
  priority inversion (NO_WAKEUP overriding FORCE) that the mutation gate rejects.
  The irq_work callback and wait queue mechanics stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufWakeup

/-! ### flags, the caught-up condition and the wakeup predicate -/

/-- The two commit flags as independent booleans. -/
structure CommitFlags where
  forceWakeup : Bool
  noWakeup : Bool

/-- The consumer has caught the producer when the consumer position equals the
    recorded position. -/
def consumerCaughtUp (consPos recPos : Nat) : Bool :=
  consPos = recPos

/-- The wakeup decision: FORCE is unconditional and takes priority; otherwise a
    wake happens only when the consumer is caught up and NO_WAKEUP is not set. -/
def shouldWake (flags : CommitFlags) (consPos recPos : Nat) : Bool :=
  flags.forceWakeup ||
    (consumerCaughtUp consPos recPos && !flags.noWakeup)

/-! ### W1: FORCE wakes unconditionally and dominates NO_WAKEUP -/

/-- With FORCE set the decision is always to wake regardless of the other flag or
    the consumer position. -/
theorem force_always_wakes (noWakeup : Bool) (consPos recPos : Nat) :
    shouldWake { forceWakeup := true, noWakeup := noWakeup } consPos recPos = true := by
  simp [shouldWake]

/-- The key priority case: both bits set (flags == 3) still wakes, so NO_WAKEUP
    can never mask FORCE. -/
theorem force_dominates_no_wakeup (consPos recPos : Nat) :
    shouldWake { forceWakeup := true, noWakeup := true } consPos recPos = true :=
  force_always_wakes true consPos recPos

/-- FORCE wakes even when the consumer has not caught up. -/
theorem force_wakes_without_catchup :
    shouldWake { forceWakeup := true, noWakeup := false } 1 0 = true := by
  simp [shouldWake, consumerCaughtUp]

/-! ### W2: without FORCE, wake iff caught up and NO_WAKEUP clear -/

/-- In the non-FORCE case the predicate reduces exactly to the conjunction of
    the caught-up condition and the absence of NO_WAKEUP. -/
theorem non_force_wake_iff (noWakeup caughtUp : Bool) :
    shouldWake { forceWakeup := false, noWakeup := noWakeup }
      (if caughtUp then 5 else 1) 5 =
      (caughtUp && !noWakeup) := by
  cases noWakeup <;> cases caughtUp <;> simp [shouldWake, consumerCaughtUp]

/-- A caught-up consumer without NO_WAKEUP is woken in the non-FORCE case. -/
theorem caught_up_no_suppress_wakes :
    shouldWake { forceWakeup := false, noWakeup := false } 7 7 = true := by
  simp [shouldWake, consumerCaughtUp]

/-- A consumer that has not caught up is not woken in the non-FORCE case even
    without NO_WAKEUP. -/
theorem not_caught_up_silent :
    shouldWake { forceWakeup := false, noWakeup := false } 3 8 = false := by
  simp [shouldWake, consumerCaughtUp]

/-! ### W3: NO_WAKEUP suppresses the caught-up wake but never overrides FORCE -/

/-- With NO_WAKEUP set and no FORCE, a caught-up consumer stays silent. -/
theorem no_wakeup_suppresses_caught_up :
    shouldWake { forceWakeup := false, noWakeup := true } 9 9 = false := by
  simp [shouldWake, consumerCaughtUp]

/-- NO_WAKEUP is powerless against FORCE (the priority invariant). -/
theorem no_wakeup_never_overrides_force :
    shouldWake { forceWakeup := true, noWakeup := true } 2 9 = true :=
  force_always_wakes true 2 9

/-! ### W4: the decision is insensitive to discard -/

/-- A commit path carries a discard marker, but a discard only changes header
    bits and never enters the wakeup branch. The wakeup computed along a path
    that also knows the discard marker is therefore exactly the plain predicate,
    for either value of the marker. -/
def commitWake (flags : CommitFlags) (consPos recPos : Nat) (_discard : Bool) : Bool :=
  shouldWake flags consPos recPos

theorem discard_insensitive (flags : CommitFlags) (consPos recPos : Nat)
    (discardA discardB : Bool) :
    commitWake flags consPos recPos discardA =
      commitWake flags consPos recPos discardB := by
  simp [commitWake]

/-! ### W5: the irq_work queue count matches the decision exactly -/

/-- Exactly one irq_work is queued on a wake, zero otherwise. -/
def wakeCount (flags : CommitFlags) (consPos recPos : Nat) : Nat :=
  if shouldWake flags consPos recPos then 1 else 0

/-- The queue count is 1 precisely when the predicate says wake. -/
theorem wake_count_matches (flags : CommitFlags) (consPos recPos : Nat) :
    wakeCount flags consPos recPos = 1 ↔
      shouldWake flags consPos recPos = true := by
  simp [wakeCount]

/-- A silent commit queues no irq_work. -/
theorem silent_commit_queues_nothing :
    wakeCount { forceWakeup := false, noWakeup := true } 9 9 = 0 := by
  simp [wakeCount, no_wakeup_suppresses_caught_up]

/-! ### the buggy priority inversion is caught -/

/-- The mutated predicate from the mutation gate: NO_WAKEUP is checked first and
  wrongly overrides FORCE. -/
def buggyShouldWake (flags : CommitFlags) (consPos recPos : Nat) : Bool :=
  if flags.noWakeup then false
  else flags.forceWakeup || consumerCaughtUp consPos recPos

/-- Under the buggy predicate, both flags set fails to wake, contradicting the
    correct FORCE-dominant decision (the W1 mutation-gate failure). -/
theorem buggy_inversion_misses_force :
    buggyShouldWake { forceWakeup := true, noWakeup := true } 2 9 = false ∧
    shouldWake { forceWakeup := true, noWakeup := true } 2 9 = true := by
  simp [buggyShouldWake, shouldWake]
  <;> decide

/-! ### concrete full truth-table lock -/

/-- All four flag combinations on a caught-up consumer: only FORCE (with or
  without NO_WAKEUP) and the plain commit wake; NO_WAKEUP alone is silent. -/
theorem concrete_caught_up_table :
    shouldWake { forceWakeup := false, noWakeup := false } 4 4 = true ∧
    shouldWake { forceWakeup := false, noWakeup := true } 4 4 = false ∧
    shouldWake { forceWakeup := true, noWakeup := false } 4 4 = true ∧
    shouldWake { forceWakeup := true, noWakeup := true } 4 4 = true := by
  simp [shouldWake, consumerCaughtUp]
  <;> decide

end BpftimeFormal.RingBufWakeup
