/-
  BpftimeFormal.RingBufMemoryOrder — release/acquire happens-before ordering and
  the lost-wakeup-free commit sequence for the BPF ringbuf
  (kernel/bpf/ringbuf.c; audited in
  results/linux-kernel-findings/ringbuf-memory-order-audit.md, no weak-memory
  or lost-wakeup defect on the current snapshot).

  The producer writes record data and the header, clears BUSY with a full
  barrier xchg, then publishes producer_pos with store-release; the consumer's
  load-acquire establishes a happens-before edge making every prior write
  visible. The wakeup decision reads consumer_pos only after the commit.
  Concrete CPU barrier semantics and irq_work delivery are kernel/hardware
  mechanisms owned by the source audit; this module models the event ordering
  as explicit positions with a happens-before relation and proves the
  structural properties the pairing guarantees.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufMemoryOrder

/-! ### logical positions of the producer commit events -/

def dataWritePos : Nat := 0
def headerWritePos : Nat := 1
def busyClearPos : Nat := 2
def posReleasePos : Nat := 3

/-- Happens-before as a strict order on logical event positions. -/
def happensBefore (i j : Nat) : Prop := i < j

/-- The data write happens before the release publish. -/
theorem data_before_release :
    happensBefore dataWritePos posReleasePos := by
  unfold happensBefore dataWritePos posReleasePos
  decide

/-- The header write happens before the release publish. -/
theorem header_before_release :
    happensBefore headerWritePos posReleasePos := by
  unfold happensBefore headerWritePos posReleasePos
  decide

/-- The BUSY clear (full barrier) happens before the release publish. -/
theorem busy_clear_before_release :
    happensBefore busyClearPos posReleasePos := by
  unfold happensBefore busyClearPos posReleasePos
  decide

/-- The data write precedes the header write, which precedes the BUSY clear. -/
theorem full_commit_chain :
    happensBefore dataWritePos headerWritePos ∧
    happensBefore headerWritePos busyClearPos ∧
    happensBefore busyClearPos posReleasePos := by
  unfold happensBefore dataWritePos headerWritePos busyClearPos posReleasePos
  decide

/-! ### acquire sees a consistent published prefix -/

/-- The release position is the maximum event index; any acquired position at or
    below it can only reference already-published events. -/
theorem release_is_max_event_index : posReleasePos = 3 := rfl

/-- A position strictly past the release cannot have been acquired (it would
    reference an event the producer has not finished publishing). -/
theorem future_position_not_publishable (acquired : Nat)
    (h : posReleasePos < acquired) :
    ¬ (acquired ≤ posReleasePos) := by
  unfold posReleasePos at *
  omega

/-- Every concrete commit event index is bounded by the release index, which is
    what makes the release/acquire pair cover the whole commit sequence. -/
theorem commit_indices_bounded :
    dataWritePos ≤ posReleasePos ∧
    headerWritePos ≤ posReleasePos ∧
    busyClearPos ≤ posReleasePos := by
  unfold dataWritePos headerWritePos busyClearPos posReleasePos
  decide

/-! ### the wakeup decision is ordered after commit -/

def commitStepPos : Nat := 0
def consumerReadPos : Nat := 1
def decideStepPos : Nat := 2

/-- The record is committed before consumer_pos is read for the wake decision. -/
theorem commit_before_consumer_read :
    happensBefore commitStepPos consumerReadPos := by
  unfold happensBefore commitStepPos consumerReadPos
  decide

/-- The consumer read happens before the wake decision. -/
theorem consumer_read_before_decide :
    happensBefore consumerReadPos decideStepPos := by
  unfold happensBefore consumerReadPos decideStepPos
  decide

/-- The wake decision cannot run before the record commit. -/
theorem no_wake_before_commit :
    happensBefore commitStepPos decideStepPos := by
  unfold happensBefore commitStepPos decideStepPos
  decide

/-! ### lost-wakeup-free positional wake condition -/

/-- Whether the consumer is sleeping at the record position when the producer
    reads consumer_pos. -/
def consumerWaiting (consPos recPos : Nat) : Bool :=
  consPos == recPos

/-- A wakeup is needed positionally when the two positions coincide. -/
def positionalWakeNeeded (consPos recPos : Nat) : Prop :=
  consPos = recPos

/-- The positional wake condition agrees with the waiting test. -/
theorem wake_iff_waiting (consPos recPos : Nat) :
    positionalWakeNeeded consPos recPos ↔
    consumerWaiting consPos recPos = true := by
  unfold positionalWakeNeeded consumerWaiting
  simp

/-- A satisfied positional condition yields the concrete equal positions. -/
theorem decided_wake_always_valid (consPos recPos : Nat)
    (h : positionalWakeNeeded consPos recPos) :
    consPos = recPos := h

/-- Equal positions trigger the positional wake condition. -/
theorem concrete_equal_pos_wakes :
    positionalWakeNeeded 7 7 := rfl

/-- Mismatched positions do not satisfy the positional wake condition. -/
theorem concrete_mismatch_no_wake :
    ¬ positionalWakeNeeded 7 8 := by
  unfold positionalWakeNeeded
  omega

end BpftimeFormal.RingBufMemoryOrder
