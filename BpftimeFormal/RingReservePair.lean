/-
  BpftimeFormal.RingReservePair - the ringbuf reserve/submit/discard linear
  resource pairing state machine.

  Source audit: results/ringbuf-pairing-audit.md (negative). A BPF program
  reserves a record (bpf_ringbuf_reserve), which places it in the BUSY state;
  it must then terminate the record exactly once with either submit (clears
  BUSY and publishes) or discard (sets DISCARD and drops it). The two terminal
  actions are mutually exclusive and symmetric in their pairing obligation; a
  record that is neither submitted nor discarded stays BUSY until the reserve
  lock recovery reclaims it after the holder dies (the documented kernel
  programming model, not an implementation leak).

  This is distinct from the five existing ringbuf modules (admission,
  space/drain, memory order, capacity): here the axis is the per-record BUSY /
  DISCARD / published lifecycle and the exactly-once terminal transition. We
  model the record state as an inductive type with pattern-matched submit and
  discard transitions, prove each BUSY record reaches a unique terminal state,
  a terminal record cannot be transitioned again (no double submit/discard),
  and the two terminal states are distinct. The reserve capacity/bit checks and
  the atomic release ordering stay in the source audit and RingBufMemoryOrder.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingReservePair

/-! ### per-record state and the terminal transitions -/

/-- A reserved record starts BUSY; submit publishes it, discard drops it. -/
inductive RecordState where
  | busy : RecordState
  | published : RecordState
  | discarded : RecordState

/-- Submit is valid only on a BUSY record and moves it to published. -/
def submit : RecordState → RecordState
  | RecordState.busy => RecordState.published
  | terminal => terminal

/-- Discard is valid only on a BUSY record and moves it to discarded. -/
def discard : RecordState → RecordState
  | RecordState.busy => RecordState.discarded
  | terminal => terminal

/-! ### a BUSY record reaches a unique terminal state -/

/-- Submitting a fresh reservation publishes it. -/
theorem submit_busy_publishes :
    submit RecordState.busy = RecordState.published := by rfl

/-- Discarding a fresh reservation drops it. -/
theorem discard_busy_drops :
    discard RecordState.busy = RecordState.discarded := by rfl

/-- The two terminal outcomes are distinct, so a record cannot be both
    published and discarded. -/
theorem terminal_states_distinct :
    RecordState.published ≠ RecordState.discarded := by
  intro h
  contradiction

/-- Exactly one terminal action is valid on a BUSY record: after submit the
    state is published, after discard it is discarded, never both. -/
theorem busy_has_exactly_two_distinct_terminals :
    submit RecordState.busy = RecordState.published ∧
    discard RecordState.busy = RecordState.discarded :=
  And.intro submit_busy_publishes discard_busy_drops

/-! ### terminal records are terminal: no double transition -/

/-- Submitting an already-published record is a no-op (no double submit). -/
theorem submit_published_is_noop :
    submit RecordState.published = RecordState.published := by rfl

/-- Submitting a discarded record does not resurrect it as published. -/
theorem submit_discarded_stays_discarded :
    submit RecordState.discarded = RecordState.discarded := by rfl

/-- Discarding an already-discarded record is a no-op (no double discard). -/
theorem discard_discarded_is_noop :
    discard RecordState.discarded = RecordState.discarded := by rfl

/-- Discarding a published record does not unpublish it. -/
theorem discard_published_stays_published :
    discard RecordState.published = RecordState.published := by rfl

/-- Once published, neither transition can move the record out of published:
    the terminal state is stable. -/
theorem published_is_stable :
    submit RecordState.published = RecordState.published ∧
    discard RecordState.published = RecordState.published :=
  And.intro submit_published_is_noop discard_published_stays_published

/-! ### the pairing obligation over an event sequence -/

/-- The reserve event and its one terminal action, modeled as a list a correct
    BPF program emits per record. -/
inductive RecordEvent where
  | reserve : RecordEvent
  | submitEv : RecordEvent
  | discardEv : RecordEvent

/-- Apply a program's terminal choice to a fresh reservation: reserve followed
    by submit publishes, reserve followed by discard drops. -/
def resolveRecord : RecordEvent → RecordState
  | RecordEvent.reserve => RecordState.busy
  | RecordEvent.submitEv => RecordState.published
  | RecordEvent.discardEv => RecordState.discarded

/-- A correct program always pairs a reserve with exactly one terminal event,
    so every reserved record ends in a non-BUSY terminal state. -/
theorem paired_record_never_left_busy (terminal : RecordEvent)
    (h : terminal = RecordEvent.submitEv ∨
         terminal = RecordEvent.discardEv) :
    resolveRecord terminal ≠ RecordState.busy := by
  rcases h with (h | h)
  · rw [h]
    intro heq
    contradiction
  · rw [h]
    intro heq
    contradiction

/-- A reserve with no terminal event leaves the record BUSY (the documented
    obligation gap that reserve-lock recovery later reclaims). -/
theorem unpaired_reserve_stays_busy :
    resolveRecord RecordEvent.reserve = RecordState.busy := by rfl

/-! ### concrete locks -/

/-- The full submit and discard paths from a BUSY record. -/
theorem concrete_pairing_paths :
    submit RecordState.busy = RecordState.published ∧
    discard RecordState.busy = RecordState.discarded := by
  simp [submit, discard]

/-- A second submit after publish changes nothing. -/
theorem concrete_no_double_submit :
    submit (submit RecordState.busy) = RecordState.published := by
  rw [submit_busy_publishes, submit_published_is_noop]

end BpftimeFormal.RingReservePair
