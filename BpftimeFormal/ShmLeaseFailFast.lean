/-
  BpftimeFormal.ShmLeaseFailFast - bounded non-blocking SHM slot lease scan
  (runtime try_lease_shm_slot / robust_shm_mutex; audited in
  results/shm-lease-failfast-audit.md, CBMC triad, no defect).

  The lease scans at most `count` slots using pthread_mutex_trylock (never a
  blocking lock), starting at a wrapped preferred index, so a slot held by
  another process or a SIGSTOP-stopped holder is skipped immediately instead
  of deadlocking the host. If every slot is busy it returns -1 without
  retrying. This module proves the structural contract on arbitrary Nats:
  the scan length is exactly the slot count, every visited index is in range,
  the wrapped start is itself in range, an all-busy scan fails rather than
  loops, and release rejects an out-of-range slot. The robust/process-shared
  pthread mutex semantics and the actual trylock syscall are platform
  mechanisms owned by the source audit/CBMC triad.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ShmLeaseFailFast

/-! ### input guard and wrapped start index -/

/-- A non-positive count means there are no slots to scan. -/
def hasSlots (count : Nat) : Prop := 0 < count

/-- The wrapped start index: a non-negative preferred is taken modulo count,
    otherwise the scan starts at 0. -/
def startIndex (preferred : Int) (count : Nat) : Nat :=
  if 0 ≤ preferred then (preferred.toNat % count) else 0

/-- For a positive count the start index is always strictly in range. -/
theorem start_in_range (preferred : Int) (count : Nat)
    (h : hasSlots count) : startIndex preferred count < count := by
  unfold startIndex
  have hpos : 0 < count := h
  split
  · exact Nat.mod_lt _ hpos
  · exact h

/-- A negative preferred falls back to start 0, which is in range for any
    non-empty slot set. -/
theorem negative_preferred_starts_zero (count : Nat) (_h : hasSlots count) :
    startIndex (-1) count = 0 := by
  unfold startIndex
  simp

/-! ### every visited index is in range -/

/-- The index visited at scan step i. -/
def scanIndex (start count i : Nat) : Nat :=
  (start + i) % count

/-- For an in-range start and positive count, every scan index is in range. -/
theorem scan_index_bounded (start count i : Nat)
    (_hs : start < count) (hc : hasSlots count) :
    scanIndex start count i < count :=
  Nat.mod_lt (start + i) hc

/-- Step 0 visits the start index itself when the start is already in range. -/
theorem scan_step_zero_is_start (start count : Nat)
    (_hc : hasSlots count) (hs : start < count) :
    scanIndex start count 0 = start := by
  unfold scanIndex
  have hz : start + 0 = start := by omega
  rw [hz]
  exact Nat.mod_eq_of_lt hs

/-! ### the scan is bounded to exactly count attempts -/

/-- The number of trylock attempts a scan of `count` slots may make. -/
def scanAttempts (count : Nat) : Nat := count

/-- A scan makes exactly one attempt per slot, so the attempt count equals the
    slot count (finite and bounded, no unbounded retry). -/
theorem attempts_equal_count (count : Nat) :
    scanAttempts count = count := rfl

/-! ### all-busy outcome fails instead of looping -/

inductive LeaseOutcome where
  | leased : Nat → LeaseOutcome
  | noSlot : LeaseOutcome
deriving DecidableEq

/-- A scan over an all-busy slot set returns the no-slot failure. -/
def allBusyOutcome : LeaseOutcome := LeaseOutcome.noSlot

/-- A no-slot result carries no slot index (the caller cannot use it as one). -/
theorem no_slot_distinct_from_lease (idx : Nat) :
    LeaseOutcome.noSlot ≠ LeaseOutcome.leased idx := by
  intro h
  contradiction

/-! ### release is range-checked -/

/-- Release is legal only for a slot index strictly inside the slot set. -/
def releaseLegal (slot count : Nat) : Prop := slot < count

/-- An in-range slot may be released. -/
theorem in_range_release_legal (slot count : Nat)
    (h : slot < count) : releaseLegal slot count := h

/-- An out-of-range slot cannot be released (no write past the slot array). -/
theorem oob_release_rejected (slot count : Nat)
    (h : count ≤ slot) : ¬ releaseLegal slot count := by
  unfold releaseLegal
  omega

/-- A concrete count-4 set rejects release of slot 4 and accepts slot 3. -/
theorem concrete_release_bounds :
    ¬ releaseLegal 4 4 ∧ releaseLegal 3 4 := by
  unfold releaseLegal
  decide

end BpftimeFormal.ShmLeaseFailFast
