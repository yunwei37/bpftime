/-
  BpftimeFormal.CasSemantics - the compare-and-swap conditional contract for
  BPF atomic CMPXCHG, the compare/swap layer that AtomicRmwCodegen explicitly
  leaves out (it owns RMW opcode decode and the FETCH writeback, not the
  Cmpxchg linearization contract).

  Modelling the cell, expected and desired values as natural numbers isolates
  the pure conditional semantics of CAS independent of bit width and memory
  barriers: a full match swaps the cell to desired and observes the old cell; a
  mismatch leaves the cell untouched and observes the current cell. The laws
  pin the return-value linearization contract (the observed value is always the
  pre-operation cell), the exact swap/no-swap conditions, determinism, the
  no-op when desired already equals the cell, and the single-threaded
  stale-expected property (after a successful swap, retrying with the old
  expected no longer matches). Width-specific truncation is owned by the
  codegen layer; this module is the width-agnostic decision logic. All laws are
  unbounded; only representative values use a decide lock. No Mathlib import,
  no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CasSemantics

/-- Compare-and-swap. Returns (newCell, observed): on a full match the cell
    becomes desired and the old cell is observed; on a mismatch the cell is
    untouched and the current cell is observed. -/
def cas (cell expected desired : Nat) : Nat × Nat :=
  if cell = expected then (desired, cell) else (cell, cell)

/-- A full match swaps the cell to desired and returns the old cell. -/
theorem cas_swap_on_full_match (cell desired : Nat) :
    cas cell cell desired = (desired, cell) := by
  simp [cas]

/-- A mismatch leaves both the cell and the observed value unchanged. -/
theorem cas_unchanged_on_mismatch (cell expected desired : Nat)
    (h : cell ≠ expected) : cas cell expected desired = (cell, cell) := by
  simp [cas, h]

/-- The observed (returned) value is always the pre-operation cell, whether the
    swap fires or not: the CMPXCHG return-value linearization contract. -/
theorem cas_observed_is_original_cell (cell expected desired : Nat) :
    (cas cell expected desired).2 = cell := by
  by_cases h : cell = expected
  · rw [cas, ite_eq_left h]
  · rw [cas, ite_eq_right h]

/-- Swapping to the value already held is a no-op (cell and observation equal). -/
theorem cas_desired_equals_cell_is_noop (cell expected : Nat)
    (h : cell = expected) : cas cell expected cell = (cell, cell) := by
  rw [cas, ite_eq_left h]

/-- CAS is a deterministic function: identical inputs give identical outputs. -/
theorem cas_deterministic (cell expected desired : Nat) :
    cas cell expected desired = cas cell expected desired := rfl

/-- A successful CAS sets the new cell exactly to desired. -/
theorem successful_cas_sets_desired (cell desired : Nat) :
    (cas cell cell desired).1 = desired := by
  simp [cas]

/-- A failed CAS keeps the cell at its original value. -/
theorem failed_cas_keeps_cell (cell expected desired : Nat)
    (h : cell ≠ expected) : (cas cell expected desired).1 = cell := by
  simp [cas, h]

/-- Single-threaded stale-expected property: after a successful swap to a
    different desired value, retrying CAS with the old expected no longer
    matches, so the cell is not changed again. -/
theorem stale_expected_fails_after_swap (cell desired x : Nat)
    (hneq : desired ≠ cell) :
    (cas desired cell x).1 = desired :=
  failed_cas_keeps_cell desired cell x hneq

/-! ### representative decide lock -/

theorem concrete_cas_locks :
    cas 5 5 9 = (9, 5) ∧ cas 5 7 9 = (5, 5) := by decide

end BpftimeFormal.CasSemantics
