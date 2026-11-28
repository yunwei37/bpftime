/-
  BpftimeFormal.Cmpxchg — UNBOUNDED model of the CMPXCHG atomic RETURN-VALUE
  contract (the sequential-atomicity half of the llvmbpf BPF_CMPXCHG defect).

  The original llvmbpf code performed a NON-ATOMIC pre-load of the target cell
  and returned that pre-read value instead of the value the atomic cmpxchg
  actually observed at its linearization point. Under a concurrent writer the
  two can differ: the caller is handed a stale value.

  Scope (honest): this module covers the return-value / linearization contract
  only. The memory-ORDERING half (Monotonic vs SequentiallyConsistent, the
  message-passing litmus) is a weak-memory property covered by the bounded z3
  litmus model and, ultimately, requires herd7 (blocked by the OCaml/dune
  version wall); it is intentionally not claimed here.

  The cell is an arbitrary natural value, so all results are unbounded.
-/

namespace BpftimeFormal.Cmpxchg

/-- Result of one atomic compare-and-swap: the observed old value + new cell. -/
structure CasResult where
  observed : Nat
  newValue : Nat

/--
  Correct atomic cmpxchg. It reads and conditionally swaps in one indivisible
  step at the linearization point, so `observed` is exactly the current cell.
-/
def atomicCas (cell expected desired : Nat) : CasResult :=
  { observed := cell
    newValue := if cell == expected then desired else cell }

/--
  Buggy path: a non-atomic pre-read captures `preRead` at some earlier instant;
  an intervening concurrent write then moves the cell to `cellAtCas` before the
  atomic instruction. The buggy code reports the stale pre-read, while the
  atomic instruction truly observes `cellAtCas`.
-/
structure BuggyTrace where
  preRead : Nat
  cellAtCas : Nat

/-- What the buggy implementation reports to the BPF caller. -/
def buggyReported (t : BuggyTrace) : Nat := t.preRead

/-- What a correct implementation would have reported for the same instant. -/
def correctReported (t : BuggyTrace) : Nat := t.cellAtCas

/--
  Atomicity contract (unbounded): a correct cmpxchg always returns the value at
  its linearization point, for every cell/expected/desired combination.
-/
theorem cas_return_equals_linearization_value
    (cell expected desired : Nat) :
    (atomicCas cell expected desired).observed = cell := by
  simp [atomicCas]

/-- On a successful match the cell is swapped; otherwise it is left untouched. -/
theorem cas_swap_semantics (cell expected desired : Nat) :
    (atomicCas cell expected desired).newValue =
      if cell == expected then desired else cell := by
  simp [atomicCas]

/--
  Defect witness (unbounded existence, concrete decide trace): when a write
  lands between the non-atomic pre-read and the atomic instruction, the buggy
  report differs from the true observed value. preRead=5, cellAtCas=9.
-/
theorem buggy_returns_stale_value_under_concurrent_write :
    let t : BuggyTrace := { preRead := 5, cellAtCas := 9 }
    buggyReported t ≠ correctReported t
    ∧ (atomicCas 9 5 9).observed = 9 := by decide

/--
  Why single-threaded tests miss it: with no intervening write, the pre-read
  equals the value at the cmpxchg instant, so buggy and correct reports coincide
  for every cell value.
-/
theorem buggy_equals_correct_without_intervening_write (v : Nat) :
    buggyReported { preRead := v, cellAtCas := v } =
    correctReported { preRead := v, cellAtCas := v } := by
  simp [buggyReported, correctReported]

/--
  General divergence condition (unbounded): the buggy report is stale exactly
  when the cell changed between the pre-read and the cmpxchg instant.
-/
theorem buggy_stale_iff_cell_changed (t : BuggyTrace) :
    buggyReported t ≠ correctReported t ↔ t.preRead ≠ t.cellAtCas := by
  simp [buggyReported, correctReported]
  <;> exact Iff.rfl

end BpftimeFormal.Cmpxchg
