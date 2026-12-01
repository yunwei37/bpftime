/-
  BpftimeFormal.IriwCoherence - the logical core of the IRIW (Independent Reads
  of Independent Writes) weak-memory test, the order-consistency layer that
  complements the herd7 state-space execution in iriw-weak-memory-ordering.

  The herd7 litmus work decides Sometimes/Never by exploring concrete
  executions (C11 relaxed admits the IRIW contention, seq_cst and AArch64
  multicopy-atomic forbid it). What it does not state as a reusable proof is the
  pure axiomatic reason a total order forbids the contention: two observers
  cannot report opposite orders of the same two independent writes because a
  strict total order is antisymmetric. This module isolates that logic with no
  memory-model or hardware dependency, so it is an unbounded structural proof
  rather than a bounded solver run.

  Scope and honesty: this module does NOT claim an execution exists or is
  reachable; that is herd7's job. It only proves (1) the defining property of a
  strict total order, (2) that seq_cst's index order satisfies it over the two
  independent-write events, (3) that the property rules out opposite observer
  reports, and (4) that a relation lacking antisymmetry (the relaxed analogue)
  is not a strict total order and admits both orientations, so nothing here
  rules out the relaxed Sometimes outcome. RingBufMemoryOrder models a concrete
  per-buffer partial order; this is the abstract cross-variable total-order
  axiom, an orthogonal concern. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.IriwCoherence

/-- Two independent writes to distinct slots, with no program-order link:
    P0 writes x, P1 writes y. -/
inductive Event where
  | wx : Event
  | wy : Event
deriving DecidableEq

/-- Index encoding used to state the seq_cst total order. -/
def idx : Event → Nat
  | Event.wx => 0
  | Event.wy => 1

/-- A strict total order: any two distinct events are ordered exactly one way
    (totality plus antisymmetry). -/
def StrictTotal (r : Event → Event → Prop) : Prop :=
  ∀ (a b : Event), a ≠ b → (r a b ∨ r b a) ∧ ¬ (r a b ∧ r b a)

/-- An observer reports event a seen before event b under relation r. -/
def Observation (r : Event → Event → Prop) (a b : Event) : Prop := r a b

/-! ### the IRIW coherence theorem (unbounded, axiomatic) -/

/-- Two observers cannot report opposite orders of the same two independent
    writes under a strict total order: that would need both r wy wx and r wx wy,
    contradicting the antisymmetry conjunct. This is the logical reason the
    seq_cst IRIW contention is Never. -/
theorem total_order_forbids_iriw_contention (r : Event → Event → Prop)
    (h : StrictTotal r) :
    ¬ (Observation r Event.wy Event.wx ∧ Observation r Event.wx Event.wy) := by
  have htot := h Event.wx Event.wy (by decide)
  intro ⟨h1, h2⟩
  exact htot.2 ⟨h2, h1⟩

/-- Under a strict total order exactly one orientation is observable. -/
theorem total_order_gives_unique_orientation (r : Event → Event → Prop)
    (h : StrictTotal r) :
    Observation r Event.wx Event.wy ∨ Observation r Event.wy Event.wx :=
  (h Event.wx Event.wy (by decide)).1

/-! ### seq_cst supplies a strict total order over the two events -/

/-- The seq_cst order is the natural order of the event indices. -/
def seqCstRel (a b : Event) : Prop := idx a < idx b

theorem seqcst_is_strict_total : StrictTotal seqCstRel := by
  intro a b hne
  cases a <;> cases b
  · contradiction
  · simp only [seqCstRel, idx] <;> decide
  · simp only [seqCstRel, idx] <;> decide
  · contradiction

/-- Hence the IRIW contention is impossible under the seq_cst relation. -/
theorem seqcst_forbids_contention :
    ¬ (Observation seqCstRel Event.wy Event.wx ∧
       Observation seqCstRel Event.wx Event.wy) :=
  total_order_forbids_iriw_contention seqCstRel seqcst_is_strict_total

/-! ### relaxed analogue: no antisymmetry, so the contention is not ruled out -/

/-- A relation that holds in both orientations (the relaxed analogue with no
    global total order). -/
def cyclicRel (_a _b : Event) : Prop := True

/-- It fails the strict-total-order property. -/
theorem cyclic_rel_not_strict_total : ¬ StrictTotal cyclicRel := by
  intro h
  have htot := h Event.wx Event.wy (by decide)
  exact htot.2 ⟨trivial, trivial⟩

/-- Both observer orientations are satisfiable under it, so nothing in this
    structure forbids the IRIW Sometimes outcome (the actual reachability is
    decided by herd7, not asserted here). -/
theorem contention_satisfiable_under_cyclic_rel :
    cyclicRel Event.wy Event.wx ∧ cyclicRel Event.wx Event.wy :=
  ⟨trivial, trivial⟩

end BpftimeFormal.IriwCoherence
