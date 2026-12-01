/-
  BpftimeFormal.BoolGate - shared conjunctive/disjunctive gate laws for the
  Bool-based acceptance predicates used across the subsystem modules.

  Nearly every guard module phrases acceptance as a Bool conjunction
  (XdpPacketWindow tailAccept/headAccept, JumpPredicate storeR0,
  LocalCallStackBound targetInRange, CpuMask gate, Stx width gate) and then
  re-derives the same projection by hand with Bool.and_eq_true. This module
  factors the two- and three-input conjunctive gate and its dual disjunctive
  gate into one place with fully general laws: a conjunctive gate is true iff
  every input is true, each input projects out of a passing gate, a single
  false input rejects, and a disjunctive gate passes iff at least one input is
  true. Concrete decide locks pin the truth table. It is a shared propositional
  foundation rather than a duplicate of any subsystem guard; those keep their
  domain predicates while this owns the Bool composition laws, replacing the
  repeated inline Bool.and_eq_true projections. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BoolGate

/-! ### two-input conjunctive gate -/

def gate2 (a b : Bool) : Bool := a && b

theorem gate2_true_iff (a b : Bool) :
    gate2 a b = true ↔ a = true ∧ b = true := by
  simp [gate2]

theorem gate2_projects_left (a b : Bool) (h : gate2 a b = true) : a = true :=
  (gate2_true_iff a b).mp h |>.1

theorem gate2_projects_right (a b : Bool) (h : gate2 a b = true) : b = true :=
  (gate2_true_iff a b).mp h |>.2

theorem gate2_rejected_when_left_false (b : Bool) :
    gate2 false b = false := by simp [gate2]

theorem gate2_rejected_when_right_false (a : Bool) :
    gate2 a false = false := by simp [gate2]

/-! ### three-input conjunctive gate -/

theorem gate3_true_iff (a b c : Bool) :
    ((a && b) && c) = true ↔ a = true ∧ b = true ∧ c = true := by
  constructor
  · intro h
    simp at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp

/-! ### disjunctive gate and its rejection side -/

def orGate2 (a b : Bool) : Bool := a || b

theorem or_gate_true_iff (a b : Bool) :
    orGate2 a b = true ↔ a = true ∨ b = true := by
  simp [orGate2]

theorem or_gate_rejected_only_when_both_false (a b : Bool) :
    orGate2 a b = false ↔ a = false ∧ b = false := by
  simp [orGate2]

/-! ### concrete truth-table decide locks -/

theorem concrete_conjunction_locks :
    gate2 true true = true ∧
    gate2 true false = false ∧
    gate2 false true = false ∧
    gate2 false false = false := by decide

theorem concrete_disjunction_locks :
    orGate2 false false = false ∧
    orGate2 true false = true ∧
    orGate2 false true = true := by decide

end BpftimeFormal.BoolGate
