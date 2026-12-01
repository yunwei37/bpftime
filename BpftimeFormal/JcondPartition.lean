/-
  BpftimeFormal.JcondPartition - the scalar branch-decision partition for the
  kernel COND_JMP conditional-jump predicates (kernel/bpf/core.c).

  The existing jump slices (branch offset bounds, verifier pruning, frame
  depth, gotox containment, tail-call guard) cover control-flow SAFETY, and
  JumpPredicateCodegen covers opcode lowering to LLVM icmp predicates plus JMP32
  truncation and the JSET bit-test. What was never landed on this branch is the
  scalar truth-table layer that decides WHICH way a conditional jump goes: the
  ten ordering predicates (six unsigned JEQ/JNE/JGT/JLT/JGE/JLE and four signed
  JSGT/JSLT/JSGE/JSLE) and, critically, the fact that each condition and its
  complement form an exact two-way partition of every possible comparison
  outcome. That partition is the verifier guarantee that a conditional jump has
  no third path: exactly one of "taken" and "not taken" holds.

  The comparison is modelled abstractly as a total-order signal (lt/eq/gt), so
  the partition laws are fully unbounded structural proofs over every outcome
  rather than a finite SAT run; only representative outcomes use decide locks.
  JSET (the bit-test condition) is owned by JumpPredicateCodegen and is not
  duplicated here. No BitVec dependency, no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.JcondPartition

/-- Total-order outcome of comparing two scalar operands. -/
inductive Order where
  | lt : Order
  | eq : Order
  | gt : Order
deriving DecidableEq

/-- The six unsigned ordering jump conditions. -/
inductive UCmp where
  | jeq | jne | jgt | jlt | jge | jle : UCmp
deriving DecidableEq

/-- The four signed (two's-complement) ordering jump conditions. -/
inductive SCmp where
  | jsgt | jslt | jsge | jsle : SCmp
deriving DecidableEq

/-- Evaluate an unsigned ordering condition against a comparison outcome. -/
def evalU : UCmp → Order → Bool
  | .jeq, o => o == .eq
  | .jne, o => o != .eq
  | .jgt, o => o == .gt
  | .jle, o => o != .gt
  | .jge, o => o != .lt
  | .jlt, o => o == .lt

/-- Evaluate a signed ordering condition against a signed comparison outcome. -/
def evalS : SCmp → Order → Bool
  | .jsgt, o => o == .gt
  | .jsle, o => o != .gt
  | .jsge, o => o != .lt
  | .jslt, o => o == .lt

/-- The branch-not-taken complement of each unsigned condition. -/
def negU : UCmp → UCmp
  | .jeq => .jne
  | .jne => .jeq
  | .jgt => .jle
  | .jle => .jgt
  | .jge => .jlt
  | .jlt => .jge

/-- The branch-not-taken complement of each signed condition. -/
def negS : SCmp → SCmp
  | .jsgt => .jsle
  | .jsle => .jsgt
  | .jsge => .jslt
  | .jslt => .jsge

/-! ### generic Boolean partition laws (domain independent) -/

/-- For any Boolean decision, either it or its negation holds. -/
theorem bool_partition_exhaustive (b : Bool) : b = true ∨ (!b) = true := by
  cases b <;> simp

/-- A Boolean decision and its negation never hold together. -/
theorem bool_partition_disjoint (b : Bool) :
    ¬ (b = true ∧ (!b) = true) := by
  cases b <;> simp

/-! ### unsigned complement pairs are exact negations -/

/-- The complement condition evaluates to the negation for every outcome. -/
theorem u_complement_is_negation (c : UCmp) (o : Order) :
    evalU (negU c) o = !(evalU c o) := by
  cases c <;> cases o <;> rfl

/-- Complementing twice returns the original condition. -/
theorem negU_involution (c : UCmp) : negU (negU c) = c := by
  cases c <;> rfl

/-- Unsigned taken/not-taken cover every comparison outcome (no third path). -/
theorem u_partition_exhaustive (c : UCmp) (o : Order) :
    evalU c o = true ∨ evalU (negU c) o = true := by
  rw [u_complement_is_negation]
  exact bool_partition_exhaustive (evalU c o)

/-- Unsigned taken and not-taken never hold simultaneously. -/
theorem u_partition_disjoint (c : UCmp) (o : Order) :
    ¬ (evalU c o = true ∧ evalU (negU c) o = true) := by
  rw [u_complement_is_negation]
  exact bool_partition_disjoint (evalU c o)

/-! ### signed complement pairs are exact negations -/

theorem s_complement_is_negation (c : SCmp) (o : Order) :
    evalS (negS c) o = !(evalS c o) := by
  cases c <;> cases o <;> rfl

theorem negS_involution (c : SCmp) : negS (negS c) = c := by
  cases c <;> rfl

theorem s_partition_exhaustive (c : SCmp) (o : Order) :
    evalS c o = true ∨ evalS (negS c) o = true := by
  rw [s_complement_is_negation]
  exact bool_partition_exhaustive (evalS c o)

theorem s_partition_disjoint (c : SCmp) (o : Order) :
    ¬ (evalS c o = true ∧ evalS (negS c) o = true) := by
  rw [s_complement_is_negation]
  exact bool_partition_disjoint (evalS c o)

/-! ### representative decide locks -/

theorem concrete_unsigned_order_locks :
    evalU .jgt .gt = true ∧
    evalU .jle .gt = false ∧
    evalU .jge .lt = false ∧
    evalU .jlt .lt = true ∧
    evalU .jeq .eq = true ∧
    evalU .jne .eq = false := by decide

theorem concrete_signed_order_locks :
    evalS .jsgt .gt = true ∧
    evalS .jsle .gt = false ∧
    evalS .jsge .lt = false ∧
    evalS .jslt .lt = true := by decide

/-- The eq outcome is taken only by the equality family, never by strict orders. -/
theorem concrete_eq_rejects_strict_orders :
    evalU .jgt .eq = false ∧
    evalU .jlt .eq = false ∧
    evalU .jeq .eq = true := by decide

end BpftimeFormal.JcondPartition
