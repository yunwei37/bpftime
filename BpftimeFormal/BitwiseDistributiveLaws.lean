/-
  BpftimeFormal.BitwiseDistributiveLaws - absorption and distributivity of
  natural-number bitwise AND/OR, completing the Boolean-lattice algebra.

  BitwiseAlgebra proved commutativity/associativity/unit laws and
  BitwiseLatticeLaws proved idempotence plus the XOR algebra. Both noted
  absorption and distributivity as the remaining blocker because there is no
  packaged Nat lemma and simp on the Nat expressions does not close. This module
  removes that blocker with the bitwise extensionality principle: two Nats are
  equal when every testBit agrees (Nat.eq_of_testBit_eq), and testBit_and /
  testBit_or reduce each bit position to a Boolean AND/OR. At a single bit the
  lattice laws are finite Boolean facts, so a case split on the relevant
  testBit followed by simp discharges them with no induction over Nat and no
  BitVec.

  The result is the full distributive-lattice contract for every natural
  number: both absorption laws and both distributivities. Together with the
  prior two modules this supplies the complete algebraic foundation the tnum
  bitwise over-approximation proofs build on, without re-implementing any
  primitive (Nat.bitwise/testBit are reused as-is). No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BitwiseDistributiveLaws

/-! ### absorption: meet/join each absorb the other when nested -/

/-- x AND (x OR y) = x: an OR that already includes x cannot add any bit x
    lacks, so masking with x leaves x. -/
theorem and_absorbs_or (x y : Nat) : x &&& (x ||| y) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or]
  cases x.testBit i <;> simp

/-- x OR (x AND y) = x: an AND with x can only clear bits x already constrains,
    so unioning with x restores x. -/
theorem or_absorbs_and (x y : Nat) : x ||| (x &&& y) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_and]
  cases x.testBit i <;> simp

/-! ### distributivity over the other operator -/

/-- AND distributes over OR at every bit position. -/
theorem and_distributes_over_or (x y z : Nat) :
    x &&& (y ||| z) = (x &&& y) ||| (x &&& z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_and]
  cases x.testBit i <;> simp

/-- OR distributes over AND at every bit position. -/
theorem or_distributes_over_and (x y z : Nat) :
    x ||| (y &&& z) = (x ||| y) &&& (x ||| z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_or]
  cases x.testBit i <;> simp

/-! ### representative decide locks pinning concrete values -/

theorem concrete_lattice_locks :
    (37 : Nat) &&& (37 ||| 12) = 37 ∧
    (37 : Nat) ||| (37 &&& 12) = 37 ∧
    (6 : Nat) &&& (5 ||| 3) = ((6 &&& 5) ||| (6 &&& 3)) ∧
    (6 : Nat) ||| (5 &&& 3) = ((6 ||| 5) &&& (6 ||| 3)) := by decide

end BpftimeFormal.BitwiseDistributiveLaws
