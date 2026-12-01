/-
  BpftimeFormal.BitwiseAlgebra - the unbounded commutative/associative algebra
  of natural-number bitwise AND/OR, the reusable basis for future tnum bitwise
  work.

  Earlier notes recorded the bitwise tnum laws (union/mul over-approximation) as
  blocked because no Nat.land_*/Nat.lor_* lemmas were found. That was a naming
  issue: this core Lean exposes them as Nat.and_*/Nat.or_* (the operators are
  Nat.instAndOp/Nat.instOrOp). This module consolidates the laws that ARE
  available as unbounded proofs so later modules do not have to rediscover the
  names, and maps exactly which lattice-completeness laws remain out of reach.

  Provable for every natural number (no BitVec, no decide on the operands):
    * commutativity and associativity of both AND and OR;
    * the AND absorbing element (x &&& 0 = 0) and OR identity (x ||| 0 = x),
      including the composed zero-in-OR absorption.

  Still blocked without bit-level induction (not claimed here, only pinned by a
  representative decide lock): idempotence, the two absorption laws, and the
  AND-over-OR / OR-over-AND distributivities. These are why the full tnum
  bitwise over-approximation remains an honest environment-limited TODO rather
  than an unbounded proof. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BitwiseAlgebra

/-! ### commutativity (unbounded) -/

theorem and_comm_unbounded (a b : Nat) : a &&& b = b &&& a := Nat.and_comm a b

theorem or_comm_unbounded (a b : Nat) : a ||| b = b ||| a := Nat.or_comm a b

/-! ### associativity (unbounded) -/

theorem and_assoc_unbounded (a b c : Nat) :
    (a &&& b) &&& c = a &&& (b &&& c) := Nat.and_assoc a b c

theorem or_assoc_unbounded (a b c : Nat) :
    (a ||| b) ||| c = a ||| (b ||| c) := Nat.or_assoc a b c

/-! ### unit and absorbing elements (unbounded) -/

/-- Zero absorbs AND. -/
theorem and_zero_absorbs (a : Nat) : a &&& 0 = 0 := Nat.and_zero a

/-- Zero is the identity of OR. -/
theorem or_zero_identity (a : Nat) : a ||| 0 = a := Nat.or_zero a

/-- A zero inside an OR expression is still absorbed by an outer AND. -/
theorem and_with_zero_in_or (a b : Nat) : (a ||| b) &&& 0 = 0 := Nat.and_zero _

/-- Reassociation plus commutativity lets a term be reordered across two
    neighbors (the rewrite pattern tnum bit-mask normalization needs). -/
theorem and_reorder (a b c : Nat) :
    (a &&& b) &&& c = (c &&& a) &&& b := by
  rw [Nat.and_assoc, Nat.and_comm a b, ←Nat.and_assoc, Nat.and_comm c a]

/-! ### representative locks for the laws still missing unbounded proofs -/

/-- Idempotence holds concretely but is not proved for arbitrary Nat here: the
    general case needs bit-level induction this core does not package. -/
theorem idempotence_concrete_locks :
    (37 : Nat) &&& 37 = 37 ∧ (37 : Nat) ||| 37 = 37 ∧
    (0 : Nat) &&& 0 = 0 ∧ (0 : Nat) ||| 0 = 0 := by decide

/-- Absorption holds concretely; the general law remains a documented blocker
    alongside distributivity. -/
theorem absorption_concrete_locks :
    (37 : Nat) &&& (37 ||| 12) = 37 ∧
    (37 : Nat) ||| (37 &&& 12) = 37 := by decide

end BpftimeFormal.BitwiseAlgebra
