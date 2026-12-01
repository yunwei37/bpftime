/-
  BpftimeFormal.BitwiseLatticeLaws - idempotence of the AND/OR bit lattice and
  the full XOR algebra, the companion to BitwiseAlgebra.

  BitwiseAlgebra consolidated AND/OR commutativity, associativity and the zero
  unit/absorbing laws. This module adds the laws a second probe found under
  their Nat.and_self/or_self/xor_* names (a follow-up that corrects an earlier
  over-broad "idempotence is blocked" note):

    * AND and OR are idempotent for every natural number (x &&& x = x,
      x ||| x = x), completing the meet/join semilattice laws alongside the
      comm/assoc laws already proven;
    * XOR forms the standard bitwise group algebra: zero is the identity
      (x ^^^ 0 = x), every element is its own inverse (x ^^^ x = 0), and XOR is
      commutative and associative.

  Absorption and the two distributivities still have no packaged lemma and do
  not close under simp (they need bit-level induction), so they remain the
  documented blocker and are NOT claimed here. Everything in this module is an
  unbounded structural proof with no BitVec and no operand-level decide. No
  Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BitwiseLatticeLaws

/-! ### AND/OR idempotence (completes the meet/join semilattice) -/

/-- Bitwise AND is idempotent: masking a value with itself changes nothing. -/
theorem and_idempotent (x : Nat) : x &&& x = x := Nat.and_self x

/-- Bitwise OR is idempotent: unioning a bit set with itself changes nothing. -/
theorem or_idempotent (x : Nat) : x ||| x = x := Nat.or_self x

/-! ### XOR algebra (identity, self-inverse, commutativity, associativity) -/

/-- Zero is the identity element of XOR. -/
theorem xor_zero_identity (x : Nat) : x ^^^ 0 = x := Nat.xor_zero x

/-- Every natural number is its own XOR inverse: XOR with itself yields zero. -/
theorem xor_self_is_zero (x : Nat) : x ^^^ x = 0 := Nat.xor_self x

/-- XOR is commutative. -/
theorem xor_commutative (x y : Nat) : x ^^^ y = y ^^^ x := Nat.xor_comm x y

/-- XOR is associative. -/
theorem xor_associative (x y z : Nat) :
    (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := Nat.xor_assoc x y z

/-- XOR cancel: applying the same mask twice restores the original value, the
    round-trip used by XOR-based toggles and checksum-style transforms. -/
theorem xor_mask_round_trip (x mask : Nat) : (x ^^^ mask) ^^^ mask = x := by
  rw [←Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### representative decide lock pinning the group table concretely -/

theorem xor_concrete_locks :
    (42 : Nat) ^^^ 0 = 42 ∧
    (42 : Nat) ^^^ 42 = 0 ∧
    (42 : Nat) ^^^ 7 ^^^ 7 = 42 := by decide

end BpftimeFormal.BitwiseLatticeLaws
