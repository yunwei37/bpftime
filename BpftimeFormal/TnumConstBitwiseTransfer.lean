/-
  BpftimeFormal.TnumConstBitwiseTransfer - soundness of the tnum bitwise
  abstract transfer for a known-constant operand (kernel/bpf/tnum.c tnum_and /
  tnum_or / tnum_xor).

  TnumDomain models tnum membership/canonicity and a generic soundTransfer
  predicate with only identity/to-top/union instances; TnumOverlap models the
  exact overlap predicate. Neither defines the concrete bitwise transfer that
  maps an input tnum to the output tnum while preserving membership. The
  parallel TnumBitwise proved this only as finite BitVec decide anchors. This
  module gives the unbounded Nat version for the most-used verifier case: one
  operand is a known constant (empty unknown mask, a singleton tnum).

  Membership is the kernel relation (x ||| mask) = (value ||| mask). For each
  operator the result tnum is the kernel formula specialized to a constant left
  operand, and the soundness statement is "membership in implies membership
  out" for every concrete member y. AND closes by AND-over-OR distributivity
  (BitwiseDistributiveLaws), OR by associativity (BitwiseAlgebra), and XOR by a
  per-bit argument because XOR with a constant preserves the unknown mask.
  No BitVec, no operand-level decide on the structural laws, no Mathlib import.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TnumConstBitwiseTransfer

/-- Kernel tnum membership: x is represented by the (value, mask) tnum. -/
def member (x value mask : Nat) : Prop :=
  (x ||| mask) = (value ||| mask)

/-- A constant tnum (mask 0) represents exactly the singleton {v}. -/
theorem const_tnum_member_iff (x v : Nat) : member x v 0 ↔ x = v := by
  simp [member] <;> constructor <;> intro h <;> simpa using h

/-! ### transfer operators specialized to a constant left operand v -/

/-- tnum_and with v constant: result value v&wb, unknown mask v&mb. -/
def tnumAndConst (v wb mb : Nat) : Nat × Nat := (v &&& wb, v &&& mb)

/-- tnum_or with v constant: result value v|wb, unknown mask unchanged mb. -/
def tnumOrConst (v wb mb : Nat) : Nat × Nat := (v ||| wb, mb)

/-- tnum_xor with v constant: result value v^wb, unknown mask unchanged mb. -/
def tnumXorConst (v wb mb : Nat) : Nat × Nat := (v ^^^ wb, mb)

private theorem and_distrib (a b c : Nat) :
    (a &&& b) ||| (a &&& c) = a &&& (b ||| c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> simp

/-- AND transfer soundness: v & y lands in (v&wb, v&mb) for any member y. -/
theorem and_const_sound (v wb mb y : Nat) (h : member y wb mb) :
    member (v &&& y) (v &&& wb) (v &&& mb) := by
  unfold member
  rw [and_distrib, and_distrib, h]

/-- OR transfer soundness: v | y lands in (v|wb, mb). -/
theorem or_const_sound (v wb mb y : Nat) (h : member y wb mb) :
    member (v ||| y) (v ||| wb) mb := by
  unfold member
  rw [Nat.or_assoc, h, ←Nat.or_assoc]

/-- XOR with a constant preserves the unknown mask at every bit position. -/
private theorem xor_mask_preserves (v y wb mb : Nat)
    (h : y ||| mb = wb ||| mb) :
    (v ^^^ y) ||| mb = (v ^^^ wb) ||| mb := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or]
  cases hmb : mb.testBit i with
  | true => simp
  | false =>
    have hy : y.testBit i = wb.testBit i := by
      have heq := congrArg (fun z : Nat => z.testBit i) h
      rw [Nat.testBit_or, Nat.testBit_or, hmb] at heq <;> simp at heq <;> exact heq
    simp [hy]

/-- XOR transfer soundness: v ^ y lands in (v^wb, mb). -/
theorem xor_const_sound (v wb mb y : Nat) (h : member y wb mb) :
    member (v ^^^ y) (v ^^^ wb) mb := by
  unfold member
  exact xor_mask_preserves v y wb mb h

/-! ### representative decide locks pinning concrete transfer results -/

theorem concrete_const_transfer_locks :
    tnumAndConst 6 10 5 = (6 &&& 10, 6 &&& 5) ∧
    tnumOrConst 6 10 5 = (6 ||| 10, 5) ∧
    tnumXorConst 6 10 5 = (6 ^^^ 10, 5) := by decide

end BpftimeFormal.TnumConstBitwiseTransfer
