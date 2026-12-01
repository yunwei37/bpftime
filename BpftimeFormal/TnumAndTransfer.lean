/-
  BpftimeFormal.TnumAndTransfer - unbounded soundness of the general two-operand
  tnum AND transfer (kernel/bpf/tnum.c tnum_and).

  TnumConstBitwiseTransfer proved the bitwise transfers only when one operand is
  a known constant (empty unknown mask). This module lifts AND to the fully
  general case where BOTH tnums may carry unknown bits, using the exact kernel
  formula for the result:

    value = av & bv
    mask  = (av & bm) | (am & bv) | (am & bm)

  The load-bearing soundness statement is membership-in implies membership-out:
  for every concrete x represented by (av, am) and y by (bv, bm), the concrete
  x & y is represented by the result tnum. The proof is per-bit via
  Nat.eq_of_testBit_eq. At a result-mask-0 bit every term in the mask formula is
  false, which (four-way case split on the two unknown-mask bits) forces each
  operand's bit to its fixed value bit, so the concrete AND equals av&bv there;
  the am=bm=true combination contradicts the mask-0 assumption and is
  discharged. This needs no BitVec, no Nat induction and no operand-level decide
  on the structural law. It is the genuine generalization of the constant case
  rather than a rewrite of it. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TnumAndTransfer

/-- Kernel tnum membership: x is represented by the (value, mask) tnum. -/
def member (x value mask : Nat) : Prop :=
  (x ||| mask) = (value ||| mask)

/-- Kernel tnum_and result mask: a bit is unknown if either operand's unknown
    mask reaches it in any of the three AND combinations. -/
def tnumAndMask (av am bv bm : Nat) : Nat :=
  (av &&& bm) ||| (am &&& bv) ||| (am &&& bm)

/-- General two-operand tnum AND soundness for arbitrary canonical tnums. -/
theorem tnum_and_sound (av am bv bm x y : Nat)
    (hxa : member x av am) (hyb : member y bv bm) :
    member (x &&& y) (av &&& bv) (tnumAndMask av am bv bm) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or]
  cases hrm : (tnumAndMask av am bv bm).testBit i with
  | true => simp
  | false =>
    rw [Nat.testBit_and, Nat.testBit_and]
    have hx : am.testBit i = false → x.testBit i = av.testBit i := fun ham => by
      have heq := congrArg (fun z : Nat => z.testBit i) hxa
      rw [Nat.testBit_or, Nat.testBit_or, ham] at heq <;> simp at heq <;> exact heq
    have hy : bm.testBit i = false → y.testBit i = bv.testBit i := fun hbm => by
      have heq := congrArg (fun z : Nat => z.testBit i) hyb
      rw [Nat.testBit_or, Nat.testBit_or, hbm] at heq <;> simp at heq <;> exact heq
    cases ham : am.testBit i with
    | true =>
      cases hbm : bm.testBit i with
      | true =>
        simp only [tnumAndMask, Nat.testBit_or, Nat.testBit_and, ham, hbm] at hrm
        simp at hrm
      | false =>
        simp only [tnumAndMask, Nat.testBit_or, Nat.testBit_and, ham, hbm] at hrm
        simp at hrm
        simp [hrm, hy hbm]
    | false =>
      cases hbm : bm.testBit i with
      | true =>
        simp only [tnumAndMask, Nat.testBit_or, Nat.testBit_and, ham, hbm] at hrm
        simp at hrm
        simp [hrm, hx ham]
      | false =>
        simp [hx ham, hy hbm]

/-- The general formula specializes to the constant-operand form when both
    unknown masks are empty, connecting this to TnumConstBitwiseTransfer. -/
theorem constant_operands_mask_is_zero (av bv : Nat) :
    tnumAndMask av 0 bv 0 = 0 := by
  simp [tnumAndMask]

/-- Representative decide lock pinning the kernel formula on concrete tnums. -/
theorem concrete_tnum_and_lock :
    tnumAndMask 6 1 10 3 =
      ((6 &&& 3) ||| (1 &&& 10) ||| (1 &&& 3)) := by decide

end BpftimeFormal.TnumAndTransfer
