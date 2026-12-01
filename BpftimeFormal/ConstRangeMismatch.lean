/-
  BpftimeFormal.ConstRangeMismatch - the verifier const-tnum/range coherence
  assertion (kernel verifier.c const_tnum_range_mismatch and its _32 form).

  The parallel checkout modelled this on top of an unmerged BitVec cnum
  subsystem (ConstMismatch.lean); the canonical TnumDomain models tnum
  membership/canonicity but has no const-vs-range coherence check. This module
  lands the pure-Nat essence of the verifier internal assertion that catches an
  incoherent scalar state:

    * a tnum is a known constant exactly when its unknown mask is empty;
    * a constant tnum must be paired with a numeric range that is the matching
      singleton {value}; any wider range, or a singleton at a different base,
      flags a mismatch;
    * a non-constant (unknown) tnum can never mismatch regardless of its range,
      so the check cannot raise a false alarm on genuinely unknown scalars;
    * the 32-bit form reads only the low sub-register and ignores unknown high
      bits, so a value differing only above bit 31 gives the same verdict.

  The laws are structural (unbounded Nat/Bool), with one representative decide
  lock pinning the four 64-bit anchor cases. No BitVec dependency, no Mathlib
  import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ConstRangeMismatch

/-- A tnum is a known constant exactly when its unknown mask is empty. -/
def isConstTnum (mask : Nat) : Bool := mask == 0

/-- A numeric range [lo, hi] is the singleton {v}. -/
def isSingleton (lo hi v : Nat) : Bool := lo == v && hi == v

/-- const_tnum_range_mismatch: fires only on a constant tnum whose numeric
    range bound is not the matching singleton. -/
def mismatch (mask value lo hi : Nat) : Bool :=
  isConstTnum mask && !isSingleton lo hi value

/-! ### 64-bit coherence laws -/

/-- A non-constant tnum never mismatches, whatever its range bounds are. -/
theorem nonconst_never_mismatches (mask value lo hi : Nat) (h : mask ≠ 0) :
    mismatch mask value lo hi = false := by
  simp [mismatch, isConstTnum, h]

/-- A constant tnum paired with the matching singleton range is coherent. -/
theorem const_coherent_singleton_no_mismatch (value : Nat) :
    mismatch 0 value value value = false := by
  simp [mismatch, isSingleton, isConstTnum]

/-- A constant tnum paired with a wider (non-singleton) range mismatches. -/
theorem const_wide_range_mismatches (value lo hi : Nat) (hwide : lo < hi) :
    mismatch 0 value lo hi = true := by
  simp [mismatch, isSingleton, isConstTnum] <;> omega

/-- A constant tnum paired with a singleton at a different base mismatches. -/
theorem const_wrong_singleton_mismatches (value other : Nat)
    (hne : other ≠ value) : mismatch 0 value other other = true := by
  simp [mismatch, isSingleton, isConstTnum, hne]

/-- Characterization for a constant tnum: no mismatch iff the range is exactly
    the singleton {value}. This is the precise contract the verifier enforces. -/
theorem const_no_mismatch_iff_singleton (value lo hi : Nat) :
    mismatch 0 value lo hi = false ↔ lo = value ∧ hi = value := by
  simp [mismatch, isSingleton, isConstTnum]
  constructor
  · intro h; exact h
  · rintro ⟨rfl, rfl⟩ <;> rfl

/-! ### 32-bit form: only the low sub-register is observed -/

/-- The 32-bit check reduces every field modulo 2^32, so high tnum bits and
    high range bits are irrelevant. -/
def mismatch32 (mask value lo hi : Nat) : Bool :=
  mismatch mask (value % 2^32) (lo % 2^32) (hi % 2^32)

/-- Two values differing only in the high 32 bits give the same 32-bit verdict. -/
theorem subreg_ignores_high_bits (mask value lo hi : Nat) :
    mismatch32 mask (value + 2^32) lo hi = mismatch32 mask value lo hi := by
  simp [mismatch32]

/-- A coherent low-32 singleton does not mismatch in the 32-bit form. -/
theorem mismatch32_coherent_low_singleton (value : Nat) :
    mismatch32 0 value (value % 2^32) (value % 2^32) = false := by
  simp [mismatch32, mismatch, isSingleton, isConstTnum]

/-! ### representative decide lock: the four 64-bit anchor cases -/

theorem concrete_mismatch_locks :
    mismatch 7 42 0 7 = false ∧       -- non-const tnum: never fires
    mismatch 0 42 42 42 = false ∧     -- const + matching singleton: coherent
    mismatch 0 42 40 44 = true ∧      -- const + wide range: mismatch
    mismatch 0 42 7 7 = true := by decide  -- const + wrong singleton: mismatch

end BpftimeFormal.ConstRangeMismatch
