/-
  BpftimeFormal.EffectiveAddress - the load/store effective-address arithmetic
  for BPF LDX/STX: base register plus a sign-extended 16-bit immediate offset.

  The parallel checkout modelled this in BitVec (EffAddr.lean) but it never
  reached the branch, and no canonical module defines the instruction
  address computation (MemArgValidation only checks the helper mem-arg
  size/offset legality, not base+sext(offset)). This module lands the pure Nat
  model: a 16-bit offset whose sign bit (bit 15) is set is sign-extended into
  the high bits of the 64-bit word, and the effective address is base plus that
  signed offset reduced modulo 2^64. The same arithmetic serves both loads
  (LDX) and stores (STX), so there is one effAddr function rather than two.

  Laws pin the sign-extension encoding (positive offsets unchanged, -1 and the
  sign-bit encodings, the divergence from zero-extension), the zero-offset
  identity, the -1 step-back, and top-of-word wrap. Structural laws are
  unbounded over in-domain register values; concrete encodings use decide
  locks. No BitVec dependency, no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.EffectiveAddress

/-- One 64-bit word modulus. -/
def w64 : Nat := 2^64
/-- Bit 15 is the sign bit of a 16-bit offset. -/
def signBit16 : Nat := 32768
/-- 2^16, the 16-bit modulus. -/
def mask16 : Nat := 65536

/-- Sign-extend a 16-bit unsigned offset into its 64-bit unsigned
    representation: offsets below 2^15 keep their value; offsets at or above
    2^15 become the corresponding high-bit-set 64-bit word. -/
def sext16 (off : Nat) : Nat :=
  if off < signBit16 then off else w64 - mask16 + off

/-- Effective address for both LDX and STX: base plus sign-extended offset,
    reduced modulo the 64-bit word. -/
def effAddr (base off : Nat) : Nat := (base + sext16 off) % w64

/-! ### sign-extension encoding -/

theorem sext_zero_is_zero : sext16 0 = 0 := by
  simp [sext16, signBit16]

/-- Every non-negative 16-bit offset is left unchanged by sign extension. -/
theorem positive_offset_unchanged (off : Nat) (h : off < signBit16) :
    sext16 off = off := by
  have h32 : off < 32768 := by simpa [signBit16] using h
  rw [sext16, show signBit16 = 32768 from rfl, ite_eq_left h32]

theorem minus_one_encoding : sext16 65535 = w64 - 1 := by decide

theorem sign_bit_encoding : sext16 32768 = w64 - 32768 := by decide

/-- Sign extension differs from zero extension exactly when the sign bit is set;
    the unsigned 32768 is reinterpreted as a large 64-bit value. -/
theorem sign_differs_from_zero_extend : sext16 32768 ≠ 32768 := by
  rw [sign_bit_encoding] <;> decide

/-! ### effective-address laws (in-domain base) -/

/-- A zero offset leaves the base register as the effective address. -/
theorem zero_offset_identity (base : Nat) (hb : base < w64) :
    effAddr base 0 = base := by
  have h0 : sext16 0 = 0 := sext_zero_is_zero
  rw [effAddr, h0, Nat.add_zero, Nat.mod_eq_of_lt hb]

/-- The -1 offset (all-ones 16-bit) steps the address back by one. -/
theorem minus_one_steps_back (base : Nat) (hb : 0 < base) (hd : base < w64) :
    effAddr base 65535 = base - 1 := by
  have hs : sext16 65535 = w64 - 1 := minus_one_encoding
  have hsum : base + (w64 - 1) = (base - 1) + w64 := by omega
  have hsub : base - 1 < base := Nat.sub_lt hb (by decide)
  have hlt : base - 1 < w64 := Nat.lt_trans hsub hd
  rw [effAddr, hs, hsum, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hlt

/-- An address at the top of the word plus one wraps back to zero. -/
theorem wraps_at_top : effAddr (w64 - 1) 1 = 0 := by decide

/-! ### representative decide locks -/

theorem concrete_address_locks :
    effAddr 100 0 = 100 ∧
    effAddr 100 65535 = 99 ∧
    effAddr (w64 - 1) 1 = 0 ∧
    sext16 1 = 1 := by decide

end BpftimeFormal.EffectiveAddress
