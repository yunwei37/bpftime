/-
  BpftimeFormal.SubwidthCas32 - the sub-width 32-bit compare-and-swap semantics
  for BPF atomic CMPXCHG on a 32-bit sub-register.

  CasSemantics models the full-width CAS where the whole cell must equal the
  expected value, and MovNegSemantics/BasicAluCodegen cover ordinary zero-
  extension of 32-bit ALU results. What neither captures is the sub-width
  atomic: a BPF_W cmpxchg compares ONLY the low 32 bits (the high halves are
  irrelevant to the verdict), stores a zero-extended low word on a match, and
  always observes the zero-extended old low word. The parallel Fetch32/Cas64
  work modelled this in BitVec but never reached the branch; this is the pure
  Nat version using modulo 2^32.

  Laws: the low-word match/swap and mismatch/no-swap conditions, the
  zero-extended observation contract (high-half independent), the in-low-word
  result bound, high-half irrelevance of both the low-word projection and the
  match verdict, the stored value on success, and the strictness contrast with
  full-width CAS (a low-half-only match fires the 32-bit CAS but not the
  full-width one). Structural laws are unbounded; one representative decide
  lock pins concrete cases. No BitVec dependency, no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SubwidthCas32

/-- 2^32, the sub-register modulus. -/
def w32 : Nat := 2^32

theorem w32_pos : 0 < w32 := @Nat.pow_pos 2 32 (by decide)

/-- The low 32 bits of a register value. -/
def low32 (x : Nat) : Nat := x % w32

/-- Sub-width 32-bit CAS. On a low-half match it stores the zero-extended
    desired low word and observes the old low word; on a mismatch the full cell
    is left untouched and the old low word is observed. -/
def cas32 (cell expected desired : Nat) : Nat × Nat :=
  if low32 cell = low32 expected
  then (low32 desired, low32 cell)
  else (cell, low32 cell)

/-- A low-half match swaps in the zero-extended desired word. -/
theorem cas32_swap_on_low_match (cell desired : Nat) :
    cas32 cell cell desired = (low32 desired, low32 cell) := by
  simp [cas32, low32]

/-- A low-half mismatch leaves the full cell untouched. -/
theorem cas32_unchanged_on_low_diff (cell expected desired : Nat)
    (h : low32 cell ≠ low32 expected) :
    cas32 cell expected desired = (cell, low32 cell) := by
  simp [cas32, h]

/-- The observed value is always the zero-extended old low word, regardless of
    the high halves or whether the swap fires. -/
theorem cas32_observed_is_low_cell (cell expected desired : Nat) :
    (cas32 cell expected desired).2 = low32 cell := by
  by_cases h : low32 cell = low32 expected
  · rw [cas32, ite_eq_left h]
  · rw [cas32, ite_eq_right h]

/-- A successful sub-width swap stores a value inside the low word. -/
theorem cas32_success_result_in_low_word (cell desired : Nat) :
    (cas32 cell cell desired).1 < w32 := by
  simp [cas32, low32]; exact Nat.mod_lt desired w32_pos

/-- Raising a value by a multiple of 2^32 leaves its low word unchanged. -/
theorem low32_high_half_irrelevant (x k : Nat) :
    low32 (x + k * w32) = low32 x := by
  simp [low32]

/-- The match verdict depends only on the low words, never the high halves. -/
theorem cas32_verdict_high_half_irrelevant (cell expected k : Nat) :
    (low32 (cell + k * w32) = low32 (expected + k * w32)) ↔
    (low32 cell = low32 expected) := by
  rw [low32_high_half_irrelevant cell k,
      low32_high_half_irrelevant expected k]

/-- On a low-half match the stored new value is exactly the zero-extended
    desired low word, independent of the operand high bits. -/
theorem cas32_success_stored_is_zext_desired (cell expected desired : Nat)
    (h : low32 cell = low32 expected) :
    (cas32 cell expected desired).1 = low32 desired := by
  rw [cas32, ite_eq_left h]

/-- Strictness contrast: when only the low halves agree, the 32-bit CAS swaps
    while a full-width equality check fails (the high halves differ). This is
    precisely why the sub-width operation needs its own model. -/
theorem subwidth_fires_where_fullwidth_fails (cell expected desired : Nat)
    (hlow : low32 cell = low32 expected) (hfull : cell ≠ expected) :
    (cas32 cell expected desired).1 = low32 desired ∧ cell ≠ expected :=
  ⟨cas32_success_stored_is_zext_desired cell expected desired hlow, hfull⟩

/-! ### representative decide locks -/

theorem concrete_cas32_locks :
    cas32 5 5 9 = (9, 5) ∧
    cas32 (w32 + 5) 5 9 = (9, 5) ∧
    cas32 5 7 9 = (5, 5) := by decide

end BpftimeFormal.SubwidthCas32
