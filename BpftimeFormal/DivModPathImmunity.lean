/-
  BpftimeFormal.DivModPathImmunity - the eight-unit div/mod codegen matrix and
  the predicate that confines the sdiv64 divisor-truncation defect to exactly
  the ALU64 signed REG cells.

  Source audit: results/llvmbpf-divmod-four-path-confirmation-20261129.md (the
  full 8-unit matrix over width 32/64 x signed/unsigned x DIV/MOD x REG/IMM; the
  buggy build diverges in exactly the two ALU64 signed REG cells, 202 and 186
  cases, and the fixed build diverges nowhere, with a hard assertion that the
  divergent unit set equals {ALU64 signed REG DIV, ALU64 signed REG MOD}). The
  three immunity mechanisms are: an IMM source comes from int32 inst.imm so its
  range is already i32 and truncation is the identity; an ALU32 source is loaded
  as i32 so there is no 64-to-32 truncation at all; an unsigned UDiv/URem uses the
  full i64 value and never truncates. This module formalises the classification
  predicate truncationImmune and proves the exposed set is exactly the single
  combination width=64, sign=signed, source=reg, independent of whether the
  operation is DIV or MOD. It is the scope/immunity counterpart to
  SdivDivisorTrunc, which models the bit-level truncation mechanism of the one
  exposed cell rather than why the other seven cells are immune. No Mathlib
  tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DivModPathImmunity

/-! ### the four classification dimensions -/

inductive Width where
  | w32 : Width
  | w64 : Width
deriving DecidableEq

inductive Sign where
  | signed : Sign
  | unsigned : Sign
deriving DecidableEq

inductive Source where
  | reg : Source
  | imm : Source
deriving DecidableEq

inductive DivModOp where
  | div : DivModOp
  | mod : DivModOp
deriving DecidableEq

/-! ### the truncation-immunity predicate -/

/-- Immune when the source is an i32 immediate, the width is already ALU32, or
    the unsigned path keeps the full i64 value. -/
def truncationImmune (w : Width) (s : Sign) (src : Source) : Bool :=
  src == Source.imm || w == Width.w32 || s == Sign.unsigned

theorem immediate_source_is_always_immune (w : Width) (s : Sign) :
    truncationImmune w s Source.imm = true := by
  cases w <;> cases s <;> simp [truncationImmune]

theorem alu32_width_is_always_immune (s : Sign) (src : Source) :
    truncationImmune Width.w32 s src = true := by
  cases s <;> cases src <;> simp [truncationImmune]

theorem unsigned_sign_is_always_immune (w : Width) (src : Source) :
    truncationImmune w Sign.unsigned src = true := by
  cases w <;> cases src <;> simp [truncationImmune]

/-! ### the exposed cell is exactly ALU64 + signed + REG -/

theorem exposed_iff_all_three_conditions (w : Width) (s : Sign) (src : Source) :
    truncationImmune w s src = false ↔
      (w == Width.w64 && s == Sign.signed && src == Source.reg) := by
  cases w <;> cases s <;> cases src <;> simp [truncationImmune] <;> decide

theorem alu64_signed_reg_is_the_single_exposed_cell :
    truncationImmune Width.w64 Sign.signed Source.reg = false := by decide

theorem the_other_seven_cells_are_immune :
    truncationImmune Width.w64 Sign.signed Source.imm = true ∧
    truncationImmune Width.w64 Sign.unsigned Source.reg = true ∧
    truncationImmune Width.w64 Sign.unsigned Source.imm = true ∧
    truncationImmune Width.w32 Sign.signed Source.reg = true ∧
    truncationImmune Width.w32 Sign.signed Source.imm = true ∧
    truncationImmune Width.w32 Sign.unsigned Source.reg = true ∧
    truncationImmune Width.w32 Sign.unsigned Source.imm = true := by
  decide

/-! ### concrete matrix decide locks -/

theorem concrete_matrix_locks :
    truncationImmune Width.w64 Sign.signed Source.reg = false ∧
    truncationImmune Width.w64 Sign.unsigned Source.reg = true ∧
    truncationImmune Width.w32 Sign.signed Source.imm = true ∧
    truncationImmune Width.w32 Sign.signed Source.reg = true := by decide

theorem concrete_signed_alu64_imm_still_immune :
    truncationImmune Width.w64 Sign.signed Source.imm = true := by decide

end BpftimeFormal.DivModPathImmunity
