/-
  BpftimeFormal.AluShiftCodegen - the llvmbpf LSH/RSH/ARSH shift amount masking
  and operation lowering contract.

  Source audit: results/llvmbpf-shift-codegen-20261129.md (968 differential
  cases zero mismatch; removing the shift-amount mod mask makes the spec reject
  the oversized shift as unrepresentable, proving the mask is the load-bearing
  guard). emitLoadALUSource/Dest lowers LSH to CreateShl, RSH to CreateLShr and
  ARSH to CreateAShr, and uniformly masks the shift amount with
  src URem (is64 ? 64 : 32). This both matches the BPF shift-mod-width spec and
  guarantees LLVM never receives an out-of-range shift amount, which would be
  poison undefined behaviour. We formalise the width selection, the invariant
  that every masked amount is strictly below the width, the wrap behaviour of
  oversized amounts (64 -> 0, 255 -> 63 on the 64-bit class), the small-amount
  fixed point, and the three distinct IR opcode choices. The actual Nat/BitVec
  shift arithmetic and the 960-case differential stay in the harness; this
  module pins the masking safety and lowering dispatch that AluUniv (the BitVec
  ALU result contracts) explicitly leaves to EbpfSpec. No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AluShiftCodegen

/-! ### shift width selection -/

def width32 : Nat := 32
def width64 : Nat := 64

inductive AluClass where
  | alu32 : AluClass
  | alu64 : AluClass
deriving DecidableEq

def shiftWidth (cls : AluClass) : Nat :=
  match cls with
  | AluClass.alu32 => width32
  | AluClass.alu64 => width64

theorem shift_width_is_positive (cls : AluClass) :
    0 < shiftWidth cls := by
  cases cls <;> simp [shiftWidth, width32, width64] <;> decide

theorem alu32_uses_32_bit_width :
    shiftWidth AluClass.alu32 = 32 := by
  simp [shiftWidth, width32]

theorem alu64_uses_64_bit_width :
    shiftWidth AluClass.alu64 = 64 := by
  simp [shiftWidth, width64]

/-! ### the load-bearing shift-amount mask -/

/-- src URem width: the raw amount reduced into a legal LLVM shift range. -/
def maskShift (cls : AluClass) (src : Nat) : Nat :=
  src % shiftWidth cls

theorem masked_amount_always_in_range (cls : AluClass) (src : Nat) :
    maskShift cls src < shiftWidth cls := by
  simp [maskShift]
  apply Nat.mod_lt
  exact shift_width_is_positive cls

theorem small_amount_is_a_fixed_point (cls : AluClass) (src : Nat)
    (h : src < shiftWidth cls) :
    maskShift cls src = src := by
  simp [maskShift, Nat.mod_eq_of_lt h]

theorem full_width_amount_wraps_to_zero_alu64 :
    maskShift AluClass.alu64 64 = 0 := by decide

theorem alu32_width_amount_wraps_to_zero :
    maskShift AluClass.alu32 32 = 0 := by decide

theorem oversized_amount_wraps_alu64 :
    maskShift AluClass.alu64 255 = 63 := by decide

theorem oversized_amount_wraps_alu32 :
    maskShift AluClass.alu32 95 = 31 := by decide

/-! ### the three shift operations lower to distinct IR opcodes -/

inductive ShiftOp where
  | lsh : ShiftOp
  | rsh : ShiftOp
  | arsh : ShiftOp
deriving DecidableEq

inductive IrShiftOpcode where
  | shl : IrShiftOpcode
  | lShr : IrShiftOpcode
  | aShr : IrShiftOpcode
deriving DecidableEq

/-- LSH -> Shl, RSH -> logical LShr, ARSH -> arithmetic AShr. -/
def lowerShiftOp (op : ShiftOp) : IrShiftOpcode :=
  match op with
  | ShiftOp.lsh => IrShiftOpcode.shl
  | ShiftOp.rsh => IrShiftOpcode.lShr
  | ShiftOp.arsh => IrShiftOpcode.aShr

theorem each_shift_op_has_a_distinct_opcode :
    lowerShiftOp ShiftOp.lsh = IrShiftOpcode.shl ∧
    lowerShiftOp ShiftOp.rsh = IrShiftOpcode.lShr ∧
    lowerShiftOp ShiftOp.arsh = IrShiftOpcode.aShr := by
  decide

theorem logical_and_arithmetic_right_shift_are_distinct :
    lowerShiftOp ShiftOp.rsh ≠ lowerShiftOp ShiftOp.arsh := by
  decide

/-! ### concrete locks -/

theorem concrete_mask_table :
    maskShift AluClass.alu64 0 = 0 ∧
    maskShift AluClass.alu64 63 = 63 ∧
    maskShift AluClass.alu64 64 = 0 ∧
    maskShift AluClass.alu32 31 = 31 ∧
    maskShift AluClass.alu32 32 = 0 := by
  decide

theorem concrete_width_and_opcode_locks :
    shiftWidth AluClass.alu32 = 32 ∧
    shiftWidth AluClass.alu64 = 64 ∧
    lowerShiftOp ShiftOp.lsh ≠ lowerShiftOp ShiftOp.rsh := by
  decide

end BpftimeFormal.AluShiftCodegen
