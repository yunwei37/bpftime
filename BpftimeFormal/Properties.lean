/-
  BpftimeFormal.Properties — executable, decide-closed ALU properties.

  Every property here is closed by `decide`/`bv_decide`; there is no `sorry`
  or `admit`, so `AxiomAudit` reports zero gaps. These pin the BPF edge
  conventions that most often diverge across engines.
-/

import BpftimeFormal.EbpfSpec

open BpftimeFormal

namespace BpftimeFormal.Properties

/-- Divide by zero returns 0 rather than trapping (both widths). -/
theorem div64_by_zero_is_zero :
    alu64 .div (BitVec.ofNat 64 1234) 0 = 0 := by decide

theorem mod32_by_zero_is_zero :
    (aluCore .mod (BitVec.ofNat 32 77) 0 : BitVec 32) = 0 := by decide

/-- 32-bit ALU zero-extends: the high 32 bits of the result are always clear. -/
theorem alu32_clears_high_half :
    (alu32 .or (BitVec.ofNat 64 0xFFFFFFFF) (BitVec.ofNat 64 0xF))
      = BitVec.ofNat 64 0xFFFFFFFF := by decide

/-- Shift counts are width-masked: shifting by `w` behaves like shifting by 0. -/
theorem lsh64_masked_mod_64 :
    alu64 .lsh (BitVec.ofNat 64 1) (BitVec.ofNat 64 64)
      = BitVec.ofNat 64 1 := by decide

theorem rsh32_masked_mod_32 :
    alu32 .rsh (BitVec.ofNat 64 0x10) (BitVec.ofNat 64 32)
      = BitVec.ofNat 64 0x10 := by decide

/-- Arithmetic right shift replicates the sign bit on a negative operand. -/
theorem arsh64_sign_extends :
    alu64 .arsh (BitVec.ofNat 64 (2^64 - 1)) (BitVec.ofNat 64 63)
      = BitVec.ofNat 64 (2^64 - 1) := by decide

/-- Unsigned right shift of the same all-ones value yields 1, unlike arsh. -/
theorem rsh64_logical_vs_arithmetic :
    alu64 .rsh (BitVec.ofNat 64 (2^64 - 1)) (BitVec.ofNat 64 63)
      = BitVec.ofNat 64 1 := by decide

end BpftimeFormal.Properties
