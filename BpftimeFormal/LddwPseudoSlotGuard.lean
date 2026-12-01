/-
  BpftimeFormal.LddwPseudoSlotGuard - the kernel valid_offsets invariant that a
  control-transfer target can never land on an LDDW pseudo slot.

  Source audit: results/llvmbpf-control-transfer-guard-matrix-20261129.md and
  results/llvmbpf-lddw-pseudo-jumptarget-finding-20261129.md (a proven llvmbpf
  defect: 33/33 branches plus a negative gate diverge because llvmbpf has no
  predecessor-LDDW check, while the kernel valid_offsets / bpf_check_cfg
  "jump into the middle of ldimm64" check rejects such targets, independently
  proven sound on 40,402 programs with 3,096 false accepts when removed). LDDW is
  the only two-slot instruction: the main slot at pc carries opcode 0x18 and the
  following slot at pc+1 is a pseudo slot, not an instruction start, so any jump
  or call whose target t satisfies code[t-1] == 0x18 must be rejected. This is
  distinct from LddwImmReconstruction (the lo/hi value assembly and pc+=2),
  JmpOffset (the target value arithmetic and [0,len) bounds) and InsnArrayBounds
  (the instruction-array map lookup index). We model the program as a pc ->
  opcode function (the kernel code[] array) and prove the guard: pc 0 is never a
  pseudo slot, an LDDW predecessor makes the next pc a rejected pseudo slot, both
  pseudo-slot and out-of-range targets fail validJumpTarget, an LDDW main slot
  itself is a valid target, with concrete decide locks. The LLVM block lowering
  and the local-call dynamic residuals stay in the integration layer; no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LddwPseudoSlotGuard

/-! ### the LDDW opcode and the pseudo-slot predecessor test -/

def lddwOpcode : Nat := 0x18

/-- A pc is an LDDW pseudo slot when it has a predecessor and that predecessor is
    an LDDW main slot; pc 0 has no predecessor so it is never a pseudo slot. -/
def isPseudoSlot (code : Nat → Nat) (pc : Nat) : Bool :=
  if pc = 0 then false else code (pc - 1) == lddwOpcode

theorem pc_zero_is_never_a_pseudo_slot (code : Nat → Nat) :
    isPseudoSlot code 0 = false := by
  simp [isPseudoSlot]

theorem lddw_predecessor_marks_next_pc_pseudo (code : Nat → Nat) (pc : Nat)
    (hpos : pc > 0) (hop : code (pc - 1) = lddwOpcode) :
    isPseudoSlot code pc = true := by
  have hnz : pc ≠ 0 := by omega
  simp [isPseudoSlot, hnz, hop]

/-- An LDDW main slot at pc makes pc+1 its pseudo slot, but the main slot itself
    is a legal instruction start. -/
theorem main_slot_makes_successor_pseudo (code : Nat → Nat) (pc : Nat)
    (hlddw : code pc = lddwOpcode) :
    isPseudoSlot code (pc + 1) = true := by
  simp [isPseudoSlot, hlddw]

/-! ### the valid control-transfer target gate -/

/-- valid_offsets: in range and not an LDDW pseudo slot. -/
def validJumpTarget (code : Nat → Nat) (len pc : Nat) : Bool :=
  inRange len pc && !isPseudoSlot code pc

theorem pseudo_slot_target_is_rejected (code : Nat → Nat) (len pc : Nat)
    (h : isPseudoSlot code pc = true) :
    validJumpTarget code len pc = false := by
  simp [validJumpTarget, h]

theorem out_of_range_target_is_rejected (code : Nat → Nat) (len pc : Nat)
    (h : inRange len pc = false) :
    validJumpTarget code len pc = false := by
  simp [validJumpTarget, h]

theorem in_range_non_pseudo_target_is_accepted (code : Nat → Nat)
    (len pc : Nat) (hr : inRange len pc = true)
    (hp : isPseudoSlot code pc = false) :
    validJumpTarget code len pc = true := by
  simp [validJumpTarget, hr, hp]

theorem accepted_target_is_in_range (code : Nat → Nat) (len pc : Nat)
    (h : validJumpTarget code len pc = true) :
    inRange len pc = true := by
  have hand : (inRange len pc && !isPseudoSlot code pc) = true := by
    simpa [validJumpTarget] using h
  exact (Bool.and_eq_true _ _).mp hand |>.1

/-! ### concrete program and decide locks -/

/-- code[0] = LDDW, code[1] its pseudo slot, code[2] a normal instruction. -/
def sampleCode : Nat → Nat
  | 0 => 0x18
  | 1 => 0x00
  | 2 => 0xbf
  | _ => 0x95

theorem concrete_pseudo_slot_target_rejected :
    isPseudoSlot sampleCode 1 = true ∧
    validJumpTarget sampleCode 3 1 = false := by
  decide

theorem concrete_lddw_main_slot_is_valid :
    validJumpTarget sampleCode 3 0 = true := by
  decide

theorem concrete_normal_instruction_target_valid :
    validJumpTarget sampleCode 3 2 = true := by
  decide

theorem concrete_out_of_range_target_rejected :
    validJumpTarget sampleCode 3 5 = false := by
  decide

end BpftimeFormal.LddwPseudoSlotGuard
