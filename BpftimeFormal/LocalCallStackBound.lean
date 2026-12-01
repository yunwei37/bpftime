/-
  BpftimeFormal.LocalCallStackBound - the llvmbpf local BPF-to-BPF call target
  range gate and the runtime call-stack slot/depth bound.

  Source audit: results/llvmbpf-call-bound-20261129.md (1,150 checks,
  target_bad = 0 and depth_bad = 0; negative mutations: dropping the negative
  target lower bound accepts a negative PC and relaxing the depth cap from 64 to
  65 both fail, so the gates are load-bearing). In kernel-compatible mode a
  local call computes target_pc = pc + 1 + imm as a signed i64 and rejects it
  unless 0 <= target_pc < num_insts. In non-kernel mode every local call pushes
  five pointer slots (return address plus r6..r9) onto a callStack of capacity
  CALL_STACK_SIZE * 5 = 320, so the nesting depth is capped at 64: depth 64
  fills the stack exactly while depth 65 needs 325 slots and overflows. This is
  distinct from TailCallGuard (the kernel bpf_tail_call fail-soft MAX_TAIL_CALL_CNT
  = 33 path), FrameDepth (the verifier's static longest-path call-graph bound)
  and JmpOffset (jump-target arithmetic), and covers the runtime stack slot
  accounting plus the signed target range. Function-pointer CreateCall emission
  and r6-r9 save/restore machine code stay in the LLVM integration layer; no
  Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LocalCallStackBound

/-! ### call-stack slot accounting and the depth-64 cap -/

def slotsPerFrame : Nat := 5
def callStackCapacity : Nat := 320
def maxCallDepth : Nat := 64

/-- Each local call pushes five pointer slots. -/
def stackSlotsUsed (callCount : Nat) : Nat :=
  callCount * slotsPerFrame

theorem capacity_is_five_times_the_max_depth :
    callStackCapacity = maxCallDepth * slotsPerFrame := by decide

theorem max_depth_fills_the_stack_exactly :
    stackSlotsUsed maxCallDepth = callStackCapacity := by
  simp [stackSlotsUsed, callStackCapacity, maxCallDepth, slotsPerFrame]

theorem depth_within_capacity_is_accepted (d : Nat)
    (h : d ≤ maxCallDepth) :
    stackSlotsUsed d ≤ callStackCapacity := by
  have hmul : d * slotsPerFrame ≤ maxCallDepth * slotsPerFrame :=
    Nat.mul_le_mul_right slotsPerFrame h
  simpa [stackSlotsUsed, capacity_is_five_times_the_max_depth] using hmul

theorem one_past_max_depth_overflows :
    stackSlotsUsed (maxCallDepth + 1) > callStackCapacity := by
  simp [stackSlotsUsed, callStackCapacity, maxCallDepth, slotsPerFrame] <;> decide

theorem slot_count_grows_per_call (d : Nat) :
    stackSlotsUsed (d + 1) = stackSlotsUsed d + slotsPerFrame := by
  simp [stackSlotsUsed, Nat.mul_add, Nat.mul_one]

theorem concrete_depth_boundary :
    stackSlotsUsed 64 = 320 ∧
    stackSlotsUsed 65 = 325 ∧
    64 ≤ maxCallDepth ∧
    ¬ (65 ≤ maxCallDepth) := by
  decide

/-! ### the signed local-call target range gate -/

/-- target_pc = pc + 1 + imm as a signed i64. -/
def localCallTarget (pc imm : Int) : Int :=
  pc + 1 + imm

def targetInRange (target numInsts : Int) : Bool :=
  0 ≤ target && target < numInsts

theorem negative_target_is_rejected (numInsts pc imm : Int)
    (h : localCallTarget pc imm < 0) :
    targetInRange (localCallTarget pc imm) numInsts = false := by
  have hn : ¬ (0 ≤ localCallTarget pc imm) := by omega
  simp [targetInRange] <;> omega

theorem target_at_or_beyond_end_is_rejected (numInsts pc imm : Int)
    (h : localCallTarget pc imm ≥ numInsts) :
    targetInRange (localCallTarget pc imm) numInsts = false := by
  simp [targetInRange, h] <;> omega

theorem in_range_target_is_accepted (numInsts target : Int)
    (h0 : 0 ≤ target) (h1 : target < numInsts) :
    targetInRange target numInsts = true := by
  simp [targetInRange, h0, h1]

theorem accepted_target_is_in_range (numInsts target : Int)
    (h : targetInRange target numInsts = true) :
    0 ≤ target ∧ target < numInsts := by
  simp [targetInRange] at h <;> exact (Bool.and_eq_true _ _).mp h

theorem concrete_target_arithmetic :
    localCallTarget 0 (-1) = 0 ∧
    localCallTarget 5 3 = 9 ∧
    localCallTarget 0 9 = 10 := by decide

theorem concrete_target_gate_locks :
    targetInRange 9 10 = true ∧
    targetInRange 10 10 = false ∧
    targetInRange (-1) 10 = false := by decide

end BpftimeFormal.LocalCallStackBound
