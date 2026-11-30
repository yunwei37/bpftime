/-
  BpftimeFormal.HelperAbiMapping - the llvmbpf helper call-convention register
  mapping and the tail_call dual-mode specialization decision.

  Source audit: results/llvmbpf-helper-abi-audit-20261129.md (68 checks,
  HELPER_ABI_HOLD; negative mutations MUT1/MUT2 both fail, so the gate has
  discriminating power). emitExtFuncCall (compiler_utils.cpp) lowers a BPF
  helper call by loading the five call arguments from input registers r1..r5 in
  order and storing the result into r0. The one special helper is tail_call
  (id 12): in kernel mode the verifier models it RET_VOID so the r0 store is
  skipped, while in user mode it additionally branches to the exit block. We
  formalise the frozen register convention - the five argument positions are a
  bijection onto r1..r5 disjoint from the r0 return register - and the exact
  tail_call truth table for both modes, including that every non-tail helper
  always stores r0 and never branches to exit. The LLVM CreateCall / extFunc
  symbol resolution stays in the integration layer; this is the pure decision.
  Distinct from TailCallGuard (the kernel bpf_tail_call fail-soft depth/index
  guards). No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HelperAbiMapping

/-! ### the frozen BPF helper register convention -/

/-- Call argument position i (0..4) reads input register r(i+1). -/
def argReg (pos : Nat) : Nat :=
  pos + 1

/-- The helper return value lands in r0. -/
def returnReg : Nat :=
  0

theorem five_arguments_cover_r1_to_r5 :
    [argReg 0, argReg 1, argReg 2, argReg 3, argReg 4] = [1, 2, 3, 4, 5] := by
  decide

theorem argument_registers_are_distinct :
    argReg 0 ≠ argReg 1 ∧ argReg 1 ≠ argReg 2 ∧ argReg 2 ≠ argReg 3 ∧
    argReg 3 ≠ argReg 4 := by
  decide

theorem return_register_is_not_an_input :
    returnReg ≠ argReg 0 ∧ returnReg ≠ argReg 1 ∧ returnReg ≠ argReg 2 ∧
    returnReg ≠ argReg 3 ∧ returnReg ≠ argReg 4 := by
  decide

theorem argument_register_in_range (pos : Nat) (h : pos < 5) :
    0 < argReg pos ∧ argReg pos ≤ 5 := by
  have hp : pos < 5 := h
  omega

/-! ### the tail_call specialization (helper id 12) -/

def tailCallId : Nat :=
  12

def isTailCall (id : Nat) : Bool :=
  id == tailCallId

inductive Mode where
  | kernel : Mode
  | user : Mode
deriving DecidableEq

/-- r0 is stored unless this is a kernel-mode tail call (RET_VOID modeling). -/
def storeR0 (id : Nat) (mode : Mode) : Bool :=
  ¬ (isTailCall id && mode == Mode.kernel)

/-- Only a user-mode tail call adds the branch to the exit block. -/
def branchExit (id : Nat) (mode : Mode) : Bool :=
  isTailCall id && mode == Mode.user

/-! ### non-tail helpers always store r0 and never branch to exit -/

theorem non_tail_helper_always_stores (id : Nat)
    (h : isTailCall id = false) (mode : Mode) :
    storeR0 id mode = true := by
  simp [storeR0, h]

theorem non_tail_helper_never_branches (id : Nat)
    (h : isTailCall id = false) (mode : Mode) :
    branchExit id mode = false := by
  simp [branchExit, h]

/-! ### the exact tail_call truth table for each mode -/

theorem tail_call_in_kernel_skips_store_and_branch :
    storeR0 tailCallId Mode.kernel = false ∧
    branchExit tailCallId Mode.kernel = false := by
  decide

theorem tail_call_in_user_stores_and_branches :
    storeR0 tailCallId Mode.user = true ∧
    branchExit tailCallId Mode.user = true := by
  decide

theorem store_skipped_exactly_for_kernel_tail_call (id : Nat) (mode : Mode) :
    storeR0 id mode = false ↔ (isTailCall id && mode == Mode.kernel) := by
  simp [storeR0] <;> cases mode <;> simp

theorem exit_branch_exactly_for_user_tail_call (id : Nat) (mode : Mode) :
    branchExit id mode = true ↔ (isTailCall id && mode == Mode.user) := by
  simp [branchExit] <;> cases mode <;> simp

/-! ### the two mode decisions are mutually exclusive -/

theorem store_and_branch_decisions_exclusive (id : Nat) (mode : Mode) :
    ¬ (storeR0 id mode = false ∧ branchExit id mode = true) := by
  cases mode <;> simp [storeR0, branchExit] <;> omega

/-! ### concrete locks -/

theorem concrete_mapping_locks :
    argReg 0 = 1 ∧ argReg 4 = 5 ∧ returnReg = 0 ∧
    isTailCall 12 = true ∧ isTailCall 11 = false := by
  decide

theorem concrete_truth_table_locks :
    storeR0 12 Mode.kernel = false ∧
    branchExit 12 Mode.kernel = false ∧
    storeR0 12 Mode.user = true ∧
    branchExit 12 Mode.user = true ∧
    storeR0 1 Mode.kernel = true ∧
    branchExit 1 Mode.user = false := by
  decide

end BpftimeFormal.HelperAbiMapping
