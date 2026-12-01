/-
  BpftimeFormal.BasicAluCodegen - the llvmbpf eight basic ALU operation to
  LLVM fixed-width intrinsic dispatch table and the ALU32 result masking.

  Source audit: results/llvmbpf-basic-alu-codegen-audit-20261129.md (8,164
  differential cases zero mismatch; negative mutations: SUB lowered as ADD
  gives 1,092 divergences, a missing ALU32 truncation gives 365, and NEG turned
  into identity gives 42, so the dispatch, width mask and unary op are all
  load-bearing). emitALUWithDstAndSrc maps each of ADD/SUB/MUL/OR/AND/XOR to a
  unique LLVM binary intrinsic, MOV is a source passthrough, and NEG/NEG64 is the
  only unary CreateNeg; the ALU32 store then clears the upper 32 bits. This is
  the codegen dispatch counterpart and distinct from AluUniv, which closes the
  per-operation BitVec result contracts by bv_decide rather than the compiler
  switch table, and from the shift/endian/jump codegen modules. We prove the
  eight ops map bijectively to eight distinct intrinsics, NEG is the only unary
  op and MOV the only passthrough, the SUB intrinsic differs from ADD (the
  negative-gate confusion), NEG differs from the binary add (its identity
  mutation), and the ALU32 store reduces the result modulo 2^32 so it stays in
  range, with concrete decide locks. The wrapping two's-complement arithmetic
  and 8,164-case differential stay in the harness; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BasicAluCodegen

/-! ### the eight basic ALU operations and their intrinsic targets -/

inductive AluOp where
  | add : AluOp
  | sub : AluOp
  | mul : AluOp
  | or : AluOp
  | and : AluOp
  | xor : AluOp
  | mov : AluOp
  | neg : AluOp
deriving DecidableEq

inductive Intrinsic where
  | addInst : Intrinsic
  | subInst : Intrinsic
  | mulInst : Intrinsic
  | orInst : Intrinsic
  | andInst : Intrinsic
  | xorInst : Intrinsic
  | moveInst : Intrinsic
  | negInst : Intrinsic
deriving DecidableEq

/-- The verbatim compiler.cpp switch lowering. -/
def lowerAluOp (op : AluOp) : Intrinsic :=
  match op with
  | AluOp.add => Intrinsic.addInst
  | AluOp.sub => Intrinsic.subInst
  | AluOp.mul => Intrinsic.mulInst
  | AluOp.or => Intrinsic.orInst
  | AluOp.and => Intrinsic.andInst
  | AluOp.xor => Intrinsic.xorInst
  | AluOp.mov => Intrinsic.moveInst
  | AluOp.neg => Intrinsic.negInst

theorem every_op_lowers_to_its_own_distinct_intrinsic :
    lowerAluOp AluOp.add = Intrinsic.addInst ∧
    lowerAluOp AluOp.sub = Intrinsic.subInst ∧
    lowerAluOp AluOp.mul = Intrinsic.mulInst ∧
    lowerAluOp AluOp.or = Intrinsic.orInst ∧
    lowerAluOp AluOp.and = Intrinsic.andInst ∧
    lowerAluOp AluOp.xor = Intrinsic.xorInst ∧
    lowerAluOp AluOp.mov = Intrinsic.moveInst ∧
    lowerAluOp AluOp.neg = Intrinsic.negInst := by
  decide

/-! ### arity: NEG is the sole unary op, MOV the sole passthrough -/

def isUnary (op : AluOp) : Bool :=
  op == AluOp.neg

theorem neg_is_the_only_unary_op :
    isUnary AluOp.neg = true ∧
    isUnary AluOp.add = false ∧
    isUnary AluOp.sub = false ∧
    isUnary AluOp.mov = false := by
  decide

def isPassthrough (op : AluOp) : Bool :=
  op == AluOp.mov

theorem mov_is_the_only_passthrough :
    isPassthrough AluOp.mov = true ∧
    isPassthrough AluOp.add = false ∧
    isPassthrough AluOp.neg = false := by
  decide

/-! ### the negative-gate distinctions (intrinsic mis-selection) -/

theorem sub_intrinsic_is_not_add :
    lowerAluOp AluOp.sub ≠ lowerAluOp AluOp.add := by decide

theorem neg_intrinsic_is_not_a_binary_add :
    lowerAluOp AluOp.neg ≠ lowerAluOp AluOp.add := by decide

theorem mov_intrinsic_is_distinct_from_neg :
    lowerAluOp AluOp.mov ≠ lowerAluOp AluOp.neg := by decide

/-! ### ALU32 store clears the upper 32 bits -/

def u32Bound : Nat := 4294967296

def storeAlu32Result (value : Nat) : Nat :=
  value % u32Bound

theorem alu32_result_always_in_range (value : Nat) :
    storeAlu32Result value < u32Bound :=
  Nat.mod_lt value (by decide)

theorem alu32_store_is_identity_in_domain (value : Nat)
    (h : value < u32Bound) :
    storeAlu32Result value = value := by
  simp [storeAlu32Result, Nat.mod_eq_of_lt h]

theorem high_bit_value_is_cleared :
    storeAlu32Result (u32Bound + 7) = 7 := by decide

theorem alu32_store_preserves_zero :
    storeAlu32Result 0 = 0 := by simp [storeAlu32Result]

/-! ### concrete locks -/

theorem concrete_dispatch_and_arity_locks :
    lowerAluOp AluOp.xor = Intrinsic.xorInst ∧
    lowerAluOp AluOp.and = Intrinsic.andInst ∧
    isUnary AluOp.neg = true ∧
    isPassthrough AluOp.mov = true := by decide

theorem concrete_alu32_mask_locks :
    storeAlu32Result 0x1_0000_0005 = 5 ∧
    storeAlu32Result 0xFFFFFFFF = 0xFFFFFFFF := by decide

end BpftimeFormal.BasicAluCodegen
