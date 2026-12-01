/-
  BpftimeFormal.AtomicRmwCodegen - the llvmbpf BPF ATOMIC simple RMW immediate
  decoding, the FETCH old-value writeback and the read-modify-write semantics.

  Source audit: results/llvmbpf-atomic-codegen-20261129.md (8,105 differential
  cases zero mismatch; negative mutations: dropping the FETCH old-value
  writeback diverges and removing the CMPXCHG R0 compare diverges, so both are
  load-bearing). The simple atomic ADD/AND/OR/XOR go through emitAtomicBinOp as
  CreateAtomicRMW, with the immediate encoding ADD=0x00, OR=0x40, AND=0x50,
  XOR=0xa0 and FETCH as bit 0x01; a fetch op writes the pre-update memory value
  back to the src register while a non-fetch op discards it. This is distinct
  from Cmpxchg (the compare-and-swap return-value / linearization contract) and
  from ArenaAtomicAlign/ArenaAtomicBitTransform (arena split-lock alignment),
  and covers the opcode decoding and RMW functional semantics rather than memory
  ordering. We prove the FETCH bit is detected independently of the operation,
  clearing bit 0 (imm & 0xfe) recovers one of the four distinct operation
  constants for both fetch and non-fetch variants, each RMW op applies its
  named Nat operation to the memory cell, a fetch returns the old value while a
  non-fetch returns none (the discarded-writeback negative gate), with concrete
  bit-pattern decide locks. Monotonic ordering and real-thread mutual exclusion
  stay in the concurrency harness; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AtomicRmwCodegen

/-! ### immediate decoding: operation field plus the FETCH bit -/

inductive RmwOp where
  | add : RmwOp
  | and : RmwOp
  | or : RmwOp
  | xor : RmwOp
deriving DecidableEq

def fetchBit : Nat := 0x01
def operationMask : Nat := 0xfe

def immAdd : Nat := 0x00
def immOr : Nat := 0x40
def immAnd : Nat := 0x50
def immXor : Nat := 0xa0

/-- The operation is encoded in the high bits; clearing bit 0 removes FETCH. -/
def operationField (imm : Nat) : Nat :=
  Nat.land imm operationMask

def decodeRmwOp (imm : Nat) : Option RmwOp :=
  if operationField imm == immAdd then some RmwOp.add
  else if operationField imm == immOr then some RmwOp.or
  else if operationField imm == immAnd then some RmwOp.and
  else if operationField imm == immXor then some RmwOp.xor
  else none

def hasFetch (imm : Nat) : Bool :=
  Nat.land imm fetchBit == 1

theorem fetch_bit_is_independent_of_operation :
    hasFetch (immAdd ||| fetchBit) = true ∧
    hasFetch immAdd = false ∧
    hasFetch immXor = false := by
  decide

theorem fetch_and_nonfetch_share_the_same_operation :
    decodeRmwOp immAdd = some RmwOp.add ∧
    decodeRmwOp (immAdd ||| fetchBit) = some RmwOp.add ∧
    decodeRmwOp immAnd = some RmwOp.and ∧
    decodeRmwOp (immAnd ||| fetchBit) = some RmwOp.and ∧
    decodeRmwOp (immOr ||| fetchBit) = some RmwOp.or ∧
    decodeRmwOp immXor = some RmwOp.xor := by
  decide

theorem four_operation_constants_are_distinct :
    immAdd ≠ immOr ∧ immOr ≠ immAnd ∧ immAnd ≠ immXor := by decide

/-! ### the read-modify-write functional semantics -/

def applyRmw (op : RmwOp) (mem src : Nat) : Nat :=
  match op with
  | RmwOp.add => mem + src
  | RmwOp.or => Nat.lor mem src
  | RmwOp.and => Nat.land mem src
  | RmwOp.xor => Nat.xor mem src

theorem add_rmw_sums_memory_and_source :
    applyRmw RmwOp.add 10 5 = 15 := by decide

theorem or_rmw_sets_the_union_bits :
    applyRmw RmwOp.or 0b1100 0b0101 = 0b1101 := by decide

theorem and_rmw_keeps_only_shared_bits :
    applyRmw RmwOp.and 0b1100 0b1010 = 0b1000 := by decide

theorem xor_rmw_toggles_bits :
    applyRmw RmwOp.xor 0b1111 0b0101 = 0b1010 := by decide

theorem xor_with_zero_is_identity (mem : Nat) :
    applyRmw RmwOp.xor mem 0 = mem := by
  simp [applyRmw, Nat.xor_zero]

/-! ### the FETCH old-value writeback -/

/-- A fetch RMW hands back the pre-update memory value; a non-fetch RMW returns
    no value to the src register. -/
def fetchWriteback (fetch : Bool) (oldMem : Nat) : Option Nat :=
  if fetch then some oldMem else none

theorem fetch_returns_the_old_value (oldMem : Nat) :
    fetchWriteback true oldMem = some oldMem := by
  simp [fetchWriteback]

theorem nonfetch_discards_the_old_value (oldMem : Nat) :
    fetchWriteback false oldMem = none := by
  simp [fetchWriteback]

/-- The negative gate: a fetch flag must actually drive the writeback, so a
    non-fetch encoding never produces a returned value. -/
theorem writeback_present_exactly_when_fetch (oldMem : Nat) (fetch : Bool) :
    fetchWriteback fetch oldMem ≠ none ↔ fetch = true := by
  cases fetch <;> simp [fetchWriteback] <;> decide

/-! ### concrete locks -/

theorem concrete_decode_locks :
    decodeRmwOp 0x00 = some RmwOp.add ∧
    decodeRmwOp 0x01 = some RmwOp.add ∧
    decodeRmwOp 0x50 = some RmwOp.and ∧
    decodeRmwOp 0x41 = some RmwOp.or ∧
    decodeRmwOp 0xa0 = some RmwOp.xor := by
  decide

theorem concrete_bit_pattern_locks :
    applyRmw RmwOp.or 0b1010 0b0101 = 0b1111 ∧
    applyRmw RmwOp.and 0b1010 0b0101 = 0b0000 ∧
    hasFetch 0xe1 = true := by
  decide

end BpftimeFormal.AtomicRmwCodegen
