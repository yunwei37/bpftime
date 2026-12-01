/-
  BpftimeFormal.AluEndianBswap - the llvmbpf ALU endian-conversion codegen
  decision and the byte-swap permutation contract.

  Source audit: results/llvmbpf-bswap-codegen-audit-20261129.md (196 legal
  cases zero divergence; a mutation that forces TO_LE to reverse produces 31
  divergences, so the identity branch is really exercised). emitALUEndianConversion
  sets need_reverse = is_alu64 OR (ALU32 AND TO_BE): an ALU64 END op always
  reverses bytes (only TO_BE is encodable for the 64-bit class), an ALU32 TO_BE
  reverses, and an ALU32 TO_LE is the identity on a little-endian host and only
  truncates to the width. The byte swap itself is a deterministic permutation of
  byte positions, so it is its own inverse, preserves length and keeps the same
  byte multiset. We formalise the need_reverse truth table, the byte-sequence
  involution/length/membership properties over core Lists, and executable
  numeric bswap16/bswap32 locks including the audited 0x01020304 value and a
  concrete round trip. The LLVM IR lowering and the 28-input differential stay
  in the C/Python harness; the kernel-lane Endian.lean is a separate project.
  No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AluEndianBswap

/-! ### the need_reverse codegen decision -/

inductive EndianOp where
  | toLE : EndianOp
  | toBE : EndianOp
deriving DecidableEq

inductive AluClass where
  | alu32 : AluClass
  | alu64 : AluClass
deriving DecidableEq

/-- ALU64 END always reverses; ALU32 reverses only for TO_BE. -/
def needReverse (cls : AluClass) (op : EndianOp) : Bool :=
  match cls with
  | AluClass.alu64 => true
  | AluClass.alu32 => op == EndianOp.toBE

theorem alu64_endian_always_reverses (op : EndianOp) :
    needReverse AluClass.alu64 op = true := by
  simp [needReverse]

theorem alu32_to_le_is_identity_path :
    needReverse AluClass.alu32 EndianOp.toLE = false := by
  simp [needReverse]

theorem alu32_to_be_reverses :
    needReverse AluClass.alu32 EndianOp.toBE = true := by
  simp [needReverse]

/-- The decision reverses exactly for the encodable TO_BE cases; the only
    non-reversing legal encoding is ALU32 TO_LE. -/
theorem identity_path_is_only_alu32_to_le (cls : AluClass) (op : EndianOp) :
    needReverse cls op = false ↔
      (cls == AluClass.alu32 && op == EndianOp.toLE) := by
  cases cls <;> cases op <;> simp [needReverse] <;> decide

/-! ### the byte-swap permutation over a byte sequence -/

def bswapBytes (bytes : List Nat) : List Nat :=
  List.reverse bytes

theorem bswap_is_an_involution (l : List Nat) :
    bswapBytes (bswapBytes l) = l := by
  simp [bswapBytes, List.reverse_reverse]

theorem bswap_preserves_length (l : List Nat) :
    (bswapBytes l).length = l.length := by
  simp [bswapBytes]

theorem bswap_preserves_membership (l : List Nat) (x : Nat) :
    x ∈ bswapBytes l ↔ x ∈ l := by
  simp [bswapBytes, List.mem_reverse]

theorem bswap_empty_is_empty :
    bswapBytes [] = [] := by
  simp [bswapBytes]

/-! ### executable numeric bswap for 16/32-bit values -/

def bswap16 (x : Nat) : Nat :=
  (x % 256) * 256 + (x / 256) % 256

def bswap32 (x : Nat) : Nat :=
  (x % 256) * 16777216 +
  ((x / 256) % 256) * 65536 +
  ((x / 65536) % 256) * 256 +
  (x / 16777216) % 256

theorem bswap32_audited_value :
    bswap32 0x01020304 = 0x04030201 := by
  decide

theorem bswap32_round_trip_audited_value :
    bswap32 (bswap32 0x01020304) = 0x01020304 := by
  decide

theorem bswap16_audited_value :
    bswap16 0x0102 = 0x0201 := by
  decide

theorem bswap_zero_is_zero :
    bswap16 0 = 0 ∧ bswap32 0 = 0 := by
  decide

theorem all_byte_pattern_preserved_32 :
    bswap32 0x11223344 = 0x44332211 ∧
    bswap32 0xFFFFFFFF = 0xFFFFFFFF := by
  decide

/-! ### concrete decision locks -/

theorem concrete_decision_table :
    needReverse AluClass.alu64 EndianOp.toBE = true ∧
    needReverse AluClass.alu32 EndianOp.toBE = true ∧
    needReverse AluClass.alu32 EndianOp.toLE = false := by
  decide

theorem concrete_byte_sequence_swap :
    bswapBytes [1, 2, 3, 4] = [4, 3, 2, 1] ∧
    bswapBytes [4, 3, 2, 1] = [1, 2, 3, 4] := by
  decide

end BpftimeFormal.AluEndianBswap
