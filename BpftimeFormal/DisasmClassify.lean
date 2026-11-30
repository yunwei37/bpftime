/-
  BpftimeFormal.DisasmClassify - the BPF v4 disassembler instruction-
  classification predicates from kernel/bpf/disasm.c and their mutual
  exclusion.

  Source audit: results/disasm-predicates-20261129.md (negative; 3075 checks,
  zero mismatch and zero overlap against the frozen bpf-instruction-set.rst
  ABI). The disassembler decides how the new v4 forms are interpreted through
  four self-contained pure predicates. We model the frozen encoding constants
  (DIV 0x30, MOD 0x90, MOV 0xb0, the ALU64|MOV|X code 0xbf, ADDR_SPACE_CAST 1,
  ADDR_PERCPU -1), the BPF_OP nibble mask, and prove that the predicates are
  mutually exclusive even where they share the MOV operation nibble (the signed
  `off` values keep them apart), that each fires on its documented encoding, and
  that an unlisted `off` is classified by none. The string printing path and the
  excluded hmul op are out of scope; no constant is guessed and no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DisasmClassify

/-! ### frozen ABI constants and the BPF_OP nibble mask -/

def bpfDIV : Nat := 0x30
def bpfMOD : Nat := 0x90
def bpfMOV : Nat := 0xb0
/-- BPF_ALU64 | BPF_MOV | BPF_X. -/
def aluMovXCode : Nat := 0xbf
def addrSpaceCast : Int := 1
def addrPercpu : Int := -1

/-- BPF_OP(code) = code & 0xf0: clearing the low four bits. For a natural code
    this equals (code / 16) * 16. -/
def bpfOp (code : Nat) : Nat :=
  (code / 16) * 16

theorem aluMovX_shares_mov_nibble :
    bpfOp aluMovXCode = bpfMOV := by
  decide

/-! ### the four verbatim classification predicates -/

/-- disasm.c is_sdiv_smod. -/
def isSdivSmod (code : Nat) (off : Int) : Bool :=
  ((bpfOp code == bpfDIV) || (bpfOp code == bpfMOD)) && off == 1

/-- disasm.c is_movsx: MOV with a sign-extension width of 8, 16 or 32. -/
def isMovsx (code : Nat) (off : Int) : Bool :=
  bpfOp code == bpfMOV && (off == 8 || off == 16 || off == 32)

/-- disasm.c is_addr_space_cast. -/
def isAddrSpaceCast (code : Nat) (off : Int) : Bool :=
  code == aluMovXCode && off == addrSpaceCast

/-- disasm.c is_mov_percpu_addr. -/
def isMovPercpuAddr (code : Nat) (off : Int) : Bool :=
  code == aluMovXCode && off == addrPercpu

/-! ### positive classification on the documented encodings -/

theorem sdiv_smod_fires_on_div_nibble (code : Nat)
    (h : bpfOp code = bpfDIV) :
    isSdivSmod code 1 = true := by
  simp [isSdivSmod, h]

theorem sdiv_smod_fires_on_mod_nibble (code : Nat)
    (h : bpfOp code = bpfMOD) :
    isSdivSmod code 1 = true := by
  simp [isSdivSmod, h]

theorem movsx_fires_on_its_widths (code : Nat)
    (h : bpfOp code = bpfMOV) (off : Int)
    (hw : off = 8 ∨ off = 16 ∨ off = 32) :
    isMovsx code off = true := by
  rcases hw with (hw | hw | hw) <;> simp [isMovsx, h, hw]

theorem addr_space_cast_fires (code : Nat) (off : Int)
    (hc : code = aluMovXCode) (ho : off = addrSpaceCast) :
    isAddrSpaceCast code off = true := by
  simp [isAddrSpaceCast, hc, ho]

theorem percpu_addr_fires (code : Nat) (off : Int)
    (hc : code = aluMovXCode) (ho : off = addrPercpu) :
    isMovPercpuAddr code off = true := by
  simp [isMovPercpuAddr, hc, ho]

/-! ### an unlisted encoding is rejected by every predicate -/

/-- On the shared ALU64 MOV X code, an `off` that is none of the documented
    special values triggers neither MOV-family predicate. -/
theorem unlisted_off_not_mov_family (off : Int)
    (h : off ≠ 1 ∧ off ≠ -1 ∧ off ≠ 8 ∧ off ≠ 16 ∧ off ≠ 32) :
    isAddrSpaceCast aluMovXCode off = false ∧
    isMovPercpuAddr aluMovXCode off = false ∧
    isMovsx aluMovXCode off = false := by
  simp [isAddrSpaceCast, isMovPercpuAddr, isMovsx, bpfOp, bpfMOV,
    aluMovXCode, addrSpaceCast, addrPercpu] <;> omega

/-! ### cross-predicate mutual exclusion (no ambiguous classification) -/

/-- addr-space-cast (off 1) and percpu (off -1) cannot both hold. -/
theorem cast_and_percpu_exclusive (code : Nat) (off : Int) :
    ¬ (isAddrSpaceCast code off && isMovPercpuAddr code off) := by
  simp [isAddrSpaceCast, isMovPercpuAddr, addrSpaceCast, addrPercpu,
    aluMovXCode] <;> omega

/-- MOVSX and addr-space-cast are disjoint even though code 0xbf has the MOV
    operation nibble: their `off` sets {8,16,32} and {1} do not overlap. -/
theorem movsx_and_cast_exclusive (code : Nat) (off : Int) :
    ¬ (isMovsx code off && isAddrSpaceCast code off) := by
  simp [isMovsx, isAddrSpaceCast, bpfOp, bpfMOV, aluMovXCode,
    addrSpaceCast] <;> omega

/-- MOVSX and percpu are disjoint by the same `off` separation. -/
theorem movsx_and_percpu_exclusive (code : Nat) (off : Int) :
    ¬ (isMovsx code off && isMovPercpuAddr code off) := by
  simp [isMovsx, isMovPercpuAddr, bpfOp, bpfMOV, aluMovXCode,
    addrPercpu] <;> omega

/-- The DIV/MOD family never shares an encoding with the MOV family because the
    operation nibbles differ. -/
theorem sdiv_smod_and_movsx_exclusive (code : Nat) (off : Int) :
    ¬ (isSdivSmod code off && isMovsx code off) := by
  simp [isSdivSmod, isMovsx, bpfOp, bpfDIV, bpfMOD] <;> omega

theorem sdiv_smod_and_cast_exclusive (code : Nat) (off : Int) :
    ¬ (isSdivSmod code off && isAddrSpaceCast code off) := by
  simp [isSdivSmod, isAddrSpaceCast, bpfOp, bpfDIV, bpfMOD,
    aluMovXCode, addrSpaceCast] <;> omega

theorem sdiv_smod_and_percpu_exclusive (code : Nat) (off : Int) :
    ¬ (isSdivSmod code off && isMovPercpuAddr code off) := by
  simp [isSdivSmod, isMovPercpuAddr, bpfOp, bpfDIV, bpfMOD,
    aluMovXCode, addrPercpu] <;> omega

/-! ### concrete locks against the frozen ABI values -/

theorem concrete_classification_locks :
    isSdivSmod 0x30 1 = true ∧
    isSdivSmod 0x90 1 = true ∧
    isMovsx 0xbf 16 = true ∧
    isAddrSpaceCast 0xbf 1 = true ∧
    isMovPercpuAddr 0xbf (-1) = true := by
  decide

theorem concrete_negative_locks :
    isMovsx 0xbf 1 = false ∧
    isAddrSpaceCast 0xbf (-1) = false ∧
    isMovPercpuAddr 0xbf 1 = false ∧
    isSdivSmod 0xb0 1 = false := by
  decide

end BpftimeFormal.DisasmClassify
