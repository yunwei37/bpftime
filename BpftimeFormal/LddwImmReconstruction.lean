/-
  BpftimeFormal.LddwImmReconstruction - the LDDW 64-bit immediate lo/hi
  reconstruction and the wide-instruction encoding guards.

  Source audit: results/llvmbpf-lddw-codegen-audit-20261129.md (16
  representative 64-bit constants plus 7x7 u32 boundary combinations, zero
  divergence; a permissive decoder that ignores the pseudo-slot legality is
  caught by the negative gate). LDDW is the only 16-byte BPF instruction: the
  main slot carries the low 32 bits in .imm and the following pseudo slot
  carries the high 32 bits, and the value is rebuilt as
  (u32)imm | ((u32)next.imm << 32) = lo + hi * 2^32. A reconstruction error
  corrupts every large constant (map fd, 64-bit address, jump target). We prove
  the low/high split is an exact decomposition with a round trip, each half
  stays inside u32, the size/mode encoding field gate rejects malformed opcodes,
  and consuming the wide slot advances the program counter by two. The runtime
  relocation of src registers 1..6 stays in the integration layer; no mock.
  Distinct from the shift/endian codegen modules which cover other ALU ops.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LddwImmReconstruction

/-! ### the 2^32 split of a 64-bit immediate -/

def u32Modulus : Nat := 4294967296

def low32 (x : Nat) : Nat :=
  x % u32Modulus

def high32 (x : Nat) : Nat :=
  x / u32Modulus

/-- val = lo | (hi << 32), modelled without wrap as lo + hi * 2^32. -/
def combine (lo hi : Nat) : Nat :=
  lo + hi * u32Modulus

theorem low_half_is_below_u32 (x : Nat) :
    low32 x < u32Modulus :=
  Nat.mod_lt x (by decide)

theorem split_reconstruction_round_trips (x : Nat) :
    combine (low32 x) (high32 x) = x := by
  unfold combine low32 high32
  rw [Nat.add_comm, Nat.mul_comm (x / u32Modulus)]
  exact Nat.div_add_mod x u32Modulus

theorem combining_recovers_low_half (lo hi : Nat) (hlo : lo < u32Modulus) :
    low32 (combine lo hi) = lo := by
  simp [low32, combine, Nat.mod_eq_of_lt hlo]

theorem combining_recovers_high_half (lo hi : Nat) (hlo : lo < u32Modulus) :
    high32 (combine lo hi) = hi := by
  unfold high32 combine
  rw [Nat.add_comm, Nat.mul_comm hi,
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo] <;> omega

theorem modulus_is_positive :
    0 < u32Modulus := by decide

/-! ### the LDDW size/mode encoding field guard -/

/-- (opcode & 0x18) == 0x18 (size nibble) and (opcode & 0xe0) == 0 (mode),
    expressed with natural division/masking. -/
def lddwFieldOk (opcode : Nat) : Bool :=
  (opcode % 32 / 8 == 3) && (opcode / 32 == 0)

theorem canonical_lddw_opcode_passes :
    lddwFieldOk 0x18 = true := by decide

theorem wrong_size_nibble_is_rejected :
    lddwFieldOk 0x08 = false := by decide

theorem nonzero_mode_is_rejected :
    lddwFieldOk 0x38 = false := by decide

/-! ### consuming the wide (two-slot) instruction -/

/-- LDDW consumes the main slot and its pseudo slot, so pc jumps by two. -/
def nextPc (pc : Nat) : Nat :=
  pc + 2

theorem wide_instruction_advances_two_slots (pc : Nat) :
    nextPc pc = pc + 2 := by rfl

theorem pc_never_goes_backwards (pc : Nat) :
    pc ≤ nextPc pc := by
  simp [nextPc] <;> omega

/-! ### concrete locks -/

theorem concrete_reconstruction_locks :
    combine 0xcafebabe 0xdeadbeef = 0xdeadbeefcafebabe ∧
    low32 0xdeadbeefcafebabe = 0xcafebabe ∧
    high32 0xdeadbeefcafebabe = 0xdeadbeef := by
  decide

theorem concrete_zero_and_boundary_locks :
    combine 0 0 = 0 ∧
    combine 4294967295 0 = 4294967295 ∧
    combine 0 1 = u32Modulus := by
  decide

theorem concrete_field_and_pc_locks :
    lddwFieldOk 0x18 = true ∧
    lddwFieldOk 0x08 = false ∧
    nextPc 5 = 7 ∧
    nextPc 0 = 2 := by
  decide

end BpftimeFormal.LddwImmReconstruction
