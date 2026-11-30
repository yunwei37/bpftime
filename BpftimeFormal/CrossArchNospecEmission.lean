/-
  BpftimeFormal.CrossArchNospecEmission - the cross-architecture matrix of
  BPF_NOSPEC JIT emission: which backends emit a real speculative barrier and
  which emit an empty NOP.

  Source audit:
  results/linux-kernel-findings/cross-arch-nospec-jit-emission-audit.md
  (structural audit over all 15 JIT backends at b7a509bd). NoSpecBarrier covers
  the verifier's deferred-barrier emission state machine and Powerpc32Nospec
  covers that single backend's interpreter/JIT consistency; this module is
  orthogonal and captures the cross-backend classification itself. Four backends
  lower BPF_ST|BPF_NOSPEC to a real barrier (arm64, powerpc64, x86-64, x86-32);
  the other eleven fall through to an empty break/NOP, with powerpc32 the one
  filed candidate defect. We enumerate the backends, model the emit verdict,
  prove every backend is classified into exactly one bucket, the real-barrier
  count is exactly four, the empty-NOP count is the remaining eleven, and pin the
  powerpc32 candidate. Whether an empty NOP is exploitable depends on whether
  the CPU speculates, which is outside source-level determination and stays a
  documented audit caveat rather than a Lean claim; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CrossArchNospecEmission

/-! ### the emission verdict and the enumerated JIT backends -/

/-- What a backend does when it reaches BPF_ST | BPF_NOSPEC. -/
inductive Emit where
  | realBarrier : Emit
  | emptyNop : Emit
deriving DecidableEq

/-- The 15 JIT backends inspected by the audit. -/
inductive Backend where
  | arm64 : Backend
  | powerpc64 : Backend
  | x8664 : Backend
  | x8632 : Backend
  | arm32 : Backend
  | loongarch : Backend
  | mips32 : Backend
  | mips64 : Backend
  | parisc32 : Backend
  | parisc64 : Backend
  | powerpc32 : Backend
  | riscv32 : Backend
  | riscv64 : Backend
  | s390 : Backend
  | sparc64 : Backend
deriving DecidableEq

/-- The audited emission matrix: the first four lower to a real barrier, every
    other backend falls through to an empty NOP. -/
def emit (b : Backend) : Emit :=
  match b with
  | Backend.arm64 => Emit.realBarrier
  | Backend.powerpc64 => Emit.realBarrier
  | Backend.x8664 => Emit.realBarrier
  | Backend.x8632 => Emit.realBarrier
  | _ => Emit.emptyNop

/-- The full backend list in the audit's enumeration order. -/
def allBackends : List Backend :=
  [Backend.arm64, Backend.powerpc64, Backend.x8664, Backend.x8632,
   Backend.arm32, Backend.loongarch, Backend.mips32, Backend.mips64,
   Backend.parisc32, Backend.parisc64, Backend.powerpc32, Backend.riscv32,
   Backend.riscv64, Backend.s390, Backend.sparc64]

/-! ### every backend is classified into exactly one bucket -/

theorem every_backend_classified (b : Backend) :
    emit b = Emit.realBarrier ∨ emit b = Emit.emptyNop := by
  cases b <;> simp [emit]

/-- The two buckets are disjoint: a backend cannot both emit a real barrier and
    an empty NOP for the same instruction. -/
theorem buckets_disjoint (b : Backend) :
    ¬ (emit b = Emit.realBarrier ∧ emit b = Emit.emptyNop) := by
  cases b <;> simp [emit]

/-! ### the real-barrier set is exactly the four audited backends -/

def isReal (b : Backend) : Bool :=
  emit b == Emit.realBarrier

theorem exactly_four_real_barriers :
    (List.filter isReal allBackends).length = 4 := by
  decide

theorem the_four_real_backends :
    isReal Backend.arm64 = true ∧
    isReal Backend.powerpc64 = true ∧
    isReal Backend.x8664 = true ∧
    isReal Backend.x8632 = true := by
  decide

/-- Every backend outside the four real ones emits an empty NOP. -/
theorem non_real_backends_emit_nop (b : Backend)
    (h : isReal b = false) :
    emit b = Emit.emptyNop := by
  cases b <;> simp [isReal, emit] at h ⊢ <;> simp [emit]

/-! ### the empty-NOP set has the remaining eleven backends -/

theorem total_backend_count :
    allBackends.length = 15 := by decide

def isEmptyNop (b : Backend) : Bool :=
  emit b == Emit.emptyNop

theorem eleven_empty_nops :
    (List.filter isEmptyNop allBackends).length = 11 := by
  decide

/-- Real and empty counts partition the whole backend set. -/
theorem counts_partition :
    (List.filter isReal allBackends).length +
      (List.filter isEmptyNop allBackends).length =
    allBackends.length := by
  decide

/-! ### the filed powerpc32 candidate sits in the empty-NOP bucket -/

/-- powerpc32 is the one backend the audit filed as a candidate defect; the model
    pins it to the empty-NOP bucket so the claim is mechanically reproducible. -/
theorem powerpc32_is_empty_nop_candidate :
    emit Backend.powerpc32 = Emit.emptyNop ∧
    isReal Backend.powerpc32 = false := by
  decide

/-- A concrete real backend (arm64 SB/DSB+ISB) contrasts with the candidate. -/
theorem arm64_contrasts_powerpc32 :
    emit Backend.arm64 = Emit.realBarrier ∧
    emit Backend.powerpc32 = Emit.emptyNop := by
  decide

end BpftimeFormal.CrossArchNospecEmission
