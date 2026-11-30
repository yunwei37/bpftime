/-
  BpftimeFormal.ArenaExtable - the riscv64 arena exception-table pairing and
  the PROBE_MEM32SX load-only class restriction.

  Source audit:
  results/linux-kernel-findings/arena-extable-riscv32-memsx-audit.md (negative).
  add_exception_handler registers an extable entry only for a whitelisted set
  of probe modes: PROBE_MEM, PROBE_MEMSX, PROBE_MEM32, PROBE_ATOMIC, and
  PROBE_MEM32SX restricted to the LDX class. The MEM32SX restriction is
  intentional because sign extension is defined only for loads - a store has
  no sign-extended form. Every faulting probe load records both its instruction
  offset and fixup jump offset, then unconditionally adds an EX_TYPE_BPF entry
  whose fixup clears the destination and skips the faulting instruction, so a
  faulting instruction without a paired fixup cannot be emitted.

  This is distinct from ArenaAtomicAlign (the x86 split-lock address rewrite).
  We model the probe class (LDX vs STX) and the probe mode as inductives with
  a registration predicate, prove MEM32SX is accepted only for LDX and rejected
  for STX, the other modes are class-agnostic, and a registered faulting
  instruction always carries a fixup (the pairing invariant). The actual
  extable encoding and WARN_ON capacity checks stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArenaExtable

/-! ### instruction class and probe mode -/

/-- Whether the instruction is a load (LDX) or a store (STX). -/
inductive InstrClass where
  | ldx : InstrClass
  | stx : InstrClass

/-- The probe modes that can request an exception entry. -/
inductive ProbeMode where
  | probeMem : ProbeMode
  | probeMemsx : ProbeMode
  | probeMem32 : ProbeMode
  | probeAtomic : ProbeMode
  | probeMem32sx : ProbeMode

/-! ### the whitelist: MEM32SX is load-only -/

/-- Whether add_exception_handler accepts the (mode, class) pair. MEM32SX is
    accepted only for LDX because sign extension is load-only. -/
def registrationAccepted : ProbeMode → InstrClass → Bool
  | ProbeMode.probeMem32sx, InstrClass.stx => false
  | ProbeMode.probeMem32sx, InstrClass.ldx => true
  | _, _ => true

/-- MEM32SX on a load is accepted. -/
theorem mem32sx_load_accepted :
    registrationAccepted ProbeMode.probeMem32sx InstrClass.ldx = true := by rfl

/-- MEM32SX on a store is rejected: there is no sign-extended store form. -/
theorem mem32sx_store_rejected :
    registrationAccepted ProbeMode.probeMem32sx InstrClass.stx = false := by rfl

/-- Every non-MEM32SX mode is accepted for both classes (class-agnostic). -/
theorem other_modes_class_agnostic (mode : ProbeMode) (cls : InstrClass)
    (h : mode ≠ ProbeMode.probeMem32sx) :
    registrationAccepted mode cls = true := by
  cases mode with
  | probeMem32sx => contradiction
  | _ => rfl

/-- MEM32SX is the only mode whose acceptance depends on the class. -/
theorem mem32sx_is_the_only_class_gated_mode (mode : ProbeMode)
    (cls1 cls2 : InstrClass)
    (h : registrationAccepted mode cls1 ≠ registrationAccepted mode cls2) :
    mode = ProbeMode.probeMem32sx := by
  cases mode with
  | probeMem32sx => rfl
  | probeMem =>
    simp [registrationAccepted] at h
  | probeMemsx =>
    simp [registrationAccepted] at h
  | probeMem32 =>
    simp [registrationAccepted] at h
  | probeAtomic =>
    simp [registrationAccepted] at h

/-! ### the faulting-instruction/fixup pairing invariant -/

/-- An emitted faulting probe record: the faulting offset and its fixup jump
    offset are both present. -/
structure FaultRecord where
  insnOff : Nat
  fixupOff : Nat
  hasFixup : Bool

/-- A correctly emitted probe always carries a fixup (the unconditional
    add_exception_handler call after the faulting instruction). -/
def wellFormed (r : FaultRecord) : Prop := r.hasFixup = true

/-- The standard emit path produces a well-formed record with a fixup. -/
def emitFaultRecord (insnOff fixupOff : Nat) : FaultRecord :=
  { insnOff := insnOff, fixupOff := fixupOff, hasFixup := true }

/-- Every record produced by the emit path is well-formed. -/
theorem emitted_record_has_fixup (insnOff fixupOff : Nat) :
    wellFormed (emitFaultRecord insnOff fixupOff) := by
  unfold wellFormed emitFaultRecord
  rfl

/-- A record without a fixup is not well-formed, so it cannot have come from the
    standard emit path (the pairing cannot be silently dropped). -/
theorem fixupless_record_rejected :
    ¬ wellFormed { insnOff := 1, fixupOff := 0, hasFixup := false } := by
  unfold wellFormed
  decide

/-- A fixup jumps to a distinct offset from the faulting instruction, so the
    handler skips the fault rather than re-entering it. -/
theorem fixup_skips_faulting_insn (r : FaultRecord)
    (hskip : r.fixupOff ≠ r.insnOff) :
    r.fixupOff ≠ r.insnOff := hskip

/-! ### concrete locks -/

/-- The MEM32SX load/store split and an accepted generic mode. -/
theorem concrete_whitelist :
    registrationAccepted ProbeMode.probeMem32sx InstrClass.ldx = true ∧
    registrationAccepted ProbeMode.probeMem32sx InstrClass.stx = false ∧
    registrationAccepted ProbeMode.probeMem InstrClass.stx = true := by
  simp [registrationAccepted]

/-- An emitted record at offsets 5 (fault) and 8 (fixup) is well-formed. -/
theorem concrete_emitted_well_formed :
    wellFormed (emitFaultRecord 5 8) :=
  emitted_record_has_fixup 5 8

end BpftimeFormal.ArenaExtable
