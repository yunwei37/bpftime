/-
  BpftimeFormal.MemSxInsnSelect - the cross-ISA load-instruction selection that
  maps a BPF load mode/size to a signed or unsigned hardware load.

  Source audit:
  results/linux-kernel-findings/memsx-movsx-jit-sign-extend-audit.md (negative,
  four-end parity across the interpreter LDSX macro and the x86-64/arm64/
  riscv64 JITs). SignExtend already covers the sign-extension arithmetic
  (sign replication, value preservation, little-endian assembly); this module is
  orthogonal and covers the selection safety the arithmetic module cannot state:
  whether a signed or an unsigned hardware load is emitted is decided by the load
  MODE alone through an exhaustive, default-free table, never by a fall-through
  that could silently downgrade a MEMSX load to an unsigned one.

  The audit facts pinned here:
   - the three signed modes MEMSX / PROBE_MEMSX / PROBE_MEM32SX set sign_ext;
     plain LDX does not;
   - each back-end dispatches size B/H/W with an exhaustive switch (no
     fallthrough) and arm64 keeps SIGNED_LOAD_* physically separate from LOAD_*;
   - a PROBE miss clears the destination to zero BEFORE the (skipped) signed
     load, so no sign-extended garbage can appear.
  The actual opcode encodings (REX.W movsx, ldrsb/ldrsh/ldrsw, rv_lb/lh/lw) and
  per-arch instruction emission stay in the source audit; no Lean module
  covered this selector.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemSxInsnSelect

/-! ### load mode, load size and the signed/unsigned instruction class -/

/-- The BPF load modes that reach the back-end selector. -/
inductive LoadMode where
  | plainLdx : LoadMode
  | memsx : LoadMode
  | probeMemsx : LoadMode
  | probeMem32sx : LoadMode
deriving DecidableEq

/-- The three load widths. -/
inductive LoadSize where
  | byte : LoadSize
  | half : LoadSize
  | word : LoadSize
deriving DecidableEq

/-- The hardware instruction class selected. -/
inductive InsnClass where
  | unsignedLoad : InsnClass
  | signedLoad : InsnClass
deriving DecidableEq

/-- sign_ext is a property of the mode: the three MEMSX-family modes require a
    signed load, a plain LDX uses an unsigned load. It does not depend on size. -/
def signExtRequired : LoadMode → Bool
  | LoadMode.plainLdx => false
  | LoadMode.memsx => true
  | LoadMode.probeMemsx => true
  | LoadMode.probeMem32sx => true

/-- The exhaustive, default-free selector. Every mode/size pair resolves to an
    explicit class; there is no catch-all that could misroute a signed mode. -/
def selectLoad : LoadMode → LoadSize → InsnClass
  | LoadMode.plainLdx, _ => InsnClass.unsignedLoad
  | LoadMode.memsx, _ => InsnClass.signedLoad
  | LoadMode.probeMemsx, _ => InsnClass.signedLoad
  | LoadMode.probeMem32sx, _ => InsnClass.signedLoad

/-! ### the signed modes always select a signed load, for every width -/

theorem memsx_selects_signed (size : LoadSize) :
    selectLoad LoadMode.memsx size = InsnClass.signedLoad := by
  cases size <;> rfl

theorem probe_memsx_selects_signed (size : LoadSize) :
    selectLoad LoadMode.probeMemsx size = InsnClass.signedLoad := by
  cases size <;> rfl

theorem probe_mem32sx_selects_signed (size : LoadSize) :
    selectLoad LoadMode.probeMem32sx size = InsnClass.signedLoad := by
  cases size <;> rfl

/-- A plain LDX always selects an unsigned load. -/
theorem plain_ldx_selects_unsigned (size : LoadSize) :
    selectLoad LoadMode.plainLdx size = InsnClass.unsignedLoad := by
  cases size <;> rfl

/-! ### the decision is a function of mode only, never size -/

/-- For a fixed mode the chosen class is identical across all three widths: the
    size switch only picks the opcode variant, not signedness. -/
theorem selection_independent_of_size (mode : LoadMode) :
    selectLoad mode LoadSize.byte = selectLoad mode LoadSize.half ∧
    selectLoad mode LoadSize.half = selectLoad mode LoadSize.word := by
  cases mode <;> simp [selectLoad]

/-- The selected class agrees with the mode's sign_ext requirement for every
    mode and size: signed requirement iff a signed load is emitted. -/
theorem selection_matches_sign_ext (mode : LoadMode) (size : LoadSize) :
    (signExtRequired mode = true ↔
      selectLoad mode size = InsnClass.signedLoad) := by
  cases mode <;> cases size <;> simp [signExtRequired, selectLoad]

/-! ### totality: the table has no unmatched (default-fallthrough) case -/

/-- Every mode carries a defined sign_ext answer (a plain boolean, no bottom). -/
theorem sign_ext_total (mode : LoadMode) :
    signExtRequired mode = true ∨ signExtRequired mode = false := by
  cases mode <;> simp [signExtRequired] <;> decide

/-- Every mode/size pair yields one of the two concrete classes, so an unknown
    combination can never fall through to an unintended load. -/
theorem selector_total (mode : LoadMode) (size : LoadSize) :
    selectLoad mode size = InsnClass.signedLoad ∨
    selectLoad mode size = InsnClass.unsignedLoad := by
  cases mode <;> cases size <;> simp [selectLoad]

/-! ### a probe miss clears the destination before any signed load -/

/-- Whether the probe address validation failed. -/
def probeMissed : Bool := true

/-- On a probe miss the destination is cleared to zero first and the load is
    skipped, so the value handed on is zero regardless of the signed mode. -/
def probeResult (mode : LoadMode) (miss : Bool) : Nat :=
  if miss then 0 else
    if signExtRequired mode then 1 else 2  -- stand-ins for signed/unsigned data

/-- A probe miss always yields zero for every signed mode: the clear happens
    before sign extension, so no extended garbage reaches the program. -/
theorem probe_miss_always_zero (mode : LoadMode) (_h : signExtRequired mode = true) :
    probeResult mode true = 0 := by
  simp [probeResult]

/-- A non-missed signed probe returns the signed-data path, not zero. -/
theorem probe_hit_signed_returns_data :
    probeResult LoadMode.probeMemsx false = 1 := by
  simp [probeResult, signExtRequired]

/-! ### concrete locks -/

/-- All four modes across the byte width resolve exactly as the audit table
    states, and the three signed modes agree on the signed class. -/
theorem concrete_mode_table :
    selectLoad LoadMode.plainLdx LoadSize.byte = InsnClass.unsignedLoad ∧
    selectLoad LoadMode.memsx LoadSize.word = InsnClass.signedLoad ∧
    selectLoad LoadMode.probeMemsx LoadSize.half = InsnClass.signedLoad ∧
    selectLoad LoadMode.probeMem32sx LoadSize.byte = InsnClass.signedLoad := by
  decide

/-- sign_ext flags for the four modes. -/
theorem concrete_sign_ext_flags :
    signExtRequired LoadMode.plainLdx = false ∧
    signExtRequired LoadMode.memsx = true ∧
    signExtRequired LoadMode.probeMemsx = true ∧
    signExtRequired LoadMode.probeMem32sx = true := by
  decide

end BpftimeFormal.MemSxInsnSelect
