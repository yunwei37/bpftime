/-
  BpftimeFormal.AuxFieldIsolation - per-field isolation of the two per-insn aux
  markers that the speculative-path rollback protects.

  Source audit:
  results/linux-kernel-findings/aux-rollback-spec-path-fix-audit.md (negative).
  AuxRollback models the two fields as one AuxState under a whole-structure
  snapshot/commit/restore transaction. This module opens the orthogonal axis the
  audit relies on but does not prove: nospec_result (the Spectre v1 barrier
  marker) and ctx_field_size (the context access size) are independent markers
  consumed by separate fixup passes. We prove selective updates touch only their
  own field, the two updates commute, each fixup consumer reads only its own
  marker (so a stale value in one cannot corrupt the other's fixup), and the
  whole-state restore decomposes into independent per-field restores - the
  discipline that audit gap 5.2 says any later-identified aux field must follow.
  The real verifier multipath observation stays in the source audit (no CAP).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AuxFieldIsolation

/-! ### the two independent markers and selective updates -/

/-- The two per-insn aux fields, kept as separate markers. -/
structure AuxMarkers where
  nospecResult : Nat
  ctxFieldSize : Nat
deriving DecidableEq

/-- Update only the nospec barrier marker; the field-size marker is untouched. -/
def setNospec (s : AuxMarkers) (v : Nat) : AuxMarkers :=
  { s with nospecResult := v }

/-- Update only the context field-size marker; the barrier marker is untouched. -/
def setCtx (s : AuxMarkers) (v : Nat) : AuxMarkers :=
  { s with ctxFieldSize := v }

/-- Writing the nospec marker changes exactly that field. -/
theorem set_nospec_updates_only_nospec (s : AuxMarkers) (v : Nat) :
    (setNospec s v).nospecResult = v ∧
    (setNospec s v).ctxFieldSize = s.ctxFieldSize := by
  simp [setNospec]

/-- Writing the field-size marker changes exactly that field. -/
theorem set_ctx_updates_only_ctx (s : AuxMarkers) (v : Nat) :
    (setCtx s v).ctxFieldSize = v ∧
    (setCtx s v).nospecResult = s.nospecResult := by
  simp [setCtx]

/-- The two selective updates commute: independent fields have no write ordering
    dependency, so the order in which the two fixup markers are set cannot change
    the resulting state. -/
theorem independent_updates_commute (s : AuxMarkers) (nv cv : Nat) :
    setCtx (setNospec s nv) cv = setNospec (setCtx s cv) nv := by
  simp [setNospec, setCtx]

/-! ### each fixup consumer reads only its own marker -/

/-- The barrier fixup emits a barrier exactly when the nospec marker is non-zero;
    it never inspects the field-size marker. -/
def emitBarrier (s : AuxMarkers) : Bool :=
  s.nospecResult != 0

/-- The field-size fixup emits exactly the recorded context field size; it never
    inspects the nospec marker. -/
def emitFieldSize (s : AuxMarkers) : Nat :=
  s.ctxFieldSize

/-- Changing the field-size marker cannot change barrier emission: a stale
    ctx_field_size can never corrupt the Spectre barrier fixup. -/
theorem barrier_isolates_from_ctx (s : AuxMarkers) (anySize : Nat) :
    emitBarrier (setCtx s anySize) = emitBarrier s := by
  simp [emitBarrier, setCtx]

/-- Changing the nospec marker cannot change the emitted field size: a stale
    nospec_result can never corrupt the context field-size fixup. -/
theorem field_size_isolates_from_nospec (s : AuxMarkers) (anyNospec : Nat) :
    emitFieldSize (setNospec s anyNospec) = emitFieldSize s := by
  simp [emitFieldSize, setNospec]

/-- The two consumers depend on disjoint inputs. -/
theorem consumers_disjoint (s : AuxMarkers) (nv cv : Nat) :
    emitBarrier (setNospec (setCtx s cv) nv) = (nv != 0) ∧
    emitFieldSize (setCtx (setNospec s nv) cv) = cv := by
  simp [emitBarrier, emitFieldSize, setNospec, setCtx]

/-! ### per-field restore and decomposition of the whole transaction -/

/-- A named aux field, so the restore discipline can be stated per field rather
    than only over the fixed two-field structure (audit gap 5.2). -/
inductive FieldId where
  | nospec : FieldId
  | ctx : FieldId

/-- Read one named field. -/
def readField (s : AuxMarkers) : FieldId → Nat
  | FieldId.nospec => s.nospecResult
  | FieldId.ctx => s.ctxFieldSize

/-- Write one named field, leaving the other field exactly as it was. -/
def writeField (s : AuxMarkers) : FieldId → Nat → AuxMarkers
  | FieldId.nospec, v => setNospec s v
  | FieldId.ctx, v => setCtx s v

/-- Restore one named field from a snapshot while preserving the current value of
    every other field. -/
def restoreField (current snapshot : AuxMarkers) (id : FieldId) : AuxMarkers :=
  writeField current id (readField snapshot id)

/-- Restoring a field brings that field back to the snapshot value. -/
theorem restore_field_takes_snapshot_value
    (current snapshot : AuxMarkers) (id : FieldId) :
    readField (restoreField current snapshot id) id = readField snapshot id := by
  cases id <;> simp [restoreField, writeField, readField, setNospec, setCtx]

/-- Restoring one field never disturbs the other field: the per-field rollbacks
    are independent, not coupled. -/
theorem restore_field_preserves_other
    (current snapshot : AuxMarkers) :
    (restoreField current snapshot FieldId.nospec).ctxFieldSize =
        current.ctxFieldSize ∧
    (restoreField current snapshot FieldId.ctx).nospecResult =
        current.nospecResult := by
  simp [restoreField, writeField, readField, setNospec, setCtx]

/-- Restoring both fields independently is exactly the whole-structure snapshot
    restore that AuxRollback applies on a recoverable failure: the atomic
    transaction decomposes into two isolated per-field restores. -/
theorem both_field_restore_equals_snapshot (current snapshot : AuxMarkers) :
    restoreField (restoreField current snapshot FieldId.nospec)
      snapshot FieldId.ctx = snapshot := by
  simp [restoreField, writeField, readField, setNospec, setCtx]
  <;> rfl

/-! ### concrete locks -/

/-- A concrete marker pair: setting nospec to 7 and ctx to 16 in either order
    yields the same state, and each consumer sees only its own value. -/
theorem concrete_isolation :
    let s0 : AuxMarkers := { nospecResult := 0, ctxFieldSize := 0 }
    let a := setCtx (setNospec s0 7) 16
    let b := setNospec (setCtx s0 16) 7
    a = b ∧ emitBarrier a = true ∧ emitFieldSize a = 16 := by
  decide

/-- With a zero nospec marker no barrier is emitted regardless of a large field
    size, and a zero field size is emitted as 0 regardless of the nospec marker. -/
theorem concrete_zero_markers :
    emitBarrier { nospecResult := 0, ctxFieldSize := 64 } = false ∧
    emitFieldSize { nospecResult := 9, ctxFieldSize := 0 } = 0 := by
  simp [emitBarrier, emitFieldSize]

end BpftimeFormal.AuxFieldIsolation
