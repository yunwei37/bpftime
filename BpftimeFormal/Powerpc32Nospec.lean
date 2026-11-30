/-
  BpftimeFormal.Powerpc32Nospec - the interpreter/JIT Spectre mitigation
  consistency for the BPF_ST_NOSPEC marker across execution backends.

  Source audit:
  results/linux-kernel-findings/powerpc32-jit-nospec-barrier-missing.md
  (suspected mainline mitigation-missing defect, patch drafted not sent). The
  architecture-independent fixups pass inserts a BPF_ST_NOSPEC marker around
  instructions that need a Spectre v1/v4 barrier. The interpreter always emits a
  real barrier_nospec (isync;sync on e500 after runtime patching), the
  powerpc64 JIT handles the NOSPEC case, but the powerpc32 (e500) JIT had an
  empty break so the barrier was silently dropped: the same BPF program is
  mitigated when interpreted and unmitigated when JIT-compiled on that backend.

  This is distinct from NoSpecBarrier, which models the verifier's deferred
  nospec_next emission state machine in fixups.c. Here the axis is per-backend
  handling of one already-emitted NOSPEC marker: we model each backend as an
  inductive handler that either emits the barrier or drops it, prove the
  interpreter and 64-bit JIT emit while the buggy 32-bit JIT drops, and pin the
  consistency requirement that every backend must emit for the marker to be
  mitigated. The e500 runtime feature-fixup patching stays in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.Powerpc32Nospec

/-! ### execution backends and whether they honor the NOSPEC marker -/

/-- The backends that can run a BPF program. -/
inductive Backend where
  | interpreter : Backend
  | jitPpc64 : Backend
  | jitPpc32Buggy : Backend
  | jitPpc32Fixed : Backend

/-- Whether a backend emits a real speculation barrier for a BPF_ST_NOSPEC
    marker. The buggy 32-bit JIT is the only one that drops it. -/
inductive BarrierEmission where
  | emitted : BarrierEmission
  | dropped : BarrierEmission

/-- Per-backend NOSPEC handling. -/
def handleNospec : Backend → BarrierEmission
  | Backend.interpreter => BarrierEmission.emitted
  | Backend.jitPpc64 => BarrierEmission.emitted
  | Backend.jitPpc32Buggy => BarrierEmission.dropped
  | Backend.jitPpc32Fixed => BarrierEmission.emitted

/-! ### the interpreter and 64-bit JIT are correct -/

/-- The interpreter always honors the marker with a real barrier. -/
theorem interpreter_emits :
    handleNospec Backend.interpreter = BarrierEmission.emitted := by rfl

/-- The 64-bit JIT emits the barrier for the NOSPEC case. -/
theorem jit64_emits :
    handleNospec Backend.jitPpc64 = BarrierEmission.emitted := by rfl

/-- The fixed 32-bit JIT closes the gap and emits like the other backends. -/
theorem fixed_jit32_emits :
    handleNospec Backend.jitPpc32Fixed = BarrierEmission.emitted := by rfl

/-! ### the buggy 32-bit JIT drops the barrier -/

/-- The buggy e500 32-bit JIT drops the NOSPEC marker (the empty break). -/
theorem buggy_jit32_drops :
    handleNospec Backend.jitPpc32Buggy = BarrierEmission.dropped := by rfl

/-- The buggy backend is the only one that drops: a case split over all
    backends shows every other constructor emits. -/
theorem only_buggy_backend_drops (b : Backend)
    (h : handleNospec b = BarrierEmission.dropped) :
    b = Backend.jitPpc32Buggy := by
  cases b with
  | interpreter => simp [handleNospec] at h
  | jitPpc64 => simp [handleNospec] at h
  | jitPpc32Buggy => rfl
  | jitPpc32Fixed => simp [handleNospec] at h

/-! ### interpreter/JIT consistency requirement -/

/-- A backend is mitigating iff it emits the barrier. -/
def mitigating (b : Backend) : Prop :=
  handleNospec b = BarrierEmission.emitted

/-- The interpreter mitigates, so a backend that drops the marker is
  inconsistent with the interpreted execution of the same program. -/
theorem drop_is_inconsistent_with_interpreter (b : Backend)
    (h : ¬ mitigating b) :
    handleNospec b ≠ handleNospec Backend.interpreter := by
  unfold mitigating at h
  intro heq
  rw [interpreter_emits] at heq
  exact h heq

/-- All non-buggy backends are mitigating (the consistency invariant the fix
    restores). -/
theorem fixed_backends_all_mitigating :
    mitigating Backend.interpreter ∧
    mitigating Backend.jitPpc64 ∧
    mitigating Backend.jitPpc32Fixed := by
  unfold mitigating
  simp [handleNospec]

/-- The buggy backend is not mitigating, witnessing the defect. -/
theorem buggy_backend_not_mitigating :
    ¬ mitigating Backend.jitPpc32Buggy := by
  unfold mitigating
  rw [buggy_jit32_drops]
  intro h
  contradiction

/-! ### concrete locks -/

/-- The same marker is emitted by interpreter/64/fixed-32 but dropped by the
    buggy 32-bit JIT - the cross-backend divergence. -/
theorem concrete_backend_divergence :
    handleNospec Backend.interpreter = BarrierEmission.emitted ∧
    handleNospec Backend.jitPpc64 = BarrierEmission.emitted ∧
    handleNospec Backend.jitPpc32Fixed = BarrierEmission.emitted ∧
    handleNospec Backend.jitPpc32Buggy = BarrierEmission.dropped := by
  simp [handleNospec]

/-- Emitted and dropped are distinct outcomes. -/
theorem emission_outcomes_distinct :
    BarrierEmission.emitted ≠ BarrierEmission.dropped := by
  intro h
  contradiction

end BpftimeFormal.Powerpc32Nospec
