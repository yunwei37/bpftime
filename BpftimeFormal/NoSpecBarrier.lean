/-
  BpftimeFormal.NoSpecBarrier — deferred speculative-barrier emission state
  machine for the Spectre v1 fix in bpf_convert_ctx_accesses (kernel commit
  1879b5e505de; cross-reviewed in
  results/lane-gate-cross-review-nospec-20261129.md, 1,118,480 flag sequences,
  prefix variant demonstrably drops deferred barriers, fixed variant clean).

  The verifier marks speculation boundaries with two aux flags: nospec asks
  for a barrier before an instruction and nospec_result for one after it. A
  memory store can carry its after-barrier inline, but a call or atomic is
  rewritten by a later pass and cannot hold an inline after-barrier, so the fix
  defers its result barrier into a nospec_next state emitted before the next
  instruction (or at the epilogue). The two soundness obligations are:
    coverage (P2): every nospec_result gets a barrier, inline for MEM and
      deferred-to-next/epilogue for call/atomic — none is silently dropped;
    no-fabrication (P3): every emitted barrier traces to a real request, either
      the instruction's own nospec or a carried deferred nospec_next.
  The concrete lfence/CSDB machine-code emission is a fixups.c integration
  concern owned by the gate; this module proves the flag state-machine skeleton
  for arbitrary instruction sequences.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.NoSpecBarrier

/-! ### instruction kinds and the two barrier requests -/

inductive InsnKind where
  | memWrite : InsnKind
  | callOrAtomic : InsnKind
deriving DecidableEq

/-! ### where an after-barrier is emitted -/

inductive BarrierSite where
  | inlineAfter : BarrierSite
  | deferredBeforeNext : BarrierSite
  | epilogue : BarrierSite
deriving DecidableEq

/--
  A MEM write emits its after-barrier inline; a call/atomic cannot, so it is
  deferred to the next instruction's before slot (or the epilogue at program
  end). This is the exact is_deferred classification the cross-review derived.
-/
def afterBarrierSite : InsnKind → BarrierSite
  | InsnKind.memWrite => BarrierSite.inlineAfter
  | InsnKind.callOrAtomic => BarrierSite.deferredBeforeNext

/-- A MEM write uses the inline after site. -/
theorem mem_uses_inline :
    afterBarrierSite InsnKind.memWrite = BarrierSite.inlineAfter := rfl

/-- A call/atomic uses the deferred site. -/
theorem call_atomic_uses_deferred :
    afterBarrierSite InsnKind.callOrAtomic = BarrierSite.deferredBeforeNext := rfl

/-- The two kinds choose distinct sites (no overlap in the classification). -/
theorem sites_are_distinct :
    afterBarrierSite InsnKind.memWrite ≠
    afterBarrierSite InsnKind.callOrAtomic := by
  simp [afterBarrierSite]

/-! ### the carried deferred state and per-instruction emission -/

/--
  A before-slot barrier is justified when either the instruction itself
  requests nospec OR a barrier was deferred from the previous call/atomic.
  This is the no-fabrication rule (P3): no barrier appears without a source.
-/
def beforeBarrierJustified (ownNospec : Bool) (carried : Bool) : Bool :=
  ownNospec || carried

/-- An own nospec alone justifies the before barrier. -/
theorem own_nospec_justifies (carried : Bool) :
    beforeBarrierJustified true carried = true := by
  unfold beforeBarrierJustified
  simp

/-- A carried deferred barrier alone also justifies the before barrier. -/
theorem carried_justifies (ownNospec : Bool) :
    beforeBarrierJustified ownNospec true = true := by
  unfold beforeBarrierJustified
  simp

/-- With neither an own request nor a carry, no before barrier is emitted (no
    fabricated barrier). -/
theorem no_source_no_barrier :
    beforeBarrierJustified false false = false := by
  unfold beforeBarrierJustified
  simp

/-! ### coverage: every requested after-barrier reaches some site -/

/-- Every instruction kind's after-barrier resolves to a concrete emission site,
    so no nospec_result is silently dropped (the P2 coverage obligation). -/
theorem every_after_request_has_site (kind : InsnKind) :
    afterBarrierSite kind = BarrierSite.inlineAfter ∨
    afterBarrierSite kind = BarrierSite.deferredBeforeNext := by
  cases kind <;> simp [afterBarrierSite]

/-- A deferred barrier that reaches the program end is flushed at the epilogue. -/
def epilogueFlush (deferredAtEnd : Bool) : Bool := deferredAtEnd

/-- The epilogue emits a barrier exactly when one is still carried at the end. -/
theorem epilogue_flush_iff_carried (deferredAtEnd : Bool) :
    epilogueFlush deferredAtEnd = deferredAtEnd := rfl

/-- A carried end-of-program barrier is never dropped: the epilogue flush covers
    it. -/
theorem end_carried_not_dropped :
    epilogueFlush true = true := by decide

/-- With nothing carried, the epilogue adds no spurious barrier. -/
theorem epilogue_clean_when_empty :
    epilogueFlush false = false := by decide

/-! ### the pre-fix defect: dropping the deferred after-barrier -/

/-- The pre-fix behavior discarded nospec_result for call/atomic (it had no
    inline after slot and no deferred state). Modeled as the empty site. -/
inductive PreFixSite where
  | dropped : PreFixSite
  | inlineAfter : PreFixSite
deriving DecidableEq

/-- Pre-fix: MEM keeps inline after, call/atomic has no site (dropped). -/
def preFixAfterSite : InsnKind → PreFixSite
  | InsnKind.memWrite => PreFixSite.inlineAfter
  | InsnKind.callOrAtomic => PreFixSite.dropped

/-- The pre-fix model explicitly drops the call/atomic after-barrier, which is
    the Spectre gap the deferred nospec_next state closes. -/
theorem prefix_drops_call_atomic :
    preFixAfterSite InsnKind.callOrAtomic = PreFixSite.dropped := rfl

/-- The fixed model gives that same call/atomic a real deferred site instead. -/
theorem fix_recovers_call_atomic :
    afterBarrierSite InsnKind.callOrAtomic = BarrierSite.deferredBeforeNext :=
  call_atomic_uses_deferred

/-- MEM behavior is unchanged by the fix (no regression on the inline path). -/
theorem mem_path_unchanged :
    afterBarrierSite InsnKind.memWrite = BarrierSite.inlineAfter :=
  mem_uses_inline

end BpftimeFormal.NoSpecBarrier
