/-
  BpftimeFormal.FramePtrRange — trusted frame-pointer interval with the
  no-frame return hole, for the ORC unwinder rbp trust boundary
  (kernel/bpf/core.c bpf_has_frame_pointer; fix 1c34522e8b78 audited in
  results/linux-kernel-findings/frameptr-range-fix-audit.md, 1,292,760 probes,
  pre-fix variant misclassified 1,300 in-range return offsets).

  The unwinder trusts rbp only inside the half-open interval [fp_start,
  fp_end), and must additionally exclude the single no-frame return offset
  fp_ret (a return instruction carries no stack frame). A zero/unset ksym or
  zero boundary means "not configured" and is never trusted. This module proves
  the predicate structure: half-open membership with inclusive start and
  exclusive end, the fp_ret hole carved out of an otherwise trusted interval,
  the unset guard, and the fact that removing the hole is exactly the pre-fix
  defect. The RCU/ksym lookup pipeline and JIT emission of the actual boundary
  values are kernel mechanisms owned by the source audit and the C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.FramePtrRange

/-! ### half-open trusted interval membership -/

/-- A ksym frame-pointer range is configured when both bounds are non-zero and
    the end strictly exceeds the start. -/
def rangeConfigured (fpStart fpEnd : Nat) : Prop :=
  0 < fpStart ∧ fpStart < fpEnd

/-- Raw half-open interval membership [fpStart, fpEnd): start inclusive, end
    exclusive. -/
def inTrustedInterval (off fpStart fpEnd : Nat) : Prop :=
  fpStart ≤ off ∧ off < fpEnd

/-- The start offset itself is inside the trusted interval. -/
theorem start_is_trusted (fpStart fpEnd : Nat)
    (h : rangeConfigured fpStart fpEnd) :
    inTrustedInterval fpStart fpStart fpEnd :=
  ⟨Nat.le_refl fpStart, h.2⟩

/-- The end offset is excluded (half-open upper bound). -/
theorem end_is_excluded (fpStart fpEnd : Nat) :
    ¬ inTrustedInterval fpEnd fpStart fpEnd := by
  intro hx
  exact Nat.not_le_of_lt hx.2 (Nat.le_refl fpEnd)

/-- An offset before the start is outside the interval. -/
theorem before_start_excluded (off fpStart fpEnd : Nat)
    (h : off < fpStart) : ¬ inTrustedInterval off fpStart fpEnd := by
  intro hx
  exact Nat.not_le_of_lt h hx.1

/-- An offset at or past the end is outside the interval. -/
theorem at_or_after_end_excluded (off fpStart fpEnd : Nat)
    (h : fpEnd ≤ off) : ¬ inTrustedInterval off fpStart fpEnd := by
  intro hx
  exact Nat.not_le_of_lt hx.2 h

/-! ### the fp_ret no-frame hole -/

/-- Whether a configured fp_ret hole applies to this offset. -/
def isReturnHole (off fpRet : Nat) (hasRet : Bool) : Prop :=
  hasRet = true ∧ off = fpRet

/--
  The fixed predicate: trust rbp only when the range is configured, the offset
  is in the half-open interval, and it is not the no-frame return offset.
-/
def hasFramePointer (off fpStart fpEnd fpRet : Nat) (hasRet : Bool) : Prop :=
  rangeConfigured fpStart fpEnd ∧
  inTrustedInterval off fpStart fpEnd ∧
  ¬ isReturnHole off fpRet hasRet

/-- The return offset is never trusted even when it lies inside the interval
    (the F3 property the fix adds and the pre-fix code violated). -/
theorem return_offset_never_trusted (fpStart fpEnd fpRet : Nat)
    (_hc : rangeConfigured fpStart fpEnd)
    (_hin : inTrustedInterval fpRet fpStart fpEnd) :
    ¬ hasFramePointer fpRet fpStart fpEnd fpRet true := by
  intro h
  have hhole : isReturnHole fpRet fpRet true := ⟨rfl, rfl⟩
  exact h.2.2 hhole

/-- A non-return in-range offset is trusted when the range is configured. -/
theorem in_range_non_return_trusted (off fpStart fpEnd fpRet : Nat)
    (hc : rangeConfigured fpStart fpEnd)
    (hin : inTrustedInterval off fpStart fpEnd)
    (hne : off ≠ fpRet) :
    hasFramePointer off fpStart fpEnd fpRet true := by
  refine ⟨hc, hin, ?_⟩
  intro hhole
  exact hne hhole.2

/-- When no fp_ret is recorded (hasRet = false) the hole suppresses nothing, so
    every in-range configured offset remains trusted (the F4 no-false-hole rule). -/
theorem no_hole_keeps_interval (off fpStart fpEnd fpRet : Nat)
    (hc : rangeConfigured fpStart fpEnd)
    (hin : inTrustedInterval off fpStart fpEnd) :
    hasFramePointer off fpStart fpEnd fpRet false := by
  refine ⟨hc, hin, ?_⟩
  intro hhole
  simp [isReturnHole] at hhole

/-! ### the unset/zero guard (F1) -/

/-- A zero start means the range is not configured and nothing is trusted. -/
theorem zero_start_not_configured (fpEnd : Nat) :
    ¬ rangeConfigured 0 fpEnd := by
  unfold rangeConfigured
  omega

/-- No offset is trusted through an unconfigured (zero) range. -/
theorem unconfigured_range_trusts_nothing (off fpStart fpEnd fpRet : Nat)
    (h : ¬ rangeConfigured fpStart fpEnd) :
    ¬ hasFramePointer off fpStart fpEnd fpRet true := by
  intro hf
  exact h hf.1

/-! ### the pre-fix defect: dropping the hole mis-trusts the return offset -/

/-- The pre-fix predicate omitted the fp_ret exclusion: it was pure interval
    membership with the configured guard. -/
def preFixPredicate (off fpStart fpEnd : Nat) : Prop :=
  rangeConfigured fpStart fpEnd ∧ inTrustedInterval off fpStart fpEnd

/-- The pre-fix predicate wrongly trusts an in-interval return offset, which the
    fixed predicate rejects. This is the exact 1,300-offset divergence class. -/
theorem prefix_mistrusts_gap_that_fix_closes (fpStart fpEnd fpRet : Nat)
    (hc : rangeConfigured fpStart fpEnd)
    (hin : inTrustedInterval fpRet fpStart fpEnd) :
    preFixPredicate fpRet fpStart fpEnd ∧
    ¬ hasFramePointer fpRet fpStart fpEnd fpRet true :=
  ⟨⟨hc, hin⟩, return_offset_never_trusted fpStart fpEnd fpRet hc hin⟩

/-- The fixed predicate is strictly stronger than the pre-fix interval test
    wherever a return hole is present. -/
theorem fix_implies_prefix (off fpStart fpEnd fpRet : Nat) (hasRet : Bool)
    (h : hasFramePointer off fpStart fpEnd fpRet hasRet) :
    preFixPredicate off fpStart fpEnd :=
  ⟨h.1, h.2.1⟩

end BpftimeFormal.FramePtrRange
