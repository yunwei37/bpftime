/-
  BpftimeFormal.StructOpsRefLeak — conjunctive reference-retention gate and
  tail-call rejection for the struct_ops kptr leak fix (verifier
  check_reference_leak, commit 163a692345e5; audited in
  results/linux-kernel-findings/structops-refleak-fix-audit.md, 128 exit-context
  combinations, negative conclusion).

  A struct_ops program may return a referenced kptr in r0 to the kernel, but the
  reference may be retained only along the single legal return path. The
  regressed check accepted it for any struct_ops program whose r0 held the
  reference, leaking it on non-pointer operators, void/async exits and tail
  calls. The fix requires every one of five conditions to hold: a non-exception
  exit, an explicit BPF_EXIT instruction, a pointer-returning operator, a
  returns-to-kernel context, and frame 0. A pointer-returning struct_ops program
  taking a tail call from a subprogram or a non-returns-to-kernel context is
  hard-rejected. This module models the five boolean conditions and proves the
  retention predicate is their exact conjunction (so every other path releases),
  the tail-call guard rejects the dangerous contexts, and the regressed
  disjunction-style check is what admitted the leak. The 128-combination C
  enumeration stays in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.StructOpsRefLeak

/-! ### the five retention conditions -/

/-- Exit is not an exception path. -/
def NonException (b : Bool) : Bool := b
/-- The exiting instruction is BPF_EXIT. -/
def IsExitInsn (b : Bool) : Bool := b
/-- The mounted operator prototype returns a pointer. -/
def PtrOperator (b : Bool) : Bool := b
/-- The value returns to the kernel (frame 0, known caller, not async). -/
def ReturnsToKernel (b : Bool) : Bool := b
/-- The exit happens in frame 0. -/
def FrameZero (b : Bool) : Bool := b

/--
  The FIXED retention predicate: the reference is kept only when ALL five
  conditions hold; every other struct_ops pointer-return path must release it.
-/
def retainReference (c1 c2 c3 c4 c5 : Bool) : Bool :=
  c1 && c2 && c3 && c4 && c5

/-! ### retention is the exact conjunction (R1, R2) -/

/-- If retained, every individual condition must hold. -/
theorem retain_requires_all (c1 c2 c3 c4 c5 : Bool)
    (h : retainReference c1 c2 c3 c4 c5 = true) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true := by
  unfold retainReference at h
  simp_all

/-- Retention with all conditions true is the unique legal keep path. -/
theorem all_true_retains :
    retainReference true true true true true = true := by decide

/-- Any single false condition forces release (no partial retention). -/
theorem one_false_releases (c1 c2 c3 c4 c5 : Bool)
    (hbad : c1 = false ∨ c2 = false ∨ c3 = false ∨ c4 = false ∨ c5 = false) :
    retainReference c1 c2 c3 c4 c5 = false := by
  unfold retainReference
  cases hbad with
  | inl h => simp [h]
  | inr h =>
    cases h with
    | inl h => simp [h]
    | inr h =>
      cases h with
      | inl h => simp [h]
      | inr h =>
        cases h with
        | inl h => simp [h]
        | inr h => simp [h]

/-- Retention is false exactly when at least one condition is false. -/
theorem retain_false_iff_some_false (c1 c2 c3 c4 c5 : Bool) :
    retainReference c1 c2 c3 c4 c5 = false ↔
    (c1 = false ∨ c2 = false ∨ c3 = false ∨ c4 = false ∨ c5 = false) := by
  unfold retainReference
  constructor
  · intro h
    cases c1 with
    | false => exact Or.inl rfl
    | true =>
      cases c2 with
      | false => exact Or.inr (Or.inl rfl)
      | true =>
        cases c3 with
        | false => exact Or.inr (Or.inr (Or.inl rfl))
        | true =>
          cases c4 with
          | false => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | true =>
            cases c5 with
            | false => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            | true => simp at h
  · intro h
    exact one_false_releases c1 c2 c3 c4 c5 h

/-! ### the regressed predicate admitted the leak -/

/--
  The regressed check kept the reference whenever the program was struct_ops
  and r0 held it, ignoring the five exit-context conditions. Modeled as a
  predicate that returns true unconditionally on the held-reference input.
-/
def regressedRetain (heldReference : Bool) : Bool := heldReference

/-- The regressed predicate retains even on a non-exit / non-pointer-operator
    path (here c3 false), which is the leak the conjunctive gate closes. -/
theorem regression_retains_bad_path :
    regressedRetain true = true ∧
    retainReference true true false true true = false := by
  decide

/-! ### the tail-call hard rejection (R3) -/

/-- Whether a pointer-returning struct_ops program is taking a tail call. -/
def IsTailCall (b : Bool) : Bool := b

/-- A tail call is safe only in frame 0 with a returns-to-kernel context;
    otherwise it is hard-rejected (-EINVAL). -/
def tailCallAllowed (inSubprog returnsToKernel : Bool) : Bool :=
  (!inSubprog) && returnsToKernel

/-- A tail call from a subprogram is rejected. -/
theorem subprog_tailcall_rejected :
    tailCallAllowed true true = false := by decide

/-- A tail call in a non-returns-to-kernel context is rejected. -/
theorem non_kernel_tailcall_rejected (inSubprog : Bool) :
    tailCallAllowed inSubprog false = false := by
  unfold tailCallAllowed
  cases inSubprog <;> simp

/-- A frame-0 returns-to-kernel tail call is the only allowed form. -/
theorem frame_zero_kernel_tailcall_allowed :
    tailCallAllowed false true = true := by decide

/-- The allowed tail call requires both safety conditions at once. -/
theorem tailcall_needs_both (inSubprog returnsToKernel : Bool)
    (h : tailCallAllowed inSubprog returnsToKernel = true) :
    inSubprog = false ∧ returnsToKernel = true := by
  unfold tailCallAllowed at h
  simp_all

end BpftimeFormal.StructOpsRefLeak
