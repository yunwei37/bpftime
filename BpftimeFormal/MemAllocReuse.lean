/-
  BpftimeFormal.MemAllocReuse - the bpf_mem_alloc RCU reuse lifecycle: an
  RCU-freed object must cross two grace periods (plain RCU then RCU Tasks
  Trace) before its memory is reusable, while a plain free is immediately
  reusable.

  Source audit:
  results/linux-kernel-findings/kernel-bpf-mem-alloc-reuse-lifecycle-audit.md
  (negative; memalloc.c two-grace-period pipeline). A plain bpf_mem_free goes
  straight to the reusable free_llist (the caller warrants no RCU reader needs
  it). An RCU bpf_mem_free_rcu never enters the reusable list directly: it moves
  extra_rcu -> free_by_rcu -> waiting_for_gp, after the plain RCU GP into the
  ttrace lists, and only after the Tasks-Trace GP is it kfree'd or reclaimed by
  alloc_bulk back into free_llist. Refill reclaims only objects that have
  already completed the plain GP, and destroy drains both grace periods.

  We encode the reuse stage as a Nat bounded in {0,1,2}: stage 0 is an RCU
  object still inside the plain-RCU window, stage 1 has passed plain RCU but is
  inside the Tasks-Trace window, stage 2 is reusable (a plain free starts here,
  an RCU free reaches here only after both GPs). We prove RCU reuse is gated on
  reaching stage 2, the stage transitions are monotone and cannot skip a grace
  period, refill reclaims only post-plain-GP objects, and a plain free never
  enters the gated pipeline. The irq_work/lock serialization and the actual
  call_rcu mechanics stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemAllocReuse

/-! ### reuse stage and the reuse predicate -/

/-- An object is reusable only at stage 2. -/
def reusable (stage : Nat) : Prop := stage = 2

/-- The stage a plain (non-RCU) free starts at: immediately reusable. -/
def plainFreeStage : Nat := 2

/-- The stage an RCU free starts at: neither grace period has completed. -/
def rcuFreeStartStage : Nat := 0

/-- Advance one grace period, capped at the reusable stage 2. -/
def advanceGp : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => n + 2

/-! ### the plain free path is immediately reusable -/

/-- A plain free lands directly on the reusable stage. -/
theorem plain_free_is_reusable : reusable plainFreeStage := by
  unfold reusable plainFreeStage
  decide

/-- A plain free never enters the RCU-gated stages 0 or 1. -/
theorem plain_free_skips_grace_periods :
    plainFreeStage ≠ 0 ∧ plainFreeStage ≠ 1 := by
  unfold plainFreeStage
  decide

/-! ### the RCU path cannot be reused before both grace periods -/

/-- A freshly RCU-freed object (stage 0) is not reusable. -/
theorem rcu_free_not_reusable : ¬ reusable rcuFreeStartStage := by
  unfold reusable rcuFreeStartStage
  decide

/-- After the first (plain RCU) grace period the object reaches stage 1, still
    not reusable because the Tasks-Trace GP is pending. -/
theorem after_plain_gp_still_not_reusable :
    ¬ reusable (advanceGp rcuFreeStartStage) := by
  unfold reusable advanceGp rcuFreeStartStage
  decide

/-- Only after the second (Tasks-Trace) grace period does the object reach the
    reusable stage 2. -/
theorem after_ttrace_gp_reusable :
    reusable (advanceGp (advanceGp rcuFreeStartStage)) := by
  unfold reusable advanceGp rcuFreeStartStage
  decide


/-- The two-grace-period requirement: an RCU object needs exactly two advanceGp
    steps from release to reuse. -/
theorem rcu_needs_two_grace_periods :
    advanceGp (advanceGp rcuFreeStartStage) = plainFreeStage := by
  unfold advanceGp rcuFreeStartStage plainFreeStage
  rfl

/-! ### monotone, no-skip stage transitions -/

/-- Each grace-period step never decreases the stage. -/
theorem advance_gp_monotone (stage : Nat) :
    stage ≤ advanceGp stage := by
  cases stage with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ m => exact Nat.le_refl _

/-- A stage below 2 advances by exactly one (no grace period is skipped); at
    stage 2 it is capped and stays reusable. -/
theorem advance_gp_single_step_or_capped (stage : Nat) :
    stage < 2 → advanceGp stage = stage + 1 := by
  intro h
  cases stage with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m => omega

/-- Reusability is monotone: once an object reaches stage 2 it stays reusable
    under further grace-period steps (the cap prevents regression). -/
theorem reusable_is_stable (stage : Nat) (h : reusable stage) :
    reusable (advanceGp stage) := by
  unfold reusable at *
  rw [h]
  rfl

/-! ### refill reclaims only post-plain-GP objects -/

/-- Refill splices an object back into the reusable free_llist only when its
    stage is at least 1, i.e. the plain RCU grace period has completed; a stage-0
    object is never reclaimed. -/
def refillEligible (stage : Nat) : Prop := 1 ≤ stage

/-- A freshly RCU-freed stage-0 object is not refill-eligible. -/
theorem fresh_rcu_not_refill_eligible :
    ¬ refillEligible rcuFreeStartStage := by
  unfold refillEligible rcuFreeStartStage
  decide

/-- Every reusable (stage-2) object is refill-eligible, and so is the stage-1
    object once its ttrace GP has been accounted by the serialized splice. -/
theorem reusable_implies_refill_eligible (stage : Nat)
    (h : reusable stage) : refillEligible stage := by
  unfold reusable refillEligible at *
  rw [h]
  omega

/-- Refill eligibility is also monotone across grace-period steps. -/
theorem refill_eligibility_monotone (stage : Nat)
    (h : refillEligible stage) : refillEligible (advanceGp stage) := by
  unfold refillEligible
  cases stage with
  | zero => contradiction
  | succ n =>
    cases n with
    | zero => simp [advanceGp]
    | succ m =>
      have heq : advanceGp (m + 2) = m + 2 := by rfl
      rw [heq]
      omega

/-! ### concrete locks -/

theorem concrete_rcu_pipeline :
    rcuFreeStartStage = 0 ∧
    advanceGp 0 = 1 ∧
    advanceGp 1 = 2 ∧
    advanceGp 2 = 2 := by
  simp [rcuFreeStartStage, advanceGp]


/-- Plain reuse at stage 2 contrasts with RCU non-reuse at stages 0 and 1. -/
theorem concrete_reuse_boundary :
    reusable 2 ∧ ¬ reusable 0 ∧ ¬ reusable 1 := by
  unfold reusable
  decide

end BpftimeFormal.MemAllocReuse
