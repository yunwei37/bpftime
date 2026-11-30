/-
  BpftimeFormal.StructOpsSleepable - the verifier's default-deny for sleepable
  struct_ops programs and the one-way soundness of check_member.

  Source audit:
  results/linux-kernel-findings/structops-sleepable-check-member-audit.md
  (negative; commit fcd1857c check_struct_ops_btf_id and bpf_qdisc_check_member).
  StructOpsRefLeak covers reference-count leakage; this module is orthogonal and
  covers the sleepable-context reliability rule. A sleepable BPF program may sleep,
  so it must never be placed in an atomic context (softirq/spinlock/RCU). Before
  the fix a struct_ops without its own check_member let any sleepable program
  through; the fix adds a default deny and requires a subsystem to opt in
  explicitly via check_member, which admits sleepable only for members that run
  in a sleepable (process/rtnl) context. We model the struct-ops kind, the member
  execution context and the verifier decision, then prove the one-way soundness
  invariant: every accepted sleepable program lands on a sleepable member, the
  no-check default always rejects, the explicit qdisc gate rejects the atomic
  member and admits the init member, and non-sleepable programs are unaffected.
  The full lockdep dependency tracking stays in the source audit; no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.StructOpsSleepable

/-! ### execution context, struct-ops kind and member identity -/

/-- The kernel context in which a struct_ops member is invoked. -/
inductive Ctx where
  | atomic : Ctx
  | canSleep : Ctx
deriving DecidableEq

/-- Whether the struct_ops supplies an explicit check_member. -/
inductive OpsKind where
  | noCheck : OpsKind
  | explicit : OpsKind
deriving DecidableEq

/-- The representative qdisc members: init/destroy run under rtnl (sleepable),
    the other members run in an atomic context. -/
inductive Member where
  | init : Member
  | atomic : Member
deriving DecidableEq

/-- Map a member to its real execution context. -/
def memberCtx (m : Member) : Ctx :=
  match m with
  | Member.init => Ctx.canSleep
  | Member.atomic => Ctx.atomic

/-- The explicit qdisc check_member opt-in: only the sleepable member admits a
    sleepable program. -/
def explicitAllowsSleep (m : Member) : Bool :=
  match m with
  | Member.init => true
  | Member.atomic => false

/-! ### the verifier decision after the fix -/

/-- A non-sleepable program is always fine; a sleepable program is rejected by the
    no-check default and otherwise gated by the explicit check_member. -/
def verifierAccepts (kind : OpsKind) (m : Member) (sleepable : Bool) : Bool :=
  if not sleepable then true
  else match kind with
    | OpsKind.noCheck => false
    | OpsKind.explicit => explicitAllowsSleep m

/-! ### the one-way soundness invariant -/

/-- Every accepted sleepable program is placed on a member whose context can
    sleep. This is the reliability property the lockdep invalid-wait splat would
    violate; it is one-way (a conservative reject of a sleepable member is fine). -/
theorem accepted_sleepable_implies_sleepable_ctx (kind : OpsKind) (m : Member)
    (h : verifierAccepts kind m true = true) :
    memberCtx m = Ctx.canSleep := by
  cases kind with
  | noCheck => simp [verifierAccepts] at h
  | explicit =>
      cases m with
      | init => rfl
      | atomic => simp [verifierAccepts, explicitAllowsSleep] at h

/-- The no-check default rejects every sleepable program regardless of member. -/
theorem no_check_default_denies_sleepable (m : Member) :
    verifierAccepts OpsKind.noCheck m true = false := by
  cases m <;> simp [verifierAccepts]

/-! ### the explicit qdisc gate admits only the sleepable member -/

theorem qdisc_atomic_sleepable_rejected :
    verifierAccepts OpsKind.explicit Member.atomic true = false := by
  simp [verifierAccepts, explicitAllowsSleep]

theorem qdisc_init_sleepable_allowed :
    verifierAccepts OpsKind.explicit Member.init true = true := by
  simp [verifierAccepts, explicitAllowsSleep]

/-- An explicit-gate rejection corresponds exactly to an atomic-context member,
    so the opt-in never opens an atomic path to a sleepable program. -/
theorem explicit_rejection_marks_atomic_ctx (m : Member)
    (h : verifierAccepts OpsKind.explicit m true = false) :
    memberCtx m = Ctx.atomic := by
  cases m with
  | init => simp [verifierAccepts, explicitAllowsSleep] at h
  | atomic => rfl

/-! ### non-sleepable programs are unaffected by the new rule -/

theorem non_sleepable_always_accepted (kind : OpsKind) (m : Member) :
    verifierAccepts kind m false = true := by
  cases kind <;> cases m <;> simp [verifierAccepts]

/-! ### concrete 12-space anchor locks -/

/-- The six anchor verdicts the audit enumerates across (kind x member x
    sleepable), including the default-deny and the rtnl exemption. -/
theorem concrete_anchor_table :
    verifierAccepts OpsKind.noCheck Member.init true = false ∧
    verifierAccepts OpsKind.noCheck Member.atomic true = false ∧
    verifierAccepts OpsKind.noCheck Member.init false = true ∧
    verifierAccepts OpsKind.explicit Member.init true = true ∧
    verifierAccepts OpsKind.explicit Member.atomic true = false ∧
    verifierAccepts OpsKind.explicit Member.atomic false = true := by
  simp [verifierAccepts, explicitAllowsSleep]
  <;> decide

end BpftimeFormal.StructOpsSleepable
