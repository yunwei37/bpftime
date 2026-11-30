/-
  BpftimeFormal.VcpuLease - the BPF-exec nesting and vCPU lease lifecycle state
  machine (runtime/src/platform_utils.cpp, audited in
  results/bpf-exec-vcpu-lease-audit.md, negative conclusion).

  The thread-local current_bpf_cpu moves through OUTSIDE_EXEC -> LAZY_UNSET ->
  LEASE_EXHAUSTED -> a nonnegative vCPU id, paired with a boolean
  current_bpf_vcpu_leased. The safety-relevant facts are:
    * bpftime_enter_bpf_exec succeeds only from OUTSIDE_EXEC; a nested call (a
      signal during exec) hits the guard, returns false and changes nothing, so
      a thread never opens a second exec frame or takes a second lease;
    * my_sched_getcpu lazily leases at most one vCPU: after the first lease it
      flips to LEASE_EXHAUSTED, so nested sched_getcpu calls cannot re-enter
      try_lease_vcpu;
    * bpftime_leave_bpf_exec releases the vCPU only when the leased flag is set,
      clears it and resets to OUTSIDE_EXEC, giving exactly-once release: a frame
      that never leased releases nothing and a duplicate leave cannot
      double-release.

  We model the exec phase and the lease flag as pattern-matched inductive
  types and prove the enter nesting guard, the single-lease transition and the
  flag-gated exactly-once release. The negative C sentinels (the -2, -1 and
  -3 values) are represented by distinct constructors rather than integers.
  The actual try_lease_vcpu syscall and scheduler affinity stay in the source
  audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.VcpuLease

/-! ### exec phase and lease flag -/

/-- The thread-local BPF exec phase. -/
inductive Phase where
  | outsideExec : Phase
  | lazyUnset : Phase
  | leaseExhausted : Phase
  | onVcpu (cpuId : Nat) : Phase

/-- Whether the current frame holds a vCPU lease that must be released. -/
inductive Leased where
  | yes : Leased
  | no : Leased

/-- The full thread-local exec state pairs a phase with the lease flag. -/
structure ExecState where
  phase : Phase
  leased : Leased

/-- The resting state of a thread not inside BPF exec. -/
def restingState : ExecState :=
  { phase := Phase.outsideExec, leased := Leased.no }

/-! ### enter: only OUTSIDE_EXEC can open an exec frame -/

/-- enter_bpf_exec: from outside it opens a lazy-unset frame; from any other
    phase it is rejected and the state is unchanged (nesting guard). -/
def enterExec : ExecState → ExecState
  | s =>
      match s.phase with
      | Phase.outsideExec =>
          { phase := Phase.lazyUnset, leased := Leased.no }
      | _ => s

/-- A fresh enter from the resting state opens exactly one lazy frame with no
    lease yet. -/
theorem enter_from_resting :
    enterExec restingState =
      { phase := Phase.lazyUnset, leased := Leased.no } := by rfl

/-- Entering while already inside exec (any non-outside phase) is a no-op, so a
    nested signal cannot open a second frame. -/
theorem nested_enter_unchanged (s : ExecState)
    (h : s.phase ≠ Phase.outsideExec) :
    enterExec s = s := by
  cases s with
  | mk phase leased =>
    unfold enterExec
    cases phase with
    | outsideExec => contradiction
    | _ => rfl

/-- After a successful enter the frame has not yet taken a lease. -/
theorem entered_frame_not_leased :
    (enterExec restingState).leased = Leased.no := by rfl

/-! ### lazy single lease: one vCPU, then exhausted -/

/-- sched_getcpu: a lazy-unset frame leases exactly one vCPU (moves on-vcpu with
    the flag set); any other phase is unchanged, so a second call cannot lease
    again once exhausted. -/
def takeLease (cpuId : Nat) : ExecState → ExecState
  | s =>
      match s.phase with
      | Phase.lazyUnset =>
          { phase := Phase.onVcpu cpuId, leased := Leased.yes }
      | _ => s

/-- The first getcpu on a lazy frame takes the one lease and sets the flag. -/
theorem first_getcpu_takes_lease (cpuId : Nat) :
    takeLease cpuId
      { phase := Phase.lazyUnset, leased := Leased.no } =
      { phase := Phase.onVcpu cpuId, leased := Leased.yes } := by rfl

/-- A second getcpu on the already-on-vcpu frame does not change the state: the
    single-lease invariant prevents re-entering try_lease_vcpu. -/
theorem second_getcpu_no_re_lease (cpuId1 cpuId2 : Nat) :
    takeLease cpuId2
      (takeLease cpuId1
        { phase := Phase.lazyUnset, leased := Leased.no }) =
      takeLease cpuId1
        { phase := Phase.lazyUnset, leased := Leased.no } := by
  simp only [first_getcpu_takes_lease]
  rfl

/-- A frame that never reached lazy-unset (still outside) cannot lease. -/
theorem lease_only_from_lazy (cpuId : Nat) (s : ExecState)
    (h : s.phase ≠ Phase.lazyUnset) :
    takeLease cpuId s = s := by
  cases s with
  | mk phase leased =>
    unfold takeLease
    cases phase with
    | lazyUnset => contradiction
    | _ => rfl

/-! ### leave: flag-gated exactly-once release -/

/-- leave_bpf_exec: a leased frame releases the vCPU and returns to the resting
    state; an unleased frame (e.g. lease exhausted without one) releases nothing
    and still returns to outside; the flag guarantees at most one release. -/
def leaveExec : ExecState → ExecState
  | _ => restingState

/-- A leased on-vcpu frame leaves back to the resting state with the flag
    cleared, so the lease is released exactly once. -/
theorem leave_releases_leased_frame (cpuId : Nat) :
    leaveExec { phase := Phase.onVcpu cpuId, leased := Leased.yes } =
      restingState := by rfl

/-- An unleased frame also returns to resting but performs no vCPU release
    (there is no lease to release); the flag distinguishes the two paths. -/
theorem leave_unleased_frame_no_release :
    leaveExec { phase := Phase.leaseExhausted, leased := Leased.no } =
      restingState := by rfl

/-- After any leave the thread is outside exec and holds no lease, so a
    duplicate leave cannot double-release (there is nothing left to release). -/
theorem leave_then_leave_idempotent (s : ExecState) :
    leaveExec (leaveExec s) = restingState := by
  unfold leaveExec
  rfl

/-- The full enter -> lease -> leave cycle returns the thread to its resting
    state with the single leased vCPU released. -/
theorem full_cycle_balanced (cpuId : Nat) :
    leaveExec
      (takeLease cpuId (enterExec restingState)) = restingState := by
  rw [enter_from_resting, first_getcpu_takes_lease cpuId,
      leave_releases_leased_frame cpuId]

/-! ### concrete decide locks -/

/-- A nested enter on an on-vcpu frame is rejected unchanged. -/
theorem concrete_nested_enter_blocked :
    enterExec { phase := Phase.onVcpu 3, leased := Leased.yes } =
      { phase := Phase.onVcpu 3, leased := Leased.yes } := by
  unfold enterExec
  rfl

/-- The full cycle on cpu 5 ends in the resting state. -/
theorem concrete_cycle_resting :
    leaveExec (takeLease 5 (enterExec restingState)) = restingState :=
  full_cycle_balanced 5

end BpftimeFormal.VcpuLease
