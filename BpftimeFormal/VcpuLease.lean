/-
  BpftimeFormal.VcpuLease - thread-local BPF-exec frame and single vCPU lease
  lifecycle (runtime platform_utils bpftime_enter/leave_bpf_exec and
  my_sched_getcpu; audited in results/bpf-exec-vcpu-lease-audit.md, CBMC triad
  9/9 fixed, nesting and double-release mutants caught).

  A thread's exec state moves OUTSIDE_EXEC -> (lazy lease) -> a non-negative
  vCPU id or LEASE_EXHAUSTED, guarded by a boolean leased flag. enter succeeds
  only from OUTSIDE_EXEC so a nested call (e.g. a signal during exec) is
  rejected and opens no second frame; at most one vCPU is leased per frame;
  leave releases exactly once because it acts only when the leased flag is set,
  then clears the flag and returns to OUTSIDE_EXEC. This module models the
  frame and lease as explicit state machines and proves the nesting guard,
  at-most-one-lease, and flag-gated exactly-once release properties. The
  thread-local storage and sched trylock scanning are platform mechanisms
  owned by the source audit/CBMC triad.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.VcpuLease

/-! ### exec frame state -/

inductive ExecState where
  | outsideExec : ExecState
  | lazyUnset : ExecState
  | leased : Nat → ExecState
  | leaseExhausted : ExecState
deriving DecidableEq

/-- Whether the current frame holds a vCPU lease. -/
def holdsLease : ExecState → Bool
  | ExecState.leased _ => true
  | _ => false

/-! ### enter is allowed only from OUTSIDE_EXEC -/

/-- enter opens a frame only in the outside state. -/
def canEnter : ExecState → Bool
  | ExecState.outsideExec => true
  | _ => false

/-- A fresh enter from outside reaches the lazy-unset frame. -/
theorem enter_from_outside_succeeds :
    canEnter ExecState.outsideExec = true := rfl

/-- A nested enter from any non-outside state is rejected and leaves the frame
    state untouched (the guard is a pure predicate with no side effect). -/
theorem nested_enter_rejected (s : ExecState)
    (h : s ≠ ExecState.outsideExec) : canEnter s = false := by
  cases s with
  | outsideExec => contradiction
  | lazyUnset => rfl
  | leased _ => rfl
  | leaseExhausted => rfl

/-! ### at most one vCPU lease per frame -/

/-- Leasing transitions lazy-unset to a held vCPU id; any later getcpu finds the
    frame already non-lazy and cannot take another lease. -/
inductive LeaseStep where
  | takeLease : Nat → LeaseStep
  | noLeaseAvailable : LeaseStep
deriving DecidableEq

/-- Apply a lease attempt to the frame. -/
def applyLease : ExecState → LeaseStep → ExecState
  | ExecState.lazyUnset, LeaseStep.takeLease cpu => ExecState.leased cpu
  | ExecState.lazyUnset, LeaseStep.noLeaseAvailable => ExecState.leaseExhausted
  | s, _ => s

/-- A lease taken from lazy-unset produces a held-lease state. -/
theorem lease_taken_held (cpu : Nat) :
    applyLease ExecState.lazyUnset (LeaseStep.takeLease cpu) = ExecState.leased cpu := rfl

/-- Once a lease is held, further lease attempts do not change the frame (no
    second lease). -/
theorem held_lease_not_re_leased (cpu1 cpu2 : Nat) :
    applyLease (ExecState.leased cpu1) (LeaseStep.takeLease cpu2) =
      ExecState.leased cpu1 := rfl

/-- An exhausted frame never takes a lease. -/
theorem exhausted_never_leases (cpu : Nat) :
    applyLease ExecState.leaseExhausted (LeaseStep.takeLease cpu) =
      ExecState.leaseExhausted := rfl

/-- A held-lease state reports the leased flag true. -/
theorem leased_flag_true (cpu : Nat) :
    holdsLease (ExecState.leased cpu) = true := rfl

/-- Non-leased states report the flag false. -/
theorem non_leased_flag_false :
    holdsLease ExecState.outsideExec = false ∧
    holdsLease ExecState.lazyUnset = false ∧
    holdsLease ExecState.leaseExhausted = false := by
  simp [holdsLease]

/-! ### flag-gated exactly-once release -/

/-- leave releases back to outside only when a lease is held; otherwise the
    frame is already non-leased and leave is a no-op. -/
def applyLeave : ExecState → ExecState
  | ExecState.leased _ => ExecState.outsideExec
  | s => s

/-- A leased frame is released exactly once to outside. -/
theorem leased_leave_to_outside (cpu : Nat) :
    applyLeave (ExecState.leased cpu) = ExecState.outsideExec := rfl

/-- After release the leased flag is cleared. -/
theorem release_clears_flag (cpu : Nat) :
    holdsLease (applyLeave (ExecState.leased cpu)) = false := by
  simp [applyLeave, holdsLease]

/-- A frame that never leased (exhausted) releases nothing. -/
theorem exhausted_leave_noop :
    applyLeave ExecState.leaseExhausted = ExecState.leaseExhausted := rfl

/-- A duplicate leave on an already-outside frame cannot double-release. -/
theorem duplicate_leave_noop :
    applyLeave ExecState.outsideExec = ExecState.outsideExec := rfl

/-! ### concrete locks -/

/-- A concrete nested enter while holding cpu 3 is rejected. -/
theorem concrete_nested_enter_rejected :
    canEnter (ExecState.leased 3) = false := by decide

/-- A concrete lease of cpu 5 is held and then released to outside. -/
theorem concrete_lease_release_cycle :
    applyLeave (applyLease ExecState.lazyUnset (LeaseStep.takeLease 5)) =
      ExecState.outsideExec := by decide

end BpftimeFormal.VcpuLease
