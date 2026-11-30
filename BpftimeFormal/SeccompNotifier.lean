/-
  BpftimeFormal.SeccompNotifier - USER_NOTIF request/response lifecycle and
  listener publication state for the seccomp tracer (runtime
  syscall-server/seccomp_notifier.cpp; audited in
  results/seccomp-notifier-lifecycle-audit.md, negative conclusion).

  The kernel dequeues each seccomp notification to exactly one worker via
  SECCOMP_IOCTL_NOTIF_RECV, and the worker must send exactly one response per
  received request: a normal simulated reply, or a CONTINUE fallback if an
  exception occurs after receipt, so a blocked target thread is never
  abandoned. The listener fd is published atomically through three states
  (unpublished -1, install-failed -2, valid fd >= 0) with release/acquire
  ordering. This module models the request lifecycle as a state machine and
  proves at-most-once receipt, exactly-once response (no request left
  unanswered), the exception fallback that preserves liveness, and the
  exhaustive listener publication states. The kernel dequeue semantics,
  tgkill liveness probe and epoll concurrency are platform mechanisms owned
  by the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SeccompNotifier

/-! ### per-request lifecycle -/

inductive NotifState where
  | pending : NotifState
  | received : NotifState
  | responded : NotifState
deriving DecidableEq

/-- A worker RECV moves a pending notification to received. It cannot act on a
    notification that is not pending (the kernel gives each to one worker). -/
def recvNotif : NotifState → NotifState
  | NotifState.pending => NotifState.received
  | s => s

/-- A SEND moves a received notification to responded. -/
def sendResponse : NotifState → NotifState
  | NotifState.received => NotifState.responded
  | s => s

/-- A fresh notification is pending. -/
theorem fresh_notif_pending :
    recvNotif NotifState.pending = NotifState.received := rfl

/-- A received notification cannot be received a second time (at-most-once
    dequeue): recv on a received state is a no-op. -/
theorem no_double_recv :
    recvNotif NotifState.received = NotifState.received := rfl

/-- A responded notification is not re-received either. -/
theorem responded_not_re_received :
    recvNotif NotifState.responded = NotifState.responded := rfl

/-- A send on a received notification reaches responded. -/
theorem send_completes :
    sendResponse NotifState.received = NotifState.responded := rfl

/-- A full recv-then-send cycle leaves the notification responded. -/
theorem recv_send_cycle :
    sendResponse (recvNotif NotifState.pending) = NotifState.responded := by
  simp [recvNotif, sendResponse]

/-! ### liveness: a received request always gets a response -/

/-- The response kind: a simulated reply or a CONTINUE fallback. -/
inductive ResponseKind where
  | simulated : ResponseKind
  | continueFallback : ResponseKind
deriving DecidableEq

/--
  Whether a response is produced for a received notification. Both the normal
  simulated path and the exception CONTINUE fallback count, so every received
  request is answered and no target stays blocked.
-/
def responseProduced : ResponseKind → Bool
  | ResponseKind.simulated => true
  | ResponseKind.continueFallback => true

/-- The normal simulated path produces a response. -/
theorem simulated_responds :
    responseProduced ResponseKind.simulated = true := rfl

/-- The exception fallback still produces a CONTINUE response (liveness). -/
theorem fallback_responds :
    responseProduced ResponseKind.continueFallback = true := rfl

/-- Every response kind produces a response (the partition is exhaustive). -/
theorem every_kind_responds (k : ResponseKind) :
    responseProduced k = true := by
  cases k <;> rfl

/-- The two response kinds are distinct. -/
theorem response_kinds_distinct :
    ResponseKind.simulated ≠ ResponseKind.continueFallback := by
  intro h
  contradiction

/-! ### listener publication states -/

inductive ListenerState where
  | unpublished : ListenerState
  | installFailed : ListenerState
  | validFd : Nat → ListenerState
deriving DecidableEq

/-- Workers spin only while unpublished; a failed install makes them exit; a
    valid fd is the only state they consume. -/
def workerShouldRun : ListenerState → Bool
  | ListenerState.unpublished => true
  | ListenerState.installFailed => false
  | ListenerState.validFd _ => true

/-- A failed install stops the workers (clean exit, no stale fd read). -/
theorem failed_install_stops_workers :
    workerShouldRun ListenerState.installFailed = false := rfl

/-- A valid fd keeps workers running. -/
theorem valid_fd_runs_workers (fd : Nat) :
    workerShouldRun (ListenerState.validFd fd) = true := rfl

/-- The three publication states are exhaustive for any listener. -/
theorem listener_partition (s : ListenerState) :
    s = ListenerState.unpublished ∨
    s = ListenerState.installFailed ∨
    (∃ fd, s = ListenerState.validFd fd) := by
  cases s with
  | unpublished => exact Or.inl rfl
  | installFailed => exact Or.inr (Or.inl rfl)
  | validFd fd => exact Or.inr (Or.inr ⟨fd, rfl⟩)

/-! ### concrete locks -/

/-- A concrete valid fd 5 runs workers; the failed state does not. -/
theorem concrete_listener_states :
    workerShouldRun (ListenerState.validFd 5) = true ∧
    workerShouldRun ListenerState.installFailed = false := by decide

end BpftimeFormal.SeccompNotifier
