/-
  BpftimeFormal.PercpuInitFd - the percpu_array_map_kernel_user dead-initializer
  defect: an fd initializer that is never called leaves the kernel fd at its
  invalid default so every map operation fails.

  Source audit:
  results/percpu-array-kernel-user-init-finding-20261129.md (whole map type
  inoperative on mainline a0afcb8 since #68, fixed in 040cf8b). init_map_fd is
  the only writer of kernel_map_fd (default -1) but has no call site, so the fd
  stays invalid for the object's lifetime and all four operations (lookup /
  update / delete / get_next_key) issue libbpf syscalls against fd -1, always
  returning nullptr or -EBADF.

  We model the fd as a nonnegative tag where 0 is the invalid marker (the Nat
  stand-in for C -1), the initializer as a transition that would move the fd to
  a positive tag, and the operation outcome as a validity check on the current
  fd. We prove: without ever applying the initializer the fd remains invalid
  and every operation fails (the inoperative-type witness); applying the
  initializer once yields a held fd on which operations succeed (the fix); an
  operation never turns an invalid fd into a valid one by itself (no implicit
  init), and the four operations share the same single-fd validity gate so they
  fail or succeed together. The libbpf syscall errno semantics stay in the
  source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PercpuInitFd

/-! ### fd tag space: 0 is the invalid (C -1) marker -/

/-- A valid open fd is a positive tag; tag zero means no fd is held. -/
def fdValid (fdTag : Nat) : Prop := 0 < fdTag

/-- The default kernel_map_fd before any successful initialization is invalid. -/
def defaultFd : Nat := 0

/-- The default fd is not a valid open fd. -/
theorem default_fd_invalid : ¬ fdValid defaultFd := by
  unfold fdValid defaultFd
  decide

/-! ### the initializer transition and the no-call invariant -/

/-- The init transition: an invalid fd is replaced by the positive opened fd;
    an already-valid fd is left unchanged (no re-open). -/
def initFd : Nat → Nat → Nat
  | 0, opened => opened
  | current, _opened => current

/-- Applying the initializer to the default fd yields the opened fd. -/
theorem init_sets_opened_fd (opened : Nat) (_h : 0 < opened) :
    initFd defaultFd opened = opened := by
  unfold initFd defaultFd
  rfl

/-- After initialization with a positive fd the fd is valid. -/
theorem initialized_fd_is_valid (opened : Nat) (h : 0 < opened) :
    fdValid (initFd defaultFd opened) := by
  rw [init_sets_opened_fd opened h]
  exact h

/-- Without the initializer the fd stays at the invalid default, because no
    operation mutates the fd (runOp only reads it). -/
theorem no_init_fd_invalid :
    fdValid defaultFd = False := by
  unfold fdValid defaultFd
  decide

/-! ### operation outcome gated on fd validity -/

/-- The four map operations all run a libbpf syscall against the current fd; an
    invalid fd makes every operation fail. -/
inductive OpKind where
  | lookup : OpKind
  | update : OpKind
  | delete : OpKind
  | nextKey : OpKind

/-- The outcome of one operation: success only when the fd is valid. -/
inductive OpOutcome where
  | success : OpOutcome
  | badFd : OpOutcome

/-- The single validity gate shared by all four operations: fd tag zero (the
    invalid marker) fails, any positive tag succeeds. -/
def runOp : Nat → OpKind → OpOutcome
  | 0, _kind => OpOutcome.badFd
  | _n + 1, _kind => OpOutcome.success

/-- On the invalid default fd every operation returns the bad-fd outcome. -/
theorem any_op_on_default_fails (kind : OpKind) :
    runOp defaultFd kind = OpOutcome.badFd := by
  unfold runOp defaultFd
  rfl

/-- All four named operations fail identically on the uninitialized fd. -/
theorem all_four_ops_fail_without_init :
    runOp defaultFd OpKind.lookup = OpOutcome.badFd ∧
    runOp defaultFd OpKind.update = OpOutcome.badFd ∧
    runOp defaultFd OpKind.delete = OpOutcome.badFd ∧
    runOp defaultFd OpKind.nextKey = OpOutcome.badFd := by
  unfold runOp defaultFd
  simp

/-- On a valid initialized fd every operation is permitted through the gate. -/
theorem any_op_on_valid_fd_succeeds (fdTag : Nat) (kind : OpKind)
    (h : 0 < fdTag) :
    runOp fdTag kind = OpOutcome.success := by
  cases fdTag with
  | zero => omega
  | succ n => rfl

/-- An operation cannot conjure a valid fd: running it on an invalid fd keeps
    the outcome bad, so there is no implicit initialization path. -/
theorem op_does_not_initialize (fdTag : Nat) (kind : OpKind)
    (h : ¬ fdValid fdTag) :
    runOp fdTag kind = OpOutcome.badFd := by
  have h0 : fdTag = 0 := by
    unfold fdValid at h
    omega
  rw [h0]
  rfl

/-! ### the full fix path: init then operations succeed -/

/-- After one initializer call on the default fd, subsequent operations succeed
    (the map type becomes operative), contrasting with the dead-code baseline. -/
theorem fixed_path_operates (opened : Nat) (kind : OpKind) (h : 0 < opened) :
    runOp (initFd defaultFd opened) kind = OpOutcome.success := by
  rw [init_sets_opened_fd opened h]
  exact any_op_on_valid_fd_succeeds opened kind h

/-- The baseline (no init) and the fix (one init) disagree on the outcome of the
    same operation, which is the structural content of the defect. -/
theorem baseline_vs_fix_disagree (opened : Nat) (h : 0 < opened) :
    runOp defaultFd OpKind.lookup ≠
    runOp (initFd defaultFd opened) OpKind.lookup := by
  rw [any_op_on_default_fails OpKind.lookup,
      fixed_path_operates opened OpKind.lookup h]
  simp

/-! ### concrete decide locks -/

/-- The default fd 0 is invalid; an opened fd 4 is valid. -/
theorem concrete_fd_validity :
    ¬ fdValid 0 ∧ fdValid 4 := by
  unfold fdValid
  decide

/-- Lookup on fd 0 fails; lookup on fd 4 succeeds. -/
theorem concrete_op_gate :
    runOp 0 OpKind.lookup = OpOutcome.badFd ∧
    runOp 4 OpKind.lookup = OpOutcome.success := by simp [runOp]

end BpftimeFormal.PercpuInitFd
