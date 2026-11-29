/-
  BpftimeFormal.Fd — UNBOUNDED syscall-server virtual-fd lifecycle model.

  Plan §6.2 backlog item 8 (the Lean half). Two contracts are proved for all
  inputs, not a bounded fd table:

  1. Namespace disjointness: kernel fds live below a reserved base while
     bpftime virtual ("mock") fds are allocated at/above that base, so a mock
     fd can never alias a kernel fd:  mock_fds ∩ kernel_fds = ∅.
  2. Reference-count conservation over an arbitrary sequence of open/dup/close
     operations. A well-formed sequence threads the same state transitions as
     the runner and only closes when a live handle exists; under that condition
     the final live count equals the initial count plus acquisitions minus
     closes, and never goes negative.
  3. The dup3 equal-fd guard: oldfd == newfd is always rejected (EINVAL), while
     a distinct pair is never blocked — the unbounded form of the bounded z3
     P1/P4 properties.
-/

namespace BpftimeFormal.Fd

/-- Kernel fds occupy [0, RESERVED_BASE); virtual fds start at the base. -/
def reservedBase : Nat := 65536

/-- A kernel fd is any natural below the reserved base. -/
def isKernelFd (fd : Nat) : Bool := fd < reservedBase

/-- Virtual mock fds are handed out in the reserved high band. -/
def mockFd (n : Nat) : Nat := reservedBase + n

/--
  Namespace disjointness (unbounded): every mock fd is at/above the reserved
  base while every kernel fd is strictly below it, so they can never be equal.
-/
theorem mock_and_kernel_fds_disjoint (n : Nat) {k : Nat}
    (hk : isKernelFd k = true) : mockFd n ≠ k := by
  have hk' : k < reservedBase := by simpa [isKernelFd] using hk
  have hmn : reservedBase ≤ mockFd n := by
    unfold mockFd
    exact Nat.le_add_right reservedBase n
  have hlt : k < mockFd n := Nat.lt_of_lt_of_le hk' hmn
  exact (Nat.ne_of_lt hlt).symm

/-- Lifecycle operations affecting one object's reference count. -/
inductive Op where
  | openF : Op
  | dupF : Op
  | closeF : Op
deriving Repr, BEq, DecidableEq

/-- One guarded transition; a close with no live handle is a no-op (never -1). -/
def step (live : Nat) : Op → Nat
  | .openF  => live + 1
  | .dupF   => live + 1
  | .closeF => if live = 0 then 0 else live - 1

private def countAcquire : List Op → Nat
  | [] => 0
  | (.openF) :: t => 1 + countAcquire t
  | (.dupF) :: t => 1 + countAcquire t
  | (.closeF) :: t => countAcquire t

private def countClose : List Op → Nat
  | [] => 0
  | (.closeF) :: t => 1 + countClose t
  | _ :: t => countClose t

/-- Structural left-fold over the operation sequence, carrying live count. -/
def runFrom (live : Nat) : List Op → Nat
  | [] => live
  | o :: t => runFrom (step live o) t

/-- Run a full sequence starting from zero live handles. -/
def run (ops : List Op) : Nat := runFrom 0 ops

/--
  Well-formedness threads the same transitions as `runFrom`, requiring a
  positive live count before every close. Hence the runner's zero-clamp branch
  is unreachable on a well-formed sequence.
-/
def wellFormedFrom (live : Nat) : List Op → Bool
  | [] => true
  | .openF :: t => wellFormedFrom (live + 1) t
  | .dupF :: t => wellFormedFrom (live + 1) t
  | .closeF :: t => (0 < live) && wellFormedFrom (live - 1) t

/-- A sequence started from zero is well formed in the same sense. -/
def wellFormed (ops : List Op) : Bool := wellFormedFrom 0 ops

/--
  Generalized reference-count conservation (unbounded, structural induction
  generalizing the accumulator): for a well-formed sequence, runFrom live equals
  live + acquisitions - closes.
-/
theorem runFrom_balance : ∀ (live : Nat) (ops : List Op),
    wellFormedFrom live ops = true →
    runFrom live ops = live + countAcquire ops - countClose ops := by
  intro live ops
  induction ops generalizing live with
  | nil =>
      intro _
      simp [runFrom, countAcquire, countClose]
  | cons o t ih =>
      intro h
      cases o with
      | openF =>
          simp [runFrom, step, countAcquire, countClose, wellFormedFrom] at h ⊢
          rw [ih (live + 1) h] <;> omega
      | dupF =>
          simp [runFrom, step, countAcquire, countClose, wellFormedFrom] at h ⊢
          rw [ih (live + 1) h] <;> omega
      | closeF =>
          simp [wellFormedFrom] at h
          have hpos : 0 < live := h.1
          have hnz : live ≠ 0 := by omega
          have hwf : wellFormedFrom (live - 1) t = true := h.2
          have hstep : step live .closeF = live - 1 := by
            simp [step, hnz]
          simp [runFrom, hstep, countAcquire, countClose]
          rw [ih (live - 1) hwf] <;> omega

/--
  Reference-count conservation from zero: live count equals acquisitions minus
  closes for every well-formed sequence.
-/
theorem refcount_conservation (ops : List Op) (h : wellFormed ops = true) :
    run ops = countAcquire ops - countClose ops := by
  have := runFrom_balance 0 ops h
  simpa [run] using this

/-- Live-handle count is always non-negative. -/
theorem live_count_nonneg (ops : List Op) : 0 ≤ run ops := Nat.zero_le _

/-- Executable sanity: open, dup, close, open leaves 3-1 = 2 live handles. -/
theorem sample_sequence_live_count :
    run [.openF, .dupF, .closeF, .openF] = 2 := by decide

/-- A close on an empty table is a guarded no-op, never producing a negative. -/
theorem close_on_empty_is_noop : run [.closeF, .openF] = 1 := by decide

/-- dup3 equal-fd guard: an equal pair is always rejected. -/
def equalGuard (oldfd newfd : Nat) : Bool := oldfd == newfd

theorem equal_fd_always_rejected (fd : Nat) : equalGuard fd fd = true := by
  simp [equalGuard]

/-- A genuinely distinct pair is never blocked by the equal-fd guard. -/
theorem distinct_fd_never_guarded {oldfd newfd : Nat}
    (hne : oldfd ≠ newfd) : equalGuard oldfd newfd = false := by
  have : (oldfd == newfd) = false := beq_false_of_ne hne
  simpa [equalGuard] using this

end BpftimeFormal.Fd
