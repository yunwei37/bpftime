/-
  BpftimeFormal.ErrnoGuard — UNBOUNDED theorems for the hot-path errno
  save/restore contract (bpftime RAII `struct errno_guard` in
  runtime/src/bpf_helper.cpp:193 and the manual saved_errno sites audited in
  results/errno-save-restore-audit.md).

  An inner helper operation is modelled as an arbitrary function from the entry
  host errno to a pair (bpfReturnCode, hostErrnoAfter): the BPF helper return
  code and the host errno are two DISTINCT channels. The guard saves the entry
  errno, runs the inner op (which may clobber host errno arbitrarily), and on
  every exit restores the saved value while passing the BPF return code through
  unchanged. Theorems hold for ANY inner function, which is exactly the RAII
  "restored on every exit path" guarantee. The concrete per-callsite data-flow
  coverage (and the errno=42 retention test) lives in the audit/real unit tests.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ErrnoGuard

/--
  A guarded execution. `inner entry` produces the BPF return code and whatever
  it leaves in host errno; the guard discards the latter and restores `entry`.
-/
def withErrnoGuard (entry : Nat) (inner : Nat → Nat × Nat) : Nat × Nat :=
  let r := inner entry
  (r.1, entry)

/-- The guard always restores the entry host errno, regardless of the inner op. -/
theorem guard_restores_errno (entry : Nat) (inner : Nat → Nat × Nat) :
    (withErrnoGuard entry inner).2 = entry := by
  unfold withErrnoGuard
  simp

/-- The guard passes the BPF return code through unchanged. -/
theorem guard_preserves_retcode (entry : Nat) (inner : Nat → Nat × Nat) :
    (withErrnoGuard entry inner).1 = (inner entry).1 := by
  unfold withErrnoGuard
  simp

/-- The restored host errno does not depend on what the inner op did to errno. -/
theorem restored_errno_independent_of_inner (entry : Nat)
    (inner1 inner2 : Nat → Nat × Nat) :
    (withErrnoGuard entry inner1).2 = (withErrnoGuard entry inner2).2 := by
  unfold withErrnoGuard
  simp

/--
  Two inner operations that return the same BPF code are observationally equal
  under the guard even if they clobber host errno differently: the BPF code is
  preserved and the host errno is restored in both cases.
-/
theorem same_retcode_same_observable (entry : Nat)
    (inner1 inner2 : Nat → Nat × Nat)
    (hret : (inner1 entry).1 = (inner2 entry).1) :
    withErrnoGuard entry inner1 = withErrnoGuard entry inner2 := by
  unfold withErrnoGuard
  exact Prod.ext hret rfl

/-- Nested guards: the inner guard restores first, the outer still sees entry. -/
def nestedGuard (entry : Nat) (inner : Nat → Nat × Nat) : Nat × Nat :=
  withErrnoGuard entry (fun x => withErrnoGuard x inner)

/-- Nesting guards does not change the restored host errno. -/
theorem nested_guard_restores_entry (entry : Nat) (inner : Nat → Nat × Nat) :
    (nestedGuard entry inner).2 = entry := by
  unfold nestedGuard withErrnoGuard
  simp

/-- Nesting guards does not alter the BPF return code. -/
theorem nested_guard_preserves_retcode (entry : Nat) (inner : Nat → Nat × Nat) :
    (nestedGuard entry inner).1 = (inner entry).1 := by
  unfold nestedGuard withErrnoGuard
  simp

/--
  Concrete lock of the test_process_filter.cpp:96 contract: entering with
  errno=42 and an inner op that smashes errno to 9999 still returns host errno
  42 after the guard.
-/
theorem errno_42_preserved_through_clobber :
    (withErrnoGuard 42 (fun _ => (0, 9999))).2 = 42 := by
  unfold withErrnoGuard
  simp

/-- The BPF EINVAL code (22) can be returned while host errno stays restored. -/
theorem bpf_einval_decoupled_from_host_errno (entry : Nat) :
    (withErrnoGuard entry (fun _ => (22, 13))).1 = 22 ∧
    (withErrnoGuard entry (fun _ => (22, 13))).2 = entry := by
  unfold withErrnoGuard
  constructor <;> simp

/-- A guarded run is fully characterized by the inner BPF code and the entry
    errno; the inner host-errno component is irrelevant. -/
theorem guard_characterization (entry : Nat) (inner : Nat → Nat × Nat) :
    withErrnoGuard entry inner = ((inner entry).1, entry) := by
  unfold withErrnoGuard
  simp

end BpftimeFormal.ErrnoGuard
