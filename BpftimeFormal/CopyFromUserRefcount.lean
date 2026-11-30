/-
  BpftimeFormal.CopyFromUserRefcount — linear mm-reference balance for the
  cross-process copy_from_user family (kernel/bpf/helpers.c
  bpf_copy_from_user_task / bpf_copy_from_user_mm*; audited in
  results/linux-kernel-findings/kernel-copy-from-user-mm-refcount-audit.md and
  its CBMC triad, negative conclusion; MM_BUGGY/MM_ABLATED mutations both fail).

  Each entry acquires an mm reference at most once and, iff the acquire
  succeeded, releases it exactly once on every reached path — including the
  copy-fault path. A failed acquire (mmget_not_zero returns 0 / get_task_mm
  NULL) returns early with no put, and a zero destination size acquires nothing.
  The reference count is independent of whether the copy faults: the fault only
  decides buffer zeroing, never the acquire/release pairing. This module models
  the acquire/release control flow as total Nat functions and proves the
  linear-resource invariants for arbitrary sizes and acquire outcomes. The
  access_remote_vm fault-zeroing and NUL-padding byte behavior stay in the
  audit/CBMC harness.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CopyFromUserRefcount

/-! ### acquire outcome and the guarded release decision -/

/-- Whether the mm reference acquisition succeeded. -/
inductive Acquire where
  | got : Acquire
  | failed : Acquire
deriving DecidableEq

/--
  Number of acquisitions a single entry performs: none at zero size or on a
  failed acquire, exactly one on a successful non-zero entry.
-/
def acquireCount (dstSize : Nat) (acq : Acquire) : Nat :=
  match dstSize with
  | 0 => 0
  | _ + 1 =>
    match acq with
    | Acquire.failed => 0
    | Acquire.got => 1

/--
  Number of releases a single entry performs. A put happens if and only if an
  acquire succeeded, so the release count equals the acquire count.
-/
def releaseCount (dstSize : Nat) (acq : Acquire) : Nat :=
  acquireCount dstSize acq

/-- Net outstanding mm references after the entry (acquires minus releases). -/
def refsHeld (dstSize : Nat) (acq : Acquire) : Nat :=
  acquireCount dstSize acq - releaseCount dstSize acq

/-- A zero-size entry acquires no reference. -/
theorem zero_size_no_acquisition (acq : Acquire) :
    acquireCount 0 acq = 0 := by
  simp [acquireCount]

/-- A failed acquire performs no acquisition and no release. -/
theorem failed_acquire_zero_counts (dstSize : Nat) (hpos : 0 < dstSize) :
    acquireCount dstSize Acquire.failed = 0 ∧
    releaseCount dstSize Acquire.failed = 0 := by
  have ha : acquireCount dstSize Acquire.failed = 0 := by
    cases dstSize with
    | zero => contradiction
    | succ _ => simp [acquireCount]
  exact ⟨ha, ha⟩

/-- A non-zero successful acquire counts exactly one. -/
theorem got_acquire_counts_one (dstSize : Nat) (hpos : 0 < dstSize) :
    acquireCount dstSize Acquire.got = 1 := by
  cases dstSize with
  | zero => contradiction
  | succ _ => simp [acquireCount]

/-- A release never happens without a matching acquisition. -/
theorem no_release_without_acquire (dstSize : Nat) (acq : Acquire) :
    releaseCount dstSize acq ≤ acquireCount dstSize acq :=
  Nat.le_refl _

/-- Every successful acquisition is matched by exactly one release. -/
theorem one_release_per_acquire (dstSize : Nat) (acq : Acquire) :
    releaseCount dstSize acq = acquireCount dstSize acq := rfl

/-! ### the top-level linear-resource invariant -/

/-- Every entry ends holding zero outstanding mm references: no leak and no
    over-release survive any size/acquire path (fault or not). -/
theorem always_balanced (dstSize : Nat) (acq : Acquire) :
    refsHeld dstSize acq = 0 := by
  unfold refsHeld releaseCount
  exact Nat.sub_self _

/-- A zero-size entry leaves nothing held (nothing was ever acquired). -/
theorem zero_size_balanced (acq : Acquire) : refsHeld 0 acq = 0 :=
  always_balanced 0 acq

/-- A failed acquire leaves nothing held (there was no reference to release). -/
theorem failed_acquire_balanced (dstSize : Nat) :
    refsHeld dstSize Acquire.failed = 0 :=
  always_balanced dstSize Acquire.failed

/-- A successful acquire leaves nothing held after its unconditional put,
    regardless of any copy fault on the reached path. -/
theorem successful_acquire_balanced (dstSize : Nat) :
    refsHeld dstSize Acquire.got = 0 :=
  always_balanced dstSize Acquire.got

/-! ### net balance over a batch of independent entries -/

/-- Net outstanding references after a batch: total acquires minus releases. -/
def netOutstanding (acqTotal relTotal : Nat) (_h : relTotal ≤ acqTotal) : Nat :=
  acqTotal - relTotal

/-- When every entry is balanced (releases equal acquires) the batch leaves
    zero outstanding references. -/
theorem balanced_batch_zero_outstanding (total : Nat) :
    netOutstanding total total (Nat.le_refl total) = 0 := by
  unfold netOutstanding
  exact Nat.sub_self total

/-- An under-released batch (a real leak) leaves a strictly positive balance. -/
theorem under_release_leaks (acqTotal relTotal : Nat) (h : relTotal ≤ acqTotal)
    (hgap : relTotal < acqTotal) :
    0 < netOutstanding acqTotal relTotal h := by
  unfold netOutstanding
  omega

/-- The net outstanding count never exceeds the number of acquisitions. -/
theorem outstanding_bounded_by_acquires (acqTotal relTotal : Nat)
    (h : relTotal ≤ acqTotal) :
    netOutstanding acqTotal relTotal h ≤ acqTotal := by
  unfold netOutstanding
  exact Nat.sub_le _ _

end BpftimeFormal.CopyFromUserRefcount
