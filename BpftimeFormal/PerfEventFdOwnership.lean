/-
  BpftimeFormal.PerfEventFdOwnership - caller-owned fd ownership and error-path
  cleanup discipline for the perf_event_array kernel-user map.

  Source audit: results/perf-event-fd-leak-remediation-spec.md. Every fd from
  bpf_btf_load / bpf_map_get_fd_by_id / bpf_map_create is caller-owned: after a
  successful bpf_prog_load the kernel program holds its own references to the
  maps and the BTF object, so the userspace duplicate fds are redundant and
  must be closed. On a failing early-return the same fd still has to be closed,
  otherwise it leaks immediately (the documented leak #E on the
  bpf_obj_get_info_by_fd failure branch). We model an fd table with its open
  count, prove that closing a userspace duplicate never drops the kernel
  reference taken on a successful load, that acquire/close is balanced, that an
  error path with cleanup returns to zero open fds while a bare return leaks,
  and that for N acquired fds closing all N is balanced whereas closing only
  N-1 leaves exactly one fd open, with concrete locks. This is distinct from
  ProgArrayFd (the tail_call single-fd event stream) and PerfRbOwnership (the
  ringbuf slot id / lazy double-init race). No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PerfEventFdOwnership

/-! ### an fd table tracking open userspace fds and the kernel reference -/

structure FdTable where
  openCount : Nat
  kernelHeld : Bool
deriving DecidableEq

/-- Acquiring a caller-owned fd adds one open descriptor. -/
def acquire (t : FdTable) : FdTable :=
  { t with openCount := t.openCount + 1 }

/-- Closing an fd removes one descriptor while it is open. -/
def closeFd (t : FdTable) : FdTable :=
  if t.openCount > 0 then { t with openCount := t.openCount - 1 } else t

/-- A table leaks exactly when a descriptor is still open on return. -/
def leaks (t : FdTable) : Bool :=
  t.openCount > 0

/-- A successful program load makes the kernel take its own reference. -/
def kernelTakesReference (t : FdTable) : FdTable :=
  { t with kernelHeld := true }

/-! ### closing a userspace duplicate keeps the kernel object alive -/

theorem close_preserves_kernel_reference (t : FdTable) :
    (closeFd t).kernelHeld = t.kernelHeld := by
  unfold closeFd <;> split <;> rfl

theorem closing_dup_after_load_is_safe (t : FdTable) :
    (closeFd (kernelTakesReference t)).kernelHeld = true := by
  rw [close_preserves_kernel_reference] <;> simp [kernelTakesReference]

theorem acquire_then_close_is_balanced (t : FdTable) :
    closeFd (acquire t) = t := by
  simp [acquire, closeFd] <;> omega

/-! ### error-path cleanup: a bare return leaks, a cleanup does not -/

/-- The failing branch closes the just-acquired fd before returning. -/
def errorWithCleanup (t : FdTable) : FdTable :=
  closeFd (acquire t)

/-- The failing branch returns directly, abandoning the open fd (leak #E). -/
def errorWithoutCleanup (t : FdTable) : FdTable :=
  acquire t

theorem cleanup_path_has_no_leak (t : FdTable)
    (h : t.openCount = 0) :
    leaks (errorWithCleanup t) = false := by
  have hb : errorWithCleanup t = t := acquire_then_close_is_balanced t
  rw [hb] <;> simp [leaks, h]

theorem bare_return_leaks_the_fd (t : FdTable) :
    leaks (errorWithoutCleanup t) = true := by
  simp [leaks, errorWithoutCleanup, acquire] <;> omega

/-! ### N acquired fds: all must be closed -/

def acquireN (t : FdTable) : Nat → FdTable
  | 0 => t
  | n + 1 => acquire (acquireN t n)

def closeN : FdTable → Nat → FdTable
  | t, 0 => t
  | t, n + 1 => closeN (closeFd t) n

theorem closeFd_reduces_open_count (t : FdTable) (h : 0 < t.openCount) :
    (closeFd t).openCount = t.openCount - 1 := by
  simp [closeFd, h]

theorem acquireN_open_count (t : FdTable) (n : Nat) :
    (acquireN t n).openCount = t.openCount + n := by
  induction n with
  | zero => simp [acquireN]
  | succ k ih => simp [acquireN, acquire, ih] <;> omega

theorem closeN_open_count :
    ∀ (t : FdTable) (n : Nat), n ≤ t.openCount →
      (closeN t n).openCount = t.openCount - n := by
  intro t n
  induction n generalizing t with
  | zero => intro h; simp [closeN] <;> omega
  | succ k ih =>
      intro h
      have hpos : 0 < t.openCount := by omega
      have hk : k ≤ (closeFd t).openCount := by
        rw [closeFd_reduces_open_count t hpos] <;> omega
      simp only [closeN]
      rw [ih (closeFd t) hk, closeFd_reduces_open_count t hpos] <;> omega

theorem closing_all_n_fds_is_balanced (t : FdTable) (n : Nat) :
    closeN (acquireN t n) n = t := by
  induction n with
  | zero => simp [acquireN, closeN]
  | succ k ih => simp only [acquireN, closeN, acquire_then_close_is_balanced, ih]

/-- Closing only N-1 of N fds acquired from an empty table leaves exactly one
    descriptor open: the missing close is a leak. -/
theorem partial_cleanup_leaves_one_fd (t : FdTable)
    (h : t.openCount = 0) (n : Nat) (hn : 0 < n) :
    (closeN (acquireN t n) (n - 1)).openCount = 1 := by
  cases n with
  | zero => contradiction
  | succ k =>
      have hnk : (k + 1) - 1 = k := by omega
      have ha := acquireN_open_count t (k + 1)
      rw [hnk, closeN_open_count (acquireN t (k + 1)) k
          (by rw [ha] <;> omega), ha, h] <;> omega

/-! ### concrete locks -/

theorem concrete_balanced_and_leak_locks :
    closeFd (acquire ⟨0, false⟩) = ⟨0, false⟩ ∧
    leaks (errorWithoutCleanup ⟨0, true⟩) = true ∧
    leaks (errorWithCleanup ⟨0, true⟩) = false ∧
    (closeN (acquireN ⟨0, true⟩ 4) 4) = ⟨0, true⟩ ∧
    (closeN (acquireN ⟨0, true⟩ 4) 3).openCount = 1 := by
  decide

theorem concrete_kernel_ref_survives_close :
    (closeFd (kernelTakesReference ⟨2, false⟩)) = ⟨1, true⟩ := by
  decide

end BpftimeFormal.PerfEventFdOwnership
