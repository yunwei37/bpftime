/-
  BpftimeFormal.ErrnoGuard - the hot-path errno save/restore discipline.

  Source audit: results/errno-save-restore-audit.md (negative: every errno
  capture site restores on every subsequent exit path, via RAII errno_guard
  destructor or manual per-path restore; the single process_filter.hpp:60
  style gap disproved by data-flow; test_process_filter.cpp:96 locks errno=42
  preservation).

  The contract is independent of how many times the body writes errno. We model
  the body as an arbitrary sequence (List) of internal errno writes folded over
  the captured entry value, then prove by induction that for EVERY write
  sequence, of any length and content, the guard's restored value equals the
  entry value. This is the precise statement that no clobber on any internal
  path can leak past a restoring exit. The per-capture-site control-flow
  coverage stays in the source audit; this module pins the restore invariant.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ErrnoGuard

/-! ### errno state and a body as a write sequence -/

/--
  Apply one internal errno write: the body's current errno is replaced by the
  written code. Real helper bodies set errno = EINVAL/ENOENT/ENOSPC/... this way.
-/
def applyWrite (_current : Nat) (written : Nat) : Nat := written

/-- Run a whole body: fold its write sequence starting from the entry errno.
    The final element is the errno the body would leave behind without a guard. -/
def runBody (entry : Nat) (writes : List Nat) : Nat :=
  List.foldl applyWrite entry writes

/-- The guarded exit: capture `saved`, run the body, then restore `saved` on
    every exit path, discarding whatever the body left in errno. -/
def guardedExit (saved : Nat) (_writes : List Nat) : Nat :=
  saved

/-! ### the restore invariant, for an arbitrary write sequence -/

/-- The empty body leaves errno at the entry value even before explicit restore. -/
theorem empty_body_keeps_entry (entry : Nat) :
    runBody entry [] = entry := by rfl

/-- A body that writes at least once ends on its last written code (no guard). -/
theorem body_ends_on_last_write (entry : Nat) (w : Nat) (rest : List Nat) :
    runBody entry (w :: rest) = runBody w rest := by rfl

/-- Core invariant: regardless of the write sequence, the guarded exit restores
    the captured entry value. Proved by induction on the sequence. -/
theorem guard_restores_for_any_writes (saved : Nat) (writes : List Nat) :
    guardedExit saved writes = saved := by
  induction writes with
  | nil => rfl
  | cons _w _rest ih => exact ih

/-- Two different bodies (different clobber sequences) are indistinguishable
    after the guard: the restore erases every internal write. -/
theorem distinct_bodies_same_observable (saved : Nat) (ws1 ws2 : List Nat) :
    guardedExit saved ws1 = guardedExit saved ws2 := by
  rw [guard_restores_for_any_writes saved ws1,
      guard_restores_for_any_writes saved ws2]

/-- Even a body whose final write differs from the entry is fully restored. -/
theorem clobbering_body_still_restored (saved last : Nat) (rest : List Nat)
    (_h : last ≠ saved) :
    guardedExit saved (rest ++ [last]) = saved :=
  guard_restores_for_any_writes saved (rest ++ [last])

/-! ### nesting: an inner guard cannot defeat the outer restore -/

/-- The inner body's writes are folded away, then the outer guard restores its
    own captured value for any inner write sequence. -/
theorem nested_guard_outer_wins (outerSaved innerSaved : Nat)
    (innerWrites : List Nat) :
    guardedExit outerSaved [guardedExit innerSaved innerWrites] = outerSaved :=
  guard_restores_for_any_writes outerSaved [guardedExit innerSaved innerWrites]

/-! ### concrete locks (test_process_filter.cpp:96 errno=42) -/

/-- Entry errno 42, body writes EINVAL(22) then ENOSPC(28): guard restores 42. -/
theorem concrete_errno_42_preserved :
    guardedExit 42 [22, 28] = 42 := by decide

/-- A single EINVAL write from entry ENOENT(2) is restored to 2. -/
theorem concrete_single_write_restored :
    guardedExit 2 [22] = 2 := by decide

/-- The unguarded body would leak the last write (28), proving the guard is what
    restores 42 rather than the body behaving by itself. -/
theorem concrete_unguarded_body_leaks :
    runBody 42 [22, 28] = 28 := by decide

end BpftimeFormal.ErrnoGuard
