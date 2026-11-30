/-
  BpftimeFormal.ProgArrayIndexSnapshot - fixed-length index bounds and
  per-thread lookup snapshot isolation for the prog_array map.

  Source audit: results/prog-array-lifecycle-audit.md (negative; section 1).
  prog_array keeps a fixed-length i32 vector that never reallocates, so every
  lookup/update/delete first rejects a key that is negative or at/above the
  size (EINVAL) before any subscript is evaluated: no out-of-range index, and
  because each slot is an aligned int32 scalar the lockless replacement cannot
  tear. A lookup copies the slot into a thread_local snapshot and returns that
  per-thread address, so one thread's result cannot be overwritten by a
  concurrent replacement in another thread. This is distinct from ProgArrayFd,
  which covers the fd encoding/open-close lifetime (including the documented
  generic-lookup leak), and from ArrayScratchAlias, the array-map fallback
  shared-scratch defect; here the new content is the signed-key bounds gate and
  the per-thread snapshot on a fixed vector. No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ProgArrayIndexSnapshot

/-! ### the fixed-length signed-key bounds gate -/

/-- An i32 key is usable only inside [0, size). -/
def inBounds (key : Int) (size : Nat) : Bool :=
  0 ≤ key && key < size

theorem negative_key_rejected (key : Int) (size : Nat)
    (h : key < 0) :
    inBounds key size = false := by
  simp [inBounds] <;> omega

theorem key_at_or_above_size_rejected (key : Int) (size : Nat)
    (h : (size : Int) ≤ key) :
    inBounds key size = false := by
  simp [inBounds] <;> omega

theorem valid_key_accepted (key : Int) (size : Nat)
    (h0 : 0 ≤ key) (h1 : key < size) :
    inBounds key size = true := by
  simp [inBounds] <;> omega

theorem last_index_is_in_bounds (size : Nat) (hs : 0 < size) :
    inBounds ((size : Int) - 1) size = true := by
  simp [inBounds] <;> omega

/-- An empty map rejects every key. -/
theorem empty_map_rejects_all (key : Int) :
    inBounds key 0 = false := by
  simp [inBounds] <;> omega

/-! ### lookup, update and delete share the same gate -/

inductive AccessKind where
  | lookup : AccessKind
  | update : AccessKind
  | delete : AccessKind
deriving DecidableEq

/-- All three access kinds admit a key exactly when it is in bounds. -/
def accessAllowed (_kind : AccessKind) (key : Int) (size : Nat) : Bool :=
  inBounds key size

theorem out_of_bounds_rejected_by_all_kinds (kind : AccessKind)
    (key : Int) (size : Nat) (h : inBounds key size = false) :
    accessAllowed kind key size = false := by
  cases kind <;> simp [accessAllowed, h]

theorem in_bounds_admitted_by_all_kinds (kind : AccessKind)
    (key : Int) (size : Nat) (h : inBounds key size = true) :
    accessAllowed kind key size = true := by
  cases kind <;> simp [accessAllowed, h]

/-! ### per-thread lookup snapshot isolation -/

/-- Each thread owns a distinct thread_local snapshot slot. -/
def snapshotSlot (threadId : Nat) : Nat :=
  threadId

/-- Write one thread's snapshot without touching any other thread's slot. -/
def writeSnapshot (store : Nat → Nat) (threadId value : Nat) : Nat → Nat :=
  fun t => if t == threadId then value else store t

theorem snapshot_write_isolated (store : Nat → Nat)
    (t1 t2 value : Nat) (hne : t1 ≠ t2) :
    writeSnapshot store t1 value t2 = store t2 := by
  unfold writeSnapshot
  have hnp : ¬((t2 == t1) = true) :=
    fun hb => hne.symm (Nat.beq_eq.mp hb)
  rw [ite_eq_right hnp]

theorem snapshot_owner_reads_own_value (store : Nat → Nat)
    (thread value : Nat) :
    writeSnapshot store thread value thread = value := by
  simp [writeSnapshot]

/-- Two distinct threads have distinct snapshot slots, so their addresses can
    never alias. -/
theorem snapshot_slots_distinct (t1 t2 : Nat) (hne : t1 ≠ t2) :
    snapshotSlot t1 ≠ snapshotSlot t2 := by
  simpa [snapshotSlot] using hne

/-! ### concrete locks -/

theorem concrete_bounds_locks :
    inBounds (-1) 8 = false ∧
    inBounds 8 8 = false ∧
    inBounds 7 8 = true ∧
    inBounds 0 8 = true ∧
    inBounds 0 0 = false := by
  decide

theorem concrete_snapshot_locks (store : Nat → Nat) :
    writeSnapshot store 1 100 1 = 100 ∧
    writeSnapshot store 1 100 2 = store 2 ∧
    snapshotSlot 3 ≠ snapshotSlot 4 := by
  simp [writeSnapshot, snapshotSlot] <;> decide

end BpftimeFormal.ProgArrayIndexSnapshot
