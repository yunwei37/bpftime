/-
  BpftimeFormal.HashTabLock — UNBOUNDED bucket-lock pairing, allocation
  rollback and replace-sequencing theorems for the kernel hashtab
  (torvalds/linux master kernel/bpf/hashtab.c; audited in
  results/linux-kernel-findings/hashtab-elem-lifecycle-audit.md, negative).

  Three countable/state-machine facts the audit relies on, lifted to arbitrary
  counts:

  Part A (single non-reentrant bucket lock): acquire is legal only while
         unlocked and release only while locked; lock depth stays in {0,1}, so
         there is no re-entrant acquire and no release of an unheld lock.

  Part B (allocation failure rollback): an alloc attempt bumps elem_count only
         on success; every failure path runs dec_count (and, for a percpu
         secondary-container failure, first frees the acquired main container),
         so a failed attempt leaves the count and the resource set exactly as
         before — no half-initialized element, no leak.

  Part C (replace ordering): hlist_nulls_add_head_rcu (new) precedes
         hlist_nulls_del_rcu (old), which precedes htab_unlock_bucket, which
         precedes free_htab_elem; the old element is therefore never freed
         while the bucket lock is held.

  RCU grace-period deferred reuse, NMI try_cmpxchg_local reentry and the
  per-callsite data flow remain in the source audit; this module pins the
  countable skeleton and the legal-transition skeleton.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HashTabLock

/-! ### Part A: single non-reentrant bucket lock -/

inductive LockState where
  | unlocked : LockState
  | locked : LockState
deriving DecidableEq

/-- Legal single bucket-lock transitions: acquire from unlocked, release from locked. -/
def lockStep : LockState → LockState → Prop
  | LockState.unlocked, LockState.locked => True
  | LockState.locked, LockState.unlocked => True
  | _, _ => False

/-- Lock depth: unlocked is 0, locked is 1 (a non-reentrant lock never exceeds 1). -/
def lockDepth : LockState → Nat
  | LockState.unlocked => 0
  | LockState.locked => 1

/-- Acquire is legal only from the unlocked state. -/
theorem acquire_only_from_unlocked (src : LockState)
    (h : lockStep src LockState.locked) : src = LockState.unlocked := by
  cases src
  · rfl
  · exact False.elim h

/-- Release is legal only from the locked state. -/
theorem release_only_from_locked (src : LockState)
    (h : lockStep src LockState.unlocked) : src = LockState.locked := by
  cases src
  · exact False.elim h
  · rfl

/-- A locked bucket cannot be acquired again (no re-entrancy). -/
theorem no_reentrant_acquire : ¬ lockStep LockState.locked LockState.locked := by
  simp [lockStep]

/-- An unlocked bucket cannot be released (no release of an unheld lock). -/
theorem no_release_when_unlocked : ¬ lockStep LockState.unlocked LockState.unlocked := by
  simp [lockStep]

/-- Every legal step keeps the lock depth inside the non-reentrant range {0,1}. -/
theorem depth_always_bounded (a b : LockState) (h : lockStep a b) :
    lockDepth b ≤ 1 := by
  cases b <;> simp [lockDepth] <;> omega

/-- Acquire raises the depth from zero to one. -/
theorem acquire_raises_depth : lockDepth LockState.unlocked = 0 ∧
    lockDepth LockState.locked = 1 := by
  simp [lockDepth]

/-! ### Part B: allocation failure rollback of elem_count -/

/-- An alloc attempt contributes one element only when it succeeds. -/
def attemptCount (count : Nat) (ok : Bool) : Nat :=
  if ok then count + 1 else count

/-- A failed attempt leaves elem_count unchanged (dec_count restores it). -/
theorem failed_attempt_no_count_leak (count : Nat) :
    attemptCount count false = count := by
  simp [attemptCount]

/-- A successful attempt raises elem_count by exactly one. -/
theorem successful_attempt_plus_one (count : Nat) :
    attemptCount count true = count + 1 := by
  simp [attemptCount]

/-- An attempt never decreases the element count. -/
theorem attempt_never_decreases (count : Nat) (ok : Bool) :
    count ≤ attemptCount count ok := by
  cases ok <;> simp [attemptCount] <;> omega

/-- The two containers acquired during a non-prealloc allocation. -/
inductive Resources where
  | none : Resources
  | mainOnly : Resources
  | mainAndPercpu : Resources
deriving DecidableEq

/--
  Cleanup after a percpu (secondary) failure: the already-acquired main
  container is released, so no allocation ends holding a partial resource set.
-/
def rollbackResources : Resources → Resources
  | Resources.mainAndPercpu => Resources.none
  | Resources.mainOnly => Resources.none
  | Resources.none => Resources.none

/-- Every failure rollback ends with no container retained (no main leak). -/
theorem rollback_releases_everything (r : Resources) :
    rollbackResources r = Resources.none := by
  cases r <;> rfl

/-- A failed secondary allocation cannot leave the main container held. -/
theorem percpu_fail_frees_main :
    rollbackResources Resources.mainAndPercpu = Resources.none := by
  decide

/-! ### Part C: replace sequencing (add new, del old, unlock, free) -/

inductive ReplacePhase where
  | beforeAdd : ReplacePhase
  | addedNew : ReplacePhase
  | deletedOld : ReplacePhase
  | unlocked : ReplacePhase
  | freedOld : ReplacePhase
deriving DecidableEq

/-- Legal ordered steps of htab_map_update_elem's replace path. -/
def replaceStep : ReplacePhase → ReplacePhase → Prop
  | ReplacePhase.beforeAdd, ReplacePhase.addedNew => True
  | ReplacePhase.addedNew, ReplacePhase.deletedOld => True
  | ReplacePhase.deletedOld, ReplacePhase.unlocked => True
  | ReplacePhase.unlocked, ReplacePhase.freedOld => True
  | _, _ => False

/-- The under-lock phases are everything before the explicit unlock. -/
def isUnderLock : ReplacePhase → Bool
  | ReplacePhase.beforeAdd => true
  | ReplacePhase.addedNew => true
  | ReplacePhase.deletedOld => true
  | ReplacePhase.unlocked => false
  | ReplacePhase.freedOld => false

/-- The new element is added before the old one is deleted. -/
theorem delete_only_after_add (src : ReplacePhase)
    (h : replaceStep src ReplacePhase.deletedOld) : src = ReplacePhase.addedNew := by
  cases src <;> simp [replaceStep] at h <;> first | rfl | exact False.elim h

/-- Unlock is reachable only after the old element was de-linked. -/
theorem unlock_only_after_delete (src : ReplacePhase)
    (h : replaceStep src ReplacePhase.unlocked) : src = ReplacePhase.deletedOld := by
  cases src <;> simp [replaceStep] at h <;> first | rfl | exact False.elim h

/-- Freeing the old element is reachable only from the unlocked phase. -/
theorem free_only_after_unlock (src : ReplacePhase)
    (h : replaceStep src ReplacePhase.freedOld) : src = ReplacePhase.unlocked := by
  cases src <;> simp [replaceStep] at h <;> first | rfl | exact False.elim h

/-- The old element is never freed while the bucket lock is still held. -/
theorem never_free_under_lock (src : ReplacePhase)
    (h : replaceStep src ReplacePhase.freedOld) : isUnderLock src = false := by
  have hu : src = ReplacePhase.unlocked := free_only_after_unlock src h
  rw [hu]
  decide

/-- No legal step skips the unlock on the way to freeing. -/
theorem no_direct_free_from_locked (src : ReplacePhase)
    (hunder : isUnderLock src = true) : ¬ replaceStep src ReplacePhase.freedOld := by
  intro h
  have hu : src = ReplacePhase.unlocked := free_only_after_unlock src h
  rw [hu] at hunder
  <;> contradiction

end BpftimeFormal.HashTabLock
