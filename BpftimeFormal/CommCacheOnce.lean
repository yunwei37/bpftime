/-
  BpftimeFormal.CommCacheOnce - the one-time initialization and fixed
  thread-group slot rotation used by the hardened current_comm / hash lookup
  scratch caches (PR #1044 design, summarized in
  results/pr1044-owner-comms-memo-20261129.md).

  Two pure, testable mechanisms are separated from the actual .bss pool and
  glibc pthread_once:
    * one-time init: a cache starts uninitialized and the first call performs
      exactly one initialization; every later call observes the initialized
      state without re-initializing (the pthread_once / BSS-lazy guarantee);
    * group rotation: a thread maps to a fixed-size group table by
      threadId % groupCount and owns a one-byte rotation cursor that cycles
      0..slotsPerGroup-1, so acquire is allocation-free and bounded. The memo
      documents that beyond groupCount threads, distinct threads can alias the
      same group (an overflow-aliasing contract, not a deterministic race); we
      make that aliasing condition explicit.

  We model the init flag and the cursor with Nat pattern matching, prove the
  single initialization, the bounded cursor wrap, and the exact aliasing
  condition of the group mapping. The .bss memory layout, static TLS sizing and
  the dlopen allocation behavior stay in the source audit and real tests.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CommCacheOnce

/-! ### one-time initialization -/

/-- The cache init state: not yet initialized, or initialized exactly once. -/
inductive InitFlag where
  | uninitialized : InitFlag
  | initialized : InitFlag

/-- The first call initializes; any call on an already-initialized cache is a
    no-op, so initialization happens at most once regardless of call count. -/
def runInit : InitFlag → InitFlag
  | InitFlag.uninitialized => InitFlag.initialized
  | InitFlag.initialized => InitFlag.initialized

/-- One initialize call moves the cache from uninitialized to initialized. -/
theorem first_call_initializes :
    runInit InitFlag.uninitialized = InitFlag.initialized := by rfl

/-- Re-initializing an initialized cache leaves it initialized (no second init). -/
theorem repeat_call_is_noop :
    runInit InitFlag.initialized = InitFlag.initialized := by rfl

/-- After any positive number of initialize calls the cache is initialized;
    induction over the call count captures the pthread_once guarantee. -/
def initCalls : Nat → InitFlag
  | 0 => InitFlag.uninitialized
  | n + 1 => runInit (initCalls n)

theorem after_first_call_always_initialized (n : Nat) (h : 0 < n) :
    initCalls n = InitFlag.initialized := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      have hm : initCalls (m + 1) = InitFlag.initialized := ih (by omega)
      unfold initCalls
      rw [hm]
      rfl

/-! ### bounded rotation cursor -/

/-- The per-thread rotation cursor cycles within a fixed slot count. -/
def advanceCursor (slotsPerGroup cursor : Nat) (_h : 0 < slotsPerGroup) : Nat :=
  (cursor + 1) % slotsPerGroup

/-- The advanced cursor always stays inside [0, slotsPerGroup). -/
theorem cursor_stays_bounded (slotsPerGroup cursor : Nat) (h : 0 < slotsPerGroup) :
    advanceCursor slotsPerGroup cursor h < slotsPerGroup := by
  unfold advanceCursor
  exact Nat.mod_lt (cursor + 1) h

/-- Advancing the last slot (slotsPerGroup - 1) wraps back to zero. -/
theorem cursor_wraps_at_end (slotsPerGroup : Nat) (h : 0 < slotsPerGroup) :
    advanceCursor slotsPerGroup (slotsPerGroup - 1) h = 0 := by
  unfold advanceCursor
  have hsum : (slotsPerGroup - 1) + 1 = slotsPerGroup := by omega
  rw [hsum, Nat.mod_self]

/-- Advancing any non-last cursor simply increments it. -/
theorem cursor_increments_in_range (slotsPerGroup cursor : Nat)
    (h : 0 < slotsPerGroup) (hc : cursor < slotsPerGroup - 1) :
    advanceCursor slotsPerGroup cursor h = cursor + 1 := by
  unfold advanceCursor
  have hlt : cursor + 1 < slotsPerGroup := by omega
  rw [Nat.mod_eq_of_lt hlt]

/-! ### fixed thread-group mapping and its documented aliasing -/

/-- A thread maps to a group by threadId modulo the group count. -/
def threadGroup (groupCount threadId : Nat) (_h : 0 < groupCount) : Nat :=
  threadId % groupCount

/-- The group index is always in bounds of the fixed group table. -/
theorem group_in_bounds (groupCount threadId : Nat) (h : 0 < groupCount) :
    threadGroup groupCount threadId h < groupCount :=
  Nat.mod_lt threadId h

/-- Distinct threads alias to the same group exactly when their ids are
    congruent modulo groupCount: the documented overflow-aliasing contract that
    applies once more than groupCount threads exist. -/
theorem group_alias_condition (groupCount t1 t2 : Nat) (h : 0 < groupCount) :
    threadGroup groupCount t1 h = threadGroup groupCount t2 h ↔
      t1 % groupCount = t2 % groupCount := by
  unfold threadGroup
  rfl

/-- Threads whose ids differ by exactly the group count land in the same group,
    so a table of groupCount groups cannot separate them (the alias witness). -/
theorem threads_one_table_apart_share_group (groupCount t : Nat)
    (h : 0 < groupCount) :
    threadGroup groupCount t h =
      threadGroup groupCount (t + groupCount) h := by
  unfold threadGroup
  rw [Nat.add_mod_right]

/-- Within the first groupCount thread ids every thread gets a distinct group,
    so no aliasing occurs below the table capacity. -/
theorem distinct_below_capacity (groupCount t1 t2 : Nat)
    (h : 0 < groupCount) (h1 : t1 < groupCount) (h2 : t2 < groupCount)
    (hne : t1 ≠ t2) :
    threadGroup groupCount t1 h ≠ threadGroup groupCount t2 h := by
  unfold threadGroup
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  exact hne

/-! ### concrete decide locks -/

/-- A 4-slot cursor advances 2->3 then wraps 3->0. -/
theorem concrete_cursor_wrap :
    advanceCursor 4 2 (by decide) = 3 ∧
    advanceCursor 4 3 (by decide) = 0 := by decide

/-- With 32 groups, thread 0 and thread 32 share group 0; thread 5 keeps group 5. -/
theorem concrete_group_alias :
    threadGroup 32 0 (by decide) = 0 ∧
    threadGroup 32 32 (by decide) = 0 ∧
    threadGroup 32 5 (by decide) = 5 := by decide

end BpftimeFormal.CommCacheOnce
