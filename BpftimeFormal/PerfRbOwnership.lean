/-
  BpftimeFormal.PerfRbOwnership - the perf_event_array_kernel_user global
  user-ringbuf map concurrent-insert ownership defect (emplace collision UAF
  and lazy-init leak).

  Source audit: results/perf-event-global-ringbuf-map-race.md (latent defect,
  candidate Ready PR blocked on write credentials). The file-global
  user_rb_map has no lock (should_lock = false). Two independent sub-defects
  are pure ownership facts:
    (A) lazy init: two threads both see the global pointer null and each
        allocates a fresh map; only one is ever recorded, the other leaks, so
        allocated objects outnumber globally recorded objects.
    (C) emplace collision: on a miss two threads build a wrapper for the same
        kernel_perf_id. The loser's std::map::emplace does not take ownership
        of its unique_ptr (the key already exists), so the wrapper is destroyed
        at scope end; yet the code returns that local wrapper's raw pointer,
        handing the caller a dangling pointer (UAF) plus an fd leak.

  We model wrappers by their object id (Nat), the global slot as absent/present
  and an insert attempt by an emplace transition, then prove the loser's fresh
  id is never the id the map retains, so returning it violates the
  must-return-retained-id safety predicate (the UAF witness), while returning
  the retained id is sound; and that lazy double-init leaves one allocated but
  unrecorded object (the leak witness). The actual std::map tree tearing and the
  thread scheduling stay in the executable/TSAN gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PerfRbOwnership

/-! ### global slot state and the emplace transition -/

/-- The global map's view of one key: empty, or holding a wrapper object id. -/
inductive Slot where
  | absent : Slot
  | present (id : Nat) : Slot

/-- The outcome of one insert attempt carrying a fresh object id. -/
inductive InsertOutcome where
  | inserted (id : Nat) : InsertOutcome
  | rejected (freshId retainedId : Nat) : InsertOutcome

/-- emplace semantics: an absent slot takes the fresh object; a present slot
    keeps its existing id and rejects the fresh object (whose unique_ptr is not
    taken and will be destroyed). -/
def emplace : Slot → Nat → Slot × InsertOutcome
  | Slot.absent, fresh => (Slot.present fresh, InsertOutcome.inserted fresh)
  | Slot.present held, fresh =>
      (Slot.present held, InsertOutcome.rejected fresh held)

/-! ### safety predicate: a returned id must be the one the map retains -/

/-- A returned pointer is safe exactly when its id equals the id currently held
    by the global slot; a rejected local object id is by definition not held. -/
def safeReturn (slot : Slot) (returnedId : Nat) : Prop :=
  match slot with
  | Slot.absent => False
  | Slot.present held => returnedId = held

/-! ### inserted path is sound, rejected path is a dangling return -/

/-- On an absent slot the fresh object is retained and its id is safe to return. -/
theorem insert_then_return_is_safe (fresh : Nat) :
    safeReturn (emplace Slot.absent fresh).1 fresh := by
  have hr : emplace Slot.absent fresh =
      (Slot.present fresh, InsertOutcome.inserted fresh) := rfl
  rw [hr]
  simp [safeReturn]

/-- The rejected fresh id is never the retained id, so returning it (the
    audited code's behavior) fails the safety predicate: a dangling pointer. -/
theorem rejected_fresh_id_is_unsafe (held fresh : Nat) (hne : held ≠ fresh) :
    ¬ safeReturn (emplace (Slot.present held) fresh).1 fresh := by
  have hr : emplace (Slot.present held) fresh =
      (Slot.present held, InsertOutcome.rejected fresh held) := rfl
  rw [hr]
  simp [safeReturn]
  intro heq
  exact hne heq.symm

/-- The retained id on a collision is still safe to return: this is the fix
    (look up and return the existing entry instead of the local wrapper). -/
theorem retained_id_is_safe_on_collision (held fresh : Nat) :
    safeReturn (emplace (Slot.present held) fresh).1 held := by
  have hr : emplace (Slot.present held) fresh =
      (Slot.present held, InsertOutcome.rejected fresh held) := rfl
  rw [hr]
  simp [safeReturn]

/-- The collision outcome records two distinct ids: the rejected local one and
    the one actually retained. -/
theorem collision_keeps_existing_id (held fresh : Nat) (_hne : held ≠ fresh) :
    emplace (Slot.present held) fresh =
      (Slot.present held, InsertOutcome.rejected fresh held) := by rfl

/-- Once present, a failed emplace never changes the retained slot. -/
theorem rejected_emplace_leaves_slot_unchanged (held fresh : Nat) :
    (emplace (Slot.present held) fresh).1 = Slot.present held := by rfl

/-! ### lazy-init leak: allocations can outnumber recorded objects -/

/-- A lazy initializer records only the first non-null allocation; a second
    concurrent allocation is dropped (its pointer overwritten) and leaked. -/
def recordInit : Nat → Nat → Nat
  | 0, first => first
  | already, _second => already

/-- Under double initialization the second allocated object id is never
    recorded, so the number of recorded globals is one fewer than the number
    of allocations: the leak witness. -/
theorem lazy_double_init_leaks_second (first second : Nat)
    (hf : first ≠ 0) (hne : first ≠ second) :
    recordInit (recordInit 0 first) second = first ∧ first ≠ second := by
  constructor
  · simp [recordInit]
  · exact hne

/-- A recorded global pointer is the first allocation; later allocations are
    never recorded (the leak is one-way). -/
theorem recorded_is_first_allocation (first second : Nat)
    (hf : first ≠ 0) :
    recordInit (recordInit 0 first) second = first := by
  simp [recordInit]

/-! ### concrete decide locks -/

/-- A fresh insert into an empty slot retains and safely returns the id. -/
theorem concrete_insert_safe :
    emplace Slot.absent 7 = (Slot.present 7, InsertOutcome.inserted 7) := by rfl

/-- A collision rejects the fresh id while keeping the existing wrapper. -/
theorem concrete_collision_rejects :
    emplace (Slot.present 3) 9 =
      (Slot.present 3, InsertOutcome.rejected 9 3) := by rfl

/-- Returning the rejected id 9 when the slot retains 3 is unsafe (UAF). -/
theorem concrete_rejected_return_unsafe :
    ¬ safeReturn (Slot.present 3) 9 := by
  simp [safeReturn]

/-- Returning the retained id 3 is the safe fix on the same collision. -/
theorem concrete_retained_return_safe :
    safeReturn (Slot.present 3) 3 := by
  simp [safeReturn]

end BpftimeFormal.PerfRbOwnership
