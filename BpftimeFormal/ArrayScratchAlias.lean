/-
  BpftimeFormal.ArrayScratchAlias - the array_map_kernel_user mmap-fallback
  shared-scratch aliasing defect and the thread_local isolation fix.

  Source audit: results/array-map-fallback-scratch-race.md (latent defect on the
  active fallback path, candidate Ready PR blocked on credentials; same root
  cause class as the hash #1044 fix but a different file/mechanism). When the
  kernel array map cannot be mmaped, elem_lookup falls back to copying the
  looked-up value into a single shared SHM-allocated value_data buffer and
  returns its pointer. should_lock is false, so concurrent lookups from multiple
  threads all return the SAME pointer: a later lookup overwrites the buffer
  while an earlier caller still holds it, so the earlier caller reads another
  key's value (data race / cross-thread alias).

  The fix is a thread_local scratch: each thread gets its own buffer, so
  different threads never alias. We model the slot returned by a lookup under
  two allocation schemes and prove the shared scheme aliases every thread onto
  one slot (last-writer-wins defect witness) while the thread_local scheme
  returns distinct slots for distinct threads (isolation). Within one thread
  the tls buffer is a single slot, sound because one thread issues lookups
  serially. The mmap-failure trigger and TSAN race stay in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArrayScratchAlias

/-! ### two scratch allocation schemes -/

/-- The buggy shared scheme: every lookup returns the one global slot id 0. -/
def sharedScratchSlot (_threadId _key : Nat) : Nat := 0

/-- The fixed thread_local scheme: each thread owns one slot named by its
    thread id; the key does not change the slot (single buffer per thread). -/
def tlsScratchSlot (threadId _key : Nat) : Nat := threadId

/-- Apply a lookup write to a slot-valued store (slot id -> value tag); only the
    named slot changes. -/
def writeSlot (store : Nat → Nat) (slot value : Nat) : Nat → Nat :=
  fun s => if s = slot then value else store s

/-! ### the shared scheme aliases all threads onto one slot -/

/-- Any two threads, on any keys, receive the identical shared slot. -/
theorem shared_scheme_aliases_threads (t1 t2 k1 k2 : Nat) :
    sharedScratchSlot t1 k1 = sharedScratchSlot t2 k2 := by
  unfold sharedScratchSlot
  rfl

/-- After two threads write through their shared (identical) slot, the second
    value is what the first thread's slot now holds: last-writer-wins aliasing. -/
theorem shared_last_writer_wins (store : Nat → Nat) (v1 v2 : Nat)
    (_hne : v1 ≠ v2) :
    writeSlot (writeSlot store 0 v1) 0 v2 0 = v2 := by
  unfold writeSlot
  split <;> omega

/-- The first thread's own value is no longer readable after the overwrite. -/
theorem shared_held_value_lost (store : Nat → Nat) (v1 v2 : Nat)
    (hne : v1 ≠ v2) :
    writeSlot (writeSlot store 0 v1) 0 v2 0 ≠ v1 := by
  unfold writeSlot
  split
  · intro heq
    exact hne heq.symm
  · omega

/-! ### the thread_local scheme isolates distinct threads -/

/-- Distinct threads receive distinct scratch slots. -/
theorem tls_scheme_isolates_threads (t1 t2 k1 k2 : Nat)
    (hne : t1 ≠ t2) :
    tlsScratchSlot t1 k1 ≠ tlsScratchSlot t2 k2 := by
  unfold tlsScratchSlot
  exact hne

/-- A write into one thread's tls slot leaves another thread's slot untouched. -/
theorem tls_write_confined (store : Nat → Nat) (owner value other : Nat)
    (hne : owner ≠ other) :
    writeSlot store owner value other = store other := by
  unfold writeSlot
  split
  · omega
  · rfl

/-- The owning thread reads its own written value. -/
theorem tls_owner_reads_own_value (store : Nat → Nat) (owner value : Nat) :
    writeSlot store owner value owner = value := by
  unfold writeSlot
  split <;> omega

/-- Isolation witness: thread B writing its tls slot cannot change what thread A
    reads from its distinct tls slot. -/
theorem tls_no_cross_thread_overwrite (store : Nat → Nat)
    (ta tb vb : Nat) (hne : ta ≠ tb) :
    writeSlot store tb vb ta = store ta :=
  tls_write_confined store tb vb ta hne.symm

/-! ### within one thread a single tls buffer is sound (serial lookups) -/

/-- Two lookups on the same thread resolve to the same slot regardless of key,
    which is safe because a single thread issues lookups serially. -/
theorem tls_same_thread_single_slot (t k1 k2 : Nat) :
    tlsScratchSlot t k1 = tlsScratchSlot t k2 := by
  unfold tlsScratchSlot
  rfl

/-! ### concrete decide locks -/

/-- The shared scheme hands both threads slot 0. -/
theorem concrete_shared_alias :
    sharedScratchSlot 0 5 = 0 ∧ sharedScratchSlot 1 9 = 0 := by
  unfold sharedScratchSlot
  decide

/-- The tls scheme hands thread 0 slot 0 and thread 1 slot 1. -/
theorem concrete_tls_distinct :
    tlsScratchSlot 0 5 = 0 ∧ tlsScratchSlot 1 9 = 1 := by
  unfold tlsScratchSlot
  decide

/-- A tls write to slot 1 does not touch slot 0. -/
theorem concrete_tls_confined :
    writeSlot (fun _ => 7) 1 42 0 = 7 := by
  unfold writeSlot
  split
  · omega
  · rfl

end BpftimeFormal.ArrayScratchAlias
