/-
  BpftimeFormal.HashTabNmiReentry - the hashtab NMI/kprobe same-CPU reentry
  guard: the per-cpu extra_elems slot and try_cmpxchg_local that prevent a
  freelist pop/push re-entrancy hazard.

  Source audit: results/linux-kernel-findings/hashtab-elem-lifecycle-audit.md
  (negative, section 3). A prealloc hashtab update normally pops a free element
  from the per-cpu freelist, but an NMI or kprobe can interrupt a BPF program
  on the same CPU while it is updating the same map. Re-entering the freelist
  would corrupt its lock-free list, so the replacement path instead draws from
  a fixed per-cpu extra_elems slot using try_cmpxchg_local: if the slot is
  empty it returns -EBUSY rather than touching the freelist. This module is
  distinct from HashTabLock (bucket-lock pairing/rollback/replace ordering) and
  HashSlot (the userspace per-thread lookup pool); here the axis is same-CPU
  re-entrancy on the producer side.

  We model the extra slot as an optional element with a compare-and-swap
  transition: an occupied slot yields its element and empties, an empty slot
  fails with busy and never falls through to the freelist, and a nested attempt
  while the slot is empty is rejected the same way. The actual cmpxchg
  instruction and freelist internals stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HashTabNmiReentry

/-! ### the per-cpu extra slot and the draw outcome -/

/-- The per-cpu extra_elems slot: empty, or holding one spare element id. -/
inductive ExtraSlot where
  | empty : ExtraSlot
  | held (elemId : Nat) : ExtraSlot

/-- The result of trying to draw an element for a same-CPU replacement. -/
inductive DrawOutcome where
  | busy : DrawOutcome
  | got (elemId : Nat) : DrawOutcome

/-- try_cmpxchg_local on the slot: an occupied slot is atomically consumed and
    returns its element; an empty slot fails busy and never reaches the
    freelist. -/
def drawFromSlot : ExtraSlot → DrawOutcome × ExtraSlot
  | ExtraSlot.empty => (DrawOutcome.busy, ExtraSlot.empty)
  | ExtraSlot.held e => (DrawOutcome.got e, ExtraSlot.empty)

/-- Refill the slot (done outside the NMI window); drawing an empty slot never
    refills it implicitly. -/
def refillSlot (elemId : Nat) : ExtraSlot := ExtraSlot.held elemId

/-! ### an empty slot fails busy and never touches the freelist -/

/-- Drawing from an empty slot returns busy and leaves the slot empty. -/
theorem empty_slot_draws_busy :
    drawFromSlot ExtraSlot.empty =
      (DrawOutcome.busy, ExtraSlot.empty) := by rfl

/-- A busy outcome is produced only by an empty slot, so the freelist is never
    entered on the re-entry path when no spare is available. -/
theorem busy_means_no_freelist_access (s : ExtraSlot)
    (h : (drawFromSlot s).fst = DrawOutcome.busy) :
    s = ExtraSlot.empty := by
  cases s with
  | empty => rfl
  | held e =>
    simp [drawFromSlot] at h

/-! ### an occupied slot is consumed exactly once -/

/-- Drawing a held slot returns its element and empties the slot. -/
theorem held_slot_consumed (elemId : Nat) :
    drawFromSlot (ExtraSlot.held elemId) =
      (DrawOutcome.got elemId, ExtraSlot.empty) := by rfl

/-- After a successful draw the slot is empty, so an immediate nested draw
    fails busy rather than handing out a second element (no double draw). -/
theorem nested_draw_after_consume_is_busy (elemId : Nat) :
    (drawFromSlot (drawFromSlot (ExtraSlot.held elemId)).snd).fst =
      DrawOutcome.busy := by
  rw [held_slot_consumed elemId]
  exact congrArg Prod.fst (empty_slot_draws_busy)

/-- A successful draw always returns the exact element that was held. -/
theorem draw_returns_held_element (elemId : Nat) :
    (drawFromSlot (ExtraSlot.held elemId)).fst = DrawOutcome.got elemId := by
  rfl

/-! ### refill then draw round-trips -/

/-- A refilled slot can be drawn once, yielding the refilled element and
    emptying again: the slot is a single-element buffer, not a stack. -/
theorem refill_draw_roundtrip (elemId : Nat) :
    drawFromSlot (refillSlot elemId) =
      (DrawOutcome.got elemId, ExtraSlot.empty) := by
  unfold refillSlot
  exact held_slot_consumed elemId

/-- Refilling an already-held slot replaces the spare (modeled as a plain
    assignment; the production refill is serialized outside NMI). -/
theorem refill_overwrites (_old new : Nat) :
    refillSlot new = ExtraSlot.held new := by rfl

/-! ### the two outcomes are mutually exclusive -/

/-- A single draw cannot be both busy and successful. -/
theorem outcomes_disjoint (elemId : Nat) :
    DrawOutcome.busy ≠ DrawOutcome.got elemId := by
  intro h
  contradiction

/-- Concrete lock: empty -> (busy, empty); held 7 -> (got 7, empty); a second
    draw on the emptied slot -> busy. -/
theorem concrete_slot_transitions :
    drawFromSlot ExtraSlot.empty = (DrawOutcome.busy, ExtraSlot.empty) ∧
    drawFromSlot (ExtraSlot.held 7) =
      (DrawOutcome.got 7, ExtraSlot.empty) := by
  simp [drawFromSlot]

end BpftimeFormal.HashTabNmiReentry
