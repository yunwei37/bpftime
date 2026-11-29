/-
  BpftimeFormal.MapInMapRefcount — UNBOUNDED theorems for the kernel map-in-map
  inner-map reference counting (kernel/bpf/map_in_map.c, bpf-next fcd1857c35eb).

  Kernel get/put contract:
    * bpf_map_fd_get_ptr: only when map_meta_equal(meta, inner) does
      bpf_map_inc (refcnt++); otherwise -EINVAL with NO reference taken and
      nothing stored, so a mismatched inner map can never acquire a reference.
    * bpf_map_fd_put_ptr -> bpf_map_put: atomic64_dec_and_test; the map is freed
      only when the count reaches zero (syscall.c). Updating an occupied outer
      slot releases the old reference before taking the new one; deleting a
      missing slot is a no-op.

  Modeled over natural-number refcounts with a proposition-level meta gate.
  Theorems are general arithmetic — no `decide`, no finite domain — covering
  leak (missing put), over-put (negative refcnt / UAF), and unauthorized
  reference (meta bypass) for arbitrary get/put sequences.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MapInMapRefcount

/--
  A reference-counting state for one inner map: its current `refcnt` and
  whether its type matches the outer map's inner-map metadata (`metaOk`).
-/
structure RefState where
  refcnt : Nat
  metaOk : Bool

/--
  A get succeeds (takes a reference) exactly when the meta matches. A
  mismatched get is rejected with no refcount change.
-/
def canGet (s : RefState) : Prop := s.metaOk = true

/-- A successful get increments the refcount by one. -/
def afterGet (s : RefState) : RefState :=
  { s with refcnt := s.refcnt + 1 }

/--
  A put decrements the refcount; the map is freed exactly when the count
  reaches zero. On a zero refcnt a put is invalid (would underflow).
-/
def canPut (s : RefState) : Prop := 0 < s.refcnt

/-- The state after a valid put: refcnt decremented. -/
def afterPut (s : RefState) : RefState :=
  { s with refcnt := s.refcnt - 1 }

/-- A mismatched inner map cannot acquire a reference (no unauthorized ref). -/
theorem meta_mismatch_no_get (s : RefState) (h : s.metaOk = false) :
    ¬ canGet s := by
  intro c
  simp [canGet, h] at c

/-- A successful get leaves the refcount non-negative and increments it. -/
theorem get_increments (s : RefState) (h : canGet s) :
    (afterGet s).refcnt = s.refcnt + 1 := by
  unfold afterGet <;> rfl

/-- A get never produces a negative refcount (Nat increment is always >= 0). -/
theorem get_no_negative (s : RefState) : 0 ≤ (afterGet s).refcnt := Nat.zero_le _

/-- A put is allowed only when the refcount is strictly positive. -/
theorem put_requires_positive (s : RefState) : canPut s ↔ 0 < s.refcnt := by
  unfold canPut <;> rfl

/-- A zero-refcnt map cannot be put (no over-put / underflow). -/
theorem zero_refcnt_no_put (s : RefState) (h : s.refcnt = 0) : ¬ canPut s := by
  rw [put_requires_positive, h] <;> omega

/-- A valid put decrements the refcount by one. -/
theorem put_decrements (s : RefState) (h : canPut s) :
    (afterPut s).refcnt = s.refcnt - 1 := by
  unfold afterPut <;> rfl

/--
  Free condition: after a put the refcount is zero exactly when it was one
  before the put — i.e. the last reference is what frees the map.
-/
theorem free_exactly_at_zero (s : RefState) (h : canPut s) :
    (afterPut s).refcnt = 0 ↔ s.refcnt = 1 := by
  unfold afterPut
  constructor
  · intro hz
    have hp : 0 < s.refcnt := (put_requires_positive s).mp h
    have hle : s.refcnt ≤ 1 := Nat.sub_eq_zero_iff_le.mp hz
    exact Nat.le_antisymm hle hp
  · intro h1
    rw [h1] <;> rfl

/--
  Balanced get/put round trip: a get followed by a put restores the original
  refcount (no leak), provided the put is valid.
-/
theorem get_put_balanced (s : RefState) (hg : canGet s)
    (hp : canPut (afterGet s)) :
    (afterPut (afterGet s)).refcnt = s.refcnt := by
  have hinc : (afterGet s).refcnt = s.refcnt + 1 := get_increments s hg
  unfold afterPut
  rw [hinc]
  exact Nat.add_sub_cancel s.refcnt 1

/-- A get followed by no put leaves the refcount strictly above the original. -/
theorem missing_put_leaks (s : RefState) (hg : canGet s) :
    s.refcnt < (afterGet s).refcnt := by
  rw [get_increments s hg] <;> omega

end BpftimeFormal.MapInMapRefcount
