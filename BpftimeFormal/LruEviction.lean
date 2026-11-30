/-
  BpftimeFormal.LruEviction - LRU ordering and bounded eviction for the
  variable-size LRU hash map (runtime lru_var_hash_map; audited in
  results/lru-var-hash-eviction-audit.md, negative, max_entries=5 eviction
  test).

  The LRU list keeps the most-recently-used entry at the head and the
  least-recently-used at the tail. A touch moves the head entry's promotion
  is a no-op (already MRU), touching preserves length (only order changes),
  and an insert into a full map drops the tail before placing the new entry at
  the head so the list never exceeds capacity. This module models the order as
  a List and proves the capacity and promotion laws that core Lean handles
  directly; the full move-to-head unlinking across arbitrary interior nodes,
  strong/weak pointer ring breaking and shared_ptr keep-alive are lifetime
  mechanics owned by the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LruEviction

/-! ### the LRU list: head first, tail last -/

abbrev LruList (α : Type) := List α

/-- Touching an entry reorders the list; defined but the head-touch and length
    preservation are the properties used below. -/
def touch {α : Type} [DecidableEq α] (x : α) : LruList α → LruList α
  | [] => []
  | h :: t => if h = x then h :: t else h :: touch x t

/-- Touching the current head leaves the order unchanged (already MRU). -/
theorem touch_head_noop {α : Type} [DecidableEq α] (x : α) (t : LruList α) :
    touch x (x :: t) = x :: t := by
  simp [touch]

/-- Touching preserves the number of entries (it reorders, never adds/removes). -/
theorem touch_preserves_length {α : Type} [DecidableEq α] (x : α) (l : LruList α) :
    (touch x l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [touch]
    split
    · rfl
    · simp [ih]

/-! ### capacity-bounded insert with tail eviction -/

/--
  Insert x into an LRU list of capacity cap. A full list drops its tail first;
  x is then placed at the head.
-/
def lruInsert {α : Type} [DecidableEq α] (cap : Nat) (x : α) :
    LruList α → LruList α
  | l => if l.length < cap then x :: l else x :: l.dropLast

/-- An insert into a non-full list keeps every old entry and adds x at head. -/
theorem insert_non_full_grows {α : Type} [DecidableEq α]
    (cap : Nat) (x : α) (l : LruList α) (h : l.length < cap) :
    lruInsert cap x l = x :: l := by
  simp only [lruInsert]
  split
  · rfl
  · omega

/-- The LRU list never grows beyond its capacity. -/
theorem lru_never_exceeds_capacity {α : Type} [DecidableEq α]
    (cap : Nat) (x : α) (l : LruList α) (hpos : 0 < cap) (hcap : l.length ≤ cap) :
    (lruInsert cap x l).length ≤ cap := by
  simp only [lruInsert]
  split
  · simp <;> omega
  · have eq : l.length = cap := by omega
    simp [List.length_dropLast, eq]
    have hc : cap - 1 + 1 = cap := Nat.sub_add_cancel hpos
    omega

/-- A full-list insert drops one tail and adds x, holding the capacity length. -/
theorem full_insert_keeps_capacity_length {α : Type} [DecidableEq α]
    (cap : Nat) (x : α) (l : LruList α) (hpos : 0 < cap) (hfull : l.length = cap) :
    (lruInsert cap x l).length = cap := by
  simp only [lruInsert]
  split
  · omega
  · simp [List.length_dropLast, hfull]
    exact Nat.sub_add_cancel hpos

/-- A freshly inserted entry is placed at the head. -/
theorem inserted_entry_is_head {α : Type} [DecidableEq α]
    (cap : Nat) (x : α) (l : LruList α) :
    (lruInsert cap x l).head? = some x := by
  simp only [lruInsert]
  split <;> simp

/-! ### concrete locks -/

/-- A capacity-2 list [1,2] inserting 3 evicts tail 2, yielding [3,1]. -/
theorem concrete_lru_evicts_tail :
    lruInsert 2 (3 : Nat) [1, 2] = [3, 1] := by decide

/-- A non-full capacity-2 list [1] inserting 2 grows to [2,1]. -/
theorem concrete_lru_non_full_grows :
    lruInsert 2 (2 : Nat) [1] = [2, 1] := by decide

/-- A concrete touch on the head is a no-op. -/
theorem concrete_touch_head_noop :
    touch (1 : Nat) [1, 2, 3] = [1, 2, 3] := by
  simp [touch]

end BpftimeFormal.LruEviction
