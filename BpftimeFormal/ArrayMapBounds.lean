/-
  BpftimeFormal.ArrayMapBounds — UNBOUNDED theorems for the kernel array-map
  index mask and out-of-bounds rejection (kernel/bpf/arraymap.c, bpf-next
  fcd1857c35eb, 2026-11-29).

  Kernel semantics:
      index_mask = 2^ceil_log2(max_entries) - 1
      lookup(index): index >= max_entries -> NULL
                     else offset base + elem_size * (index & index_mask)

  The model packages the allocation-time invariant directly: the table size is
  a power of two 2^k with 2^k >= max_entries (exactly what array_map_alloc
  guarantees). Every theorem is proved for every such table, hence for the
  concrete rounded size the kernel chooses. No `decide`, no finite domain.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArrayMapBounds

/-- A valid array-map table: power-of-two size 2^k with 2^k >= maxEntries. -/
structure ArrayTable (maxEntries : Nat) where
  k : Nat
  hk_ge : maxEntries ≤ 2 ^ k

/-- The kernel index mask for such a table. -/
def indexMask (maxEntries : Nat) (t : ArrayTable maxEntries) : Nat :=
  2 ^ t.k - 1

/-- Masking by (2^k - 1) equals modulo 2^k (core bit arithmetic identity). -/
theorem pow2_mask_eq_mod (i k : Nat) :
    i &&& (2 ^ k - 1) = i % (2 ^ k) :=
  Nat.and_two_pow_sub_one_eq_mod i k

/-- The mask-plus-one is exactly the table size. -/
theorem mask_plus_one_is_table (maxEntries : Nat) (t : ArrayTable maxEntries) :
    indexMask maxEntries t + 1 = 2 ^ t.k := by
  unfold indexMask
  have hpos : 0 < 2 ^ t.k := Nat.pow_pos (by decide)
  exact Nat.sub_add_cancel hpos

/--
  Central in-range lemma: any index accepted by the bounds gate
  (`index < maxEntries`) is left unchanged by the mask, because
  index < maxEntries <= 2^k = mask + 1.
-/
theorem in_range_mask_identity (maxEntries : Nat) (t : ArrayTable maxEntries)
    {index : Nat} (hi : index < maxEntries) :
    index &&& indexMask maxEntries t = index := by
  have hlt : index < 2 ^ t.k := Nat.lt_of_lt_of_le hi t.hk_ge
  have hmod : index &&& indexMask maxEntries t = index % (2 ^ t.k) :=
    pow2_mask_eq_mod index t.k
  rw [hmod]
  exact Nat.mod_eq_of_lt hlt

/-- Out-of-bounds rejection as a proposition (the `index >= max_entries` gate). -/
def inBounds (maxEntries index : Nat) : Prop := index < maxEntries

theorem oob_rejected (maxEntries index : Nat) (h : maxEntries ≤ index) :
    ¬ inBounds maxEntries index := by
  simp [inBounds]
  omega

/-- Effective element index: in-range maps to itself, out-of-range is none. -/
def effectiveIndex (maxEntries : Nat) (t : ArrayTable maxEntries)
    (index : Nat) : Option Nat :=
  if index < maxEntries then
    some (index &&& indexMask maxEntries t)
  else none

/-- Every accepted lookup resolves to an index strictly inside the region. -/
theorem effective_index_in_region (maxEntries : Nat)
    (t : ArrayTable maxEntries) {index j : Nat}
    (h : effectiveIndex maxEntries t index = some j) :
    j < maxEntries := by
  unfold effectiveIndex at h
  split at h
  · next hb =>
    rw [in_range_mask_identity maxEntries t hb] at h
    injection h with hj
    exact hj ▸ hb
  · next hb => contradiction

/-- An in-range index is always accepted and keeps its canonical index. -/
theorem in_range_accepted_canonical (maxEntries : Nat)
    (t : ArrayTable maxEntries) {index : Nat} (hi : index < maxEntries) :
    effectiveIndex maxEntries t index = some index := by
  unfold effectiveIndex
  rw [ite_eq_left hi]
  rw [in_range_mask_identity maxEntries t hi]

/-- An out-of-range index is always rejected (no element, no alias). -/
theorem oob_no_alias (maxEntries : Nat) (t : ArrayTable maxEntries)
    {index : Nat} (h : maxEntries ≤ index) :
    effectiveIndex maxEntries t index = none := by
  unfold effectiveIndex
  rw [ite_eq_right (Nat.not_lt.mpr h)]

end BpftimeFormal.ArrayMapBounds
