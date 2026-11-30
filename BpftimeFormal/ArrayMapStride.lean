/-
  BpftimeFormal.ArrayMapStride — UNBOUNDED stride/offset theorems for the
  kernel array map element addressing (kernel/bpf/arraymap.c, bpf-next
  fcd1857c: elem_size = round_up(value_size,8); byte offset =
  elem_size * (index & index_mask); index >= max_entries is rejected).

  For an in-bounds index the mask is the identity (index < max_entries <=
  index_mask + 1), so the effective offset is exactly elem_size * index and
  lies inside the allocated region [0, max_entries * elem_size). This module
  proves the round-up alignment, the offset bounds, and the non-overlap of
  adjacent element slots for arbitrary counts/sizes. The mask identity over
  concrete shapes and out-of-bounds rejection enumeration are covered by the
  bounded arraymap-stride gate (22,704 exhaustive + 300k random, zero divergence).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArrayMapStride

/-- Round a byte size up to the next 8-byte boundary (arraymap elem_size). -/
def roundUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8

/-- Element byte offset for a (mask-identity) in-bounds index. -/
def elemOffset (index elemSize : Nat) : Nat := index * elemSize

/-- An index is addressable only when strictly below the entry capacity. -/
def inBounds (index maxEntries : Nat) : Prop := index < maxEntries

/-! ### round_up8 alignment properties -/

/-- round_up8 never shrinks the size. -/
theorem roundUp8_ge (n : Nat) : n ≤ roundUp8 n := by
  unfold roundUp8
  omega

/-- round_up8 adds at most seven padding bytes. -/
theorem roundUp8_lt_n_plus_8 (n : Nat) : roundUp8 n < n + 8 := by
  unfold roundUp8
  omega

/-- The rounded size is an exact multiple of eight. -/
theorem roundUp8_multiple_of_8 (n : Nat) : roundUp8 n % 8 = 0 := by
  unfold roundUp8
  rw [Nat.mul_mod]
  <;> simp

/-- A size already aligned to eight is unchanged. -/
theorem roundUp8_idem_aligned (k : Nat) : roundUp8 (8 * k) = 8 * k := by
  unfold roundUp8
  have h : (8 * k + 7) / 8 = k := by omega
  rw [h]
  exact Nat.mul_comm k 8

/-- round_up8 is monotone in its input. -/
theorem roundUp8_monotone (a b : Nat) (h : a ≤ b) : roundUp8 a ≤ roundUp8 b := by
  unfold roundUp8
  omega

/-! ### element offset arithmetic -/

/-- The first element starts at byte zero. -/
theorem zero_index_zero_offset (elemSize : Nat) : elemOffset 0 elemSize = 0 := by
  unfold elemOffset
  simp

/-- Offsets grow with the index for a non-empty element size. -/
theorem offset_monotone (i j elemSize : Nat) (hpos : 0 < elemSize) (h : i ≤ j) :
    elemOffset i elemSize ≤ elemOffset j elemSize := by
  unfold elemOffset
  exact Nat.mul_le_mul_right elemSize h

/-- Distinct in-bounds indices have distinct offsets for a non-empty element. -/
theorem distinct_indices_distinct_offsets (i j elemSize : Nat)
    (hpos : 0 < elemSize) (hne : i ≠ j) :
    elemOffset i elemSize ≠ elemOffset j elemSize := by
  unfold elemOffset
  intro heq
  have hc : i = j := Nat.mul_right_cancel hpos heq
  exact hne hc

/-! ### region containment and non-overlap -/

/--
  Every byte of an in-bounds element lies within the allocated region
  [0, maxEntries * elem_size): its last byte index is elemOffset + elemSize - 1
  and the exclusive end elemOffset + elemSize is at most the region size.
-/
theorem inbounds_element_within_region (index maxEntries elemSize : Nat)
    (hpos : 0 < elemSize) (hb : inBounds index maxEntries) :
    elemOffset index elemSize + elemSize ≤ maxEntries * elemSize := by
  unfold elemOffset inBounds at *
  have hle : index + 1 ≤ maxEntries := by omega
  have : (index + 1) * elemSize ≤ maxEntries * elemSize :=
    Nat.mul_le_mul_right elemSize hle
  have hidx : index * elemSize + elemSize = (index + 1) * elemSize :=
    (Nat.succ_mul index elemSize).symm
  rw [hidx]
  exact this

/-- The element start offset itself is strictly inside the region. -/
theorem inbounds_offset_inside_region (index maxEntries elemSize : Nat)
    (hpos : 0 < elemSize) (hb : inBounds index maxEntries) :
    elemOffset index elemSize < maxEntries * elemSize := by
  unfold elemOffset inBounds at *
  exact Nat.mul_lt_mul_of_pos_right hb hpos

/--
  Adjacent (or further apart) slots never overlap: the exclusive end of element
  i is no later than the start of element j whenever i < j.
-/
theorem slots_do_not_overlap (i j elemSize : Nat) (hpos : 0 < elemSize) (hlt : i < j) :
    elemOffset i elemSize + elemSize ≤ elemOffset j elemSize := by
  unfold elemOffset
  have hle : i + 1 ≤ j := by omega
  have : (i + 1) * elemSize ≤ j * elemSize := Nat.mul_le_mul_right elemSize hle
  have hi : i * elemSize + elemSize = (i + 1) * elemSize :=
    (Nat.succ_mul i elemSize).symm
  rw [hi]
  exact this

/-- The bounds predicate rejects exactly the indices at or above capacity. -/
theorem reject_iff_at_or_above_capacity (index maxEntries : Nat) :
    ¬ inBounds index maxEntries ↔ maxEntries ≤ index := by
  unfold inBounds
  omega

/-- A concrete aligned round-up check: 13 rounds to 16 (the #1043-family stride). -/
theorem roundUp8_13_is_16 : roundUp8 13 = 16 := by decide

/-- A concrete already-aligned size keeps its value. -/
theorem roundUp8_16_is_16 : roundUp8 16 = 16 := by decide

end BpftimeFormal.ArrayMapStride
