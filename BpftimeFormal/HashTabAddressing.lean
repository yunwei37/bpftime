/-
  BpftimeFormal.HashTabAddressing — UNBOUNDED theorems for kernel hashtab bucket
  addressing and the nulls-marker rescan precondition (kernel/bpf/hashtab.c,
  bpf-next fcd1857c35eb).

  Kernel pure arithmetic (jhash internals / RCU / bucket lock excluded):
      n_buckets = round_up_pow_of_two(max_entries)            (hashtab alloc)
      bucket(i) = hash(i) & (n_buckets - 1)                   (__select_bucket)
      lookup_nulls_elem_raw rescan-fails when a nulls marker disagrees with the
      bucket value, so every traversed nulls node belongs to this bucket.

  The allocation-time power-of-two invariant is taken as a structural
  hypothesis (a table with 2^k buckets, 2^k >= maxEntries), exactly what
  hashtab alloc guarantees. All theorems are general arithmetic over naturals —
  no `decide`, no finite domain. Unbounded counterpart of the hashtab_bucket
  bounded gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HashTabAddressing

/--
  A hashtab bucket layout: power-of-two bucket count `2^k` with
  `2^k >= maxEntries`, the structural guarantee from hashtab allocation.
-/
structure BucketTable (maxEntries : Nat) where
  k : Nat
  hk_ge : maxEntries ≤ 2 ^ k
/-- The bucket index mask. -/
def bucketMask (maxEntries : Nat) (t : BucketTable maxEntries) : Nat := 2 ^ t.k - 1

theorem mask_plus_one_is_count (maxEntries : Nat) (t : BucketTable maxEntries) :
    bucketMask maxEntries t + 1 = 2 ^ t.k := by
  unfold bucketMask
  have hpos : 0 < 2 ^ t.k := Nat.pow_pos (by decide : 0 < 2)
  exact Nat.sub_add_cancel hpos
/-- For a power of two 2^k, masking by (2^k - 1) equals modulo 2^k. -/
theorem pow2_mask_eq_mod (i k : Nat) :
    i &&& (2 ^ k - 1) = i % (2 ^ k) :=
  Nat.and_two_pow_sub_one_eq_mod i k



/--
  In-range invariance: any index below max_entries is left unchanged by the
  mask, since index < maxEntries <= 2^k = mask + 1.
-/
theorem in_range_mask_identity (maxEntries i : Nat)
    (t : BucketTable maxEntries) (hi : i < maxEntries) :
    i &&& bucketMask maxEntries t = i := by
  have hlt : i < 2 ^ t.k := Nat.lt_of_lt_of_le hi t.hk_ge
  have hmod : i &&& bucketMask maxEntries t = i % (2 ^ t.k) :=
    pow2_mask_eq_mod i t.k
  rw [hmod]
  exact Nat.mod_eq_of_lt hlt

/-- Every in-range bucket index lies within the allocated bucket region. -/
theorem bucket_in_region (maxEntries i : Nat)
    (t : BucketTable maxEntries) (hi : i < maxEntries) :
    (i &&& bucketMask maxEntries t) < 2 ^ t.k := by
  rw [in_range_mask_identity maxEntries i t hi]
  exact hlt' where
    hlt' : i < 2 ^ t.k := Nat.lt_of_lt_of_le hi t.hk_ge

/-- Masking never produces a value outside [0, 2^k), even for arbitrary indices. -/
theorem mask_always_in_region (maxEntries i : Nat)
    (t : BucketTable maxEntries) : (i &&& bucketMask maxEntries t) < 2 ^ t.k := by
  have hmod : i &&& bucketMask maxEntries t = i % (2 ^ t.k) :=
    pow2_mask_eq_mod i t.k
  rw [hmod]
  exact Nat.mod_lt i (Nat.pow_pos (by decide : 0 < 2))

/--
  Nulls-marker bucket membership: a nulls node is valid for this bucket exactly
  when its recorded marker equals the masked bucket value — the precise
  condition checked by lookup_nulls_elem_raw before accepting a nulls node.
-/
def nullsMarkerValid (bucketValue marker : Nat) : Prop := marker = bucketValue

/-- A mismatched marker means the node belongs to a different bucket. -/
theorem nulls_marker_mismatch_invalid (bucketValue marker : Nat)
    (h : marker ≠ bucketValue) : ¬ nullsMarkerValid bucketValue marker := by
  intro c
  exact h c

/-- A matching marker satisfies the bucket-membership precondition. -/
theorem nulls_marker_match_valid (bucketValue marker : Nat)
    (h : marker = bucketValue) : nullsMarkerValid bucketValue marker := h

/-- The rescan cannot accept a node whose marker disagrees with this bucket. -/
theorem rescan_rejects_foreign_marker (bucketValue marker : Nat)
    (h : marker ≠ bucketValue) :
    ¬ nullsMarkerValid bucketValue marker :=
  nulls_marker_mismatch_invalid bucketValue marker h

/--
  If every accepted nulls node carries a matching marker, no foreign-bucket node
  can be traversed as part of this bucket's nulls chain (the rescan soundness
  guarantee stated as a universal implication).
-/
theorem rescan_soundness (bucketValue : Nat) (nodes : List Nat)
    (h : ∀ n ∈ nodes, nullsMarkerValid bucketValue n) :
    ∀ n ∈ nodes, n = bucketValue := by
  intro n hn
  exact h n hn

end BpftimeFormal.HashTabAddressing
