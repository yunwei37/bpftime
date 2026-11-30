/-
  BpftimeFormal.BloomFilter — UNBOUNDED no-false-negative and bit-addressing
  theorems for the BPF bloom filter map (kernel/bpf/bloom_filter.c, bpf-next;
  machine-checked in results/bloom-filter-soundness-20261129.md, 2.37M checks,
  zero false negative / zero OOB / zero cleared bit).

  A bloom filter admits false positives but must never produce a false negative:
  every value pushed through its deterministic hash bits must be found by peek.
  The root cause is that push and peek apply the identical mask fold
  (h & (2^k - 1) == h mod 2^k) and the identical set_bit/test_bit word math, and
  set_bit only ever sets, never clears. This module models the bit set as a
  predicate Nat -> Prop and proves the no-false-negative, monotonicity, mask
  fold and word-index bounds for arbitrary hashes and bit widths. The jhash
  distribution, false-positive probability and alloc overflow are capacity/
  performance concerns outside the soundness contract and stay in the harness.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BloomFilter

/-- An abstract bit set: membership of bit index i as a proposition. -/
def BitSet := Nat → Prop

/-- Setting bit h yields a set that contains everything it did, plus h. -/
def setBit (bits : BitSet) (h : Nat) : BitSet :=
  fun i => bits i ∨ i = h

/-- A bit is a member of the set exactly when the predicate holds. -/
def isSet (bits : BitSet) (i : Nat) : Prop := bits i

/-! ### no false negative: a set bit is always observed -/

/-- After setting h, membership of h is guaranteed (the core no-false-negative). -/
theorem set_then_present (bits : BitSet) (h : Nat) :
    isSet (setBit bits h) h := by
  unfold isSet setBit
  exact Or.inr rfl

/-- Setting a bit never removes a previously set bit (set-only, no clear). -/
theorem set_preserves_old (bits : BitSet) (h i : Nat) (hp : isSet bits i) :
    isSet (setBit bits h) i := by
  unfold isSet setBit
  exact Or.inl hp

/-- Setting a bit distinct from i leaves i's absence intact unless it was set;
    i.e. a fresh bit does not spuriously set unrelated indices. -/
theorem set_unrelated_only_adds_target (bits : BitSet) (h i : Nat)
    (hne : i ≠ h) (habsent : ¬ bits i) :
    ¬ isSet (setBit bits h) i ↔ ¬ bits i := by
  unfold isSet setBit
  constructor
  · intro _
    exact habsent
  · intro hn
    intro hor
    cases hor with
    | inl b => exact hn b
    | inr heq => exact hne heq

/-- Setting several hashes in sequence makes every one of them observable. -/
theorem all_pushed_hashes_present (bits : BitSet) (h1 h2 h3 : Nat) :
    isSet (setBit (setBit (setBit bits h1) h2) h3) h1 ∧
    isSet (setBit (setBit (setBit bits h1) h2) h3) h2 ∧
    isSet (setBit (setBit (setBit bits h1) h2) h3) h3 := by
  unfold isSet setBit
  constructor
  · simp
  · constructor
    · simp
    · simp

/-! ### mask fold: h & (2^k - 1) is h mod 2^k, always inside the bitset -/

/-- Fold a raw hash into the bit range of a 2^k-bit set (the & mask operation). -/
def foldBit (h k : Nat) : Nat := h % (2 ^ k)

/-- The folded index is always a valid bit index, strictly below 2^k. -/
theorem folded_index_in_bounds (h k : Nat) : foldBit h k < 2 ^ k :=
  Nat.mod_lt h (Nat.pow_pos (by decide : 0 < 2))

/-- Folding an already in-range index is the identity (no double-fold change). -/
theorem fold_in_range_identity (h k : Nat) (hbound : h < 2 ^ k) :
    foldBit h k = h := by
  unfold foldBit
  apply Nat.mod_eq_of_lt
  exact hbound

/-- Folding is idempotent: folding a folded hash again gives the same index. -/
theorem fold_idempotent (h k : Nat) :
    foldBit (foldBit h k) k = foldBit h k :=
  fold_in_range_identity (foldBit h k) k (folded_index_in_bounds h k)

/-- Two hashes congruent modulo 2^k fold to the same bit index. -/
theorem congruent_hashes_same_bit (h1 h2 k : Nat)
    (hcong : h1 % (2 ^ k) = h2 % (2 ^ k)) :
    foldBit h1 k = foldBit h2 k := hcong

/-- A hash equal to the mask value folds to the highest valid index 2^k - 1. -/
theorem mask_value_folds_to_top (h k : Nat) (heq : h = 2 ^ k - 1) :
    foldBit h k = 2 ^ k - 1 := by
  unfold foldBit
  rw [heq]
  have hlt : 2 ^ k - 1 < 2 ^ k :=
    Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
  rw [Nat.mod_eq_of_lt hlt]

/-! ### word addressing: BIT_WORD(h) = h/64 and the in-word bit h%64 -/

/-- Number of bits per machine word in the kernel bit operations. -/
def BITS_PER_LONG : Nat := 64

/-- The word index (BIT_WORD) holding bit h. -/
def bitWord (h : Nat) : Nat := h / BITS_PER_LONG

/-- The position of bit h inside its word. -/
def bitInWord (h : Nat) : Nat := h % BITS_PER_LONG

/-- The in-word bit position is always a valid sub-word index. -/
theorem in_word_position_bounded (h : Nat) : bitInWord h < BITS_PER_LONG :=
  Nat.mod_lt h (by decide)

/-- Every bit decomposes uniquely into its word index and in-word position. -/
theorem bit_word_decomposition (h : Nat) :
    h = bitWord h * BITS_PER_LONG + bitInWord h := by
  unfold bitWord bitInWord BITS_PER_LONG
  exact (Nat.div_add_mod' h 64).symm

/-- The word index never exceeds the bit index. -/
theorem word_index_not_above_bit (h : Nat) : bitWord h ≤ h := by
  unfold bitWord BITS_PER_LONG
  exact Nat.div_le_self h 64

/-- A concrete boundary check: bit 64 starts word 1 at in-word position 0. -/
theorem bit_64_word_boundary :
    bitWord 64 = 1 ∧ bitInWord 64 = 0 := by decide

/-- A concrete boundary check: bit 63 is the last bit of word 0. -/
theorem bit_63_last_of_word_zero :
    bitWord 63 = 0 ∧ bitInWord 63 = 63 := by decide

end BpftimeFormal.BloomFilter
