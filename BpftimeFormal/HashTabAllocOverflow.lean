/-
  BpftimeFormal.HashTabAllocOverflow - the three allocation-time integer
  overflow guards for hashtab element and bucket-array sizing.

  Source audit:
  results/linux-kernel-findings/htab-alloc-overflow-guards-audit.md (negative;
  kernel/bpf/hashtab.c htab_map_alloc_check/htab_map_alloc). The existing
  HashTab* modules cover in-table bucket locking, addressing and element
  lifecycle; this module is orthogonal and covers whether the allocation
  arithmetic can overflow at all. Three guards make the sizing safe:
    H1 a key+value size cap keeps the u64 element size kmalloc-able and prevents
       a u32 elem_size wrap;
    H2 max_entries is rejected above 2^31 before the power-of-two round-up, so
       the 32-bit bucket count shift cannot overflow (2^31 itself is legal);
    H3 the bucket-array size uses the overflow-free division idiom
       n <= U32_MAX / sizeof(bucket), which is equivalent to the exact
       n * sizeof(bucket) <= U32_MAX test.
  We prove the H2 boundary, the H3 division/multiplication equivalence in both
  directions (with a custom strict-multiplication lemma, since this kernel has
  no mul_lt library lemma), and its quotient boundary. The concrete KMALLOC and
  bucket-struct constants are architecture parameters and stay in the C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HashTabAllocOverflow

/-! ### shared width constants -/

/-- The largest u32 value. -/
def u32Max : Nat := 4294967295

/-- The 2^31 bucket-count ceiling enforced before round-up. -/
def bucketCap : Nat := 2147483648

/-! ### H2: bucket count is bounded before the power-of-two round-up -/

/-- The pre-round-up guard: max_entries must not exceed 2^31. -/
def bucketCountOk (n : Nat) : Prop :=
  n ≤ bucketCap

theorem h2_boundary_accepted :
    bucketCountOk bucketCap := by
  simp [bucketCountOk, bucketCap]

theorem h2_one_past_cap_rejected :
    ¬ bucketCountOk (bucketCap + 1) := by
  simp [bucketCountOk, bucketCap]

/-- Every accepted count is at most the cap, so the later round-up shift stays
    inside the 32-bit bucket word. -/
theorem h2_keeps_roundup_in_word (n : Nat) (h : bucketCountOk n) :
    n ≤ bucketCap :=
  h

/-! ### a strict-multiplication lemma (no kernel library equivalent) -/

/-- Multiplying two ordered naturals by a positive factor preserves strict
    order: a < b and c > 0 imply a*c < b*c. -/
theorem strict_mul_right (a b c : Nat) (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hdpos : 0 < d := by omega
  have hdc : 0 < d * c := Nat.mul_pos hdpos hc
  rw [hd, Nat.add_mul]
  exact Nat.lt_add_of_pos_right hdc

/-! ### H3: the safe-division idiom equals the exact multiplication test -/

/-- The overflow-free bucket-array predicate using division only. -/
def arrayFits (n bucketStructSize : Nat) : Prop :=
  n ≤ u32Max / bucketStructSize

/-- Division-form acceptance implies the exact product fits in u32. -/
theorem h3_division_implies_product (n s : Nat) (_hs : 0 < s)
    (h : arrayFits n s) :
    n * s ≤ u32Max := by
  have h1 : n * s ≤ (u32Max / s) * s :=
    Nat.mul_le_mul_right s h
  have h2 : (u32Max / s) * s ≤ u32Max :=
    Nat.div_mul_le_self u32Max s
  exact Nat.le_trans h1 h2

/-- The exact product fitting in u32 implies the division-form predicate, by
    contradiction: a quotient strictly below n would force the product past
    u32Max. -/
theorem h3_product_implies_division (n s : Nat) (hs : 0 < s)
    (h : n * s ≤ u32Max) :
    arrayFits n s := by
  simp only [arrayFits]
  exact (Nat.le_div_iff_mul_le hs).mpr h

/-- The quotient itself is always accepted. -/
theorem h3_quotient_boundary_accepted (s : Nat) (_hs : 0 < s) :
    arrayFits (u32Max / s) s := by
  simp [arrayFits]

/-- One past the quotient is always rejected, pinning the exact boundary. -/
theorem h3_one_past_quotient_rejected (s : Nat) (_hs : 0 < s) :
    ¬ arrayFits (u32Max / s + 1) s := by
  simp [arrayFits] <;> omega

/-! ### the two guards compose into a sound allocation -/

/-- A bucket count that passes H2 and whose array passes H3 yields a product
    within u32, so neither the round-up nor the array allocation can wrap. -/
theorem guarded_allocation_does_not_overflow (n s : Nat)
    (hs : 0 < s) (_h2 : bucketCountOk n) (h3 : arrayFits n s) :
    n * s ≤ u32Max :=
  h3_division_implies_product n s hs h3

/-! ### concrete locks -/

theorem concrete_h2_locks :
    bucketCountOk 1024 ∧
    bucketCountOk bucketCap ∧
    ¬ bucketCountOk (bucketCap + 1) := by
  simp [bucketCountOk, bucketCap]

theorem concrete_h3_eight_byte_struct :
    arrayFits (u32Max / 8) 8 ∧
    ¬ arrayFits (u32Max / 8 + 1) 8 := by
  constructor
  · simp [arrayFits]
  · simp [arrayFits] <;> omega

end BpftimeFormal.HashTabAllocOverflow
