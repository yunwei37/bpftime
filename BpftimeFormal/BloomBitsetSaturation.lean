/-
  BpftimeFormal.BloomBitsetSaturation - the bloom-filter bitmap size
  check_mul_overflow detection, saturation clamp and byte conversion.

  Source audit:
  results/linux-kernel-findings/bloom-bitset-overflow-saturation-audit.md
  (negative; kernel/bpf/bloom_filter.c bloom_map_alloc). BloomFilter already
  covers the no-false-negative bit-set semantics and mask folding; this module
  is orthogonal and covers the allocation-time size arithmetic that keeps the
  bitmap itself from integer overflow. Two products
  (max_entries * nr_hash, then *7/5) are run through check_mul_overflow, and if
  either overflows u32 or the bit count exceeds 2^31 the map saturates to a fixed
  U32_MAX mask (a 2^32-bit / 2^29-byte bitmap) instead of trusting a wrapped
  value; the byte count is then computed in u64 via BITS_TO_LONGS. We model the
  overflow Prop predicate, the saturation decision, the fixed saturated geometry
  and the ceiling byte conversion, and prove the counterfactual that a naive u32
  multiply would wrap to a smaller value and slip past the check. The hash
  distribution and map concurrency stay in BloomFilter/the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BloomBitsetSaturation

/-! ### u32 overflow detection -/

/-- The largest u32 value. -/
def u32Max : Nat := 4294967295

/-- The 2^31 bit-count ceiling above which the map saturates. -/
def nrBitsCap : Nat := 2147483648

/-- check_mul_overflow: the true product does not fit in u32 (Prop). -/
def mulOverflows (a b : Nat) : Prop :=
  a * b > u32Max

/-- A representative large product the audit confirms overflows (u32max * 15). -/
theorem large_product_overflows :
    mulOverflows u32Max 15 := by
  simp [mulOverflows, u32Max] <;> decide

/-- A small in-range product does not trip the detector. -/
theorem small_product_in_range :
    ¬ mulOverflows 100 3 := by
  simp [mulOverflows, u32Max] <;> decide

/-- The detector is monotone in the first operand over non-negative inputs. -/
theorem overflow_monotone (a1 a2 b : Nat) (h : a1 ≤ a2)
    (htrip : mulOverflows a1 b) :
    mulOverflows a2 b :=
  Nat.lt_of_lt_of_le htrip (Nat.mul_le_mul_right b h)

/-! ### the saturation decision -/

/-- Whether the computed bit count must take the saturated branch. -/
def mustSaturate (productOverflow : Bool) (nrBits : Nat) : Bool :=
  productOverflow || (nrBits > nrBitsCap)

/-- The saturated bitset mask is the fixed U32_MAX regardless of the input. -/
def saturatedMask : Nat := u32Max

/-- Select the mask: saturation yields the fixed maximum, otherwise the
    power-of-two bit count minus one (the round-up is assumed already applied). -/
def selectMask (productOverflow : Bool) (nrBits : Nat) : Nat :=
  if mustSaturate productOverflow nrBits then saturatedMask else nrBits - 1

/-- Any overflow forces the fixed saturated mask. -/
theorem overflow_forces_saturation (nrBits : Nat) :
    selectMask true nrBits = saturatedMask := by
  simp [selectMask, mustSaturate, saturatedMask]

/-- A bit count past the cap also saturates even without a multiply overflow. -/
theorem over_cap_forces_saturation (nrBits : Nat) (h : nrBits > nrBitsCap) :
    selectMask false nrBits = saturatedMask := by
  simp [selectMask, mustSaturate, saturatedMask, h]

/-- An in-range, non-overflowing count keeps its own (bits - 1) mask. -/
theorem in_range_keeps_own_mask (nrBits : Nat)
    (_hpos : 0 < nrBits) (hcap : nrBits ≤ nrBitsCap) :
    selectMask false nrBits = nrBits - 1 := by
  simp [selectMask, mustSaturate]
  omega

/-! ### the saturated bitmap has a fixed, bounded geometry -/

/-- BITS_TO_LONGS: the number of 64-bit words needed to cover `bits` bits. -/
def bitsToLongs (bits : Nat) : Nat :=
  (bits + 63) / 64

/-- The bitmap byte size is the word count times 8 bytes per long. -/
def bytesFor (bits : Nat) : Nat :=
  bitsToLongs bits * 8

/-- The words always cover at least the requested number of bits (ceiling). -/
theorem words_cover_all_bits (bits : Nat) :
    bitsToLongs bits * 64 ≥ bits := by
  simp [bitsToLongs] <;> omega

/-- The byte region therefore covers every bit, with no truncation. -/
theorem bytes_cover_all_bits (bits : Nat) :
    bytesFor bits * 8 ≥ bits := by
  simp [bytesFor, bitsToLongs] <;> omega

/-- The saturated 2^32-bit bitmap is exactly 2^29 bytes (512 MiB), the fixed
    geometry the audit pins. -/
theorem saturated_bitmap_byte_size :
    bytesFor (saturatedMask + 1) = 536870912 := by
  simp [bytesFor, bitsToLongs, saturatedMask, u32Max] <;> decide

/-! ### counterfactual: a naive u32 multiply wraps and evades the check -/

/-- The naive wrapped product keeps only the low 32 bits. -/
def naiveMulU32 (a b : Nat) : Nat :=
  (a * b) % 4294967296

/-- When the true product overflows, the wrapped value is strictly smaller, so a
    check against the wrapped value alone would miss the overflow. -/
theorem wrapped_product_underestimates (a b : Nat)
    (h : mulOverflows a b) :
    naiveMulU32 a b < a * b := by
  have hge : (4294967296 : Nat) ≤ a * b := by
    simp only [mulOverflows, u32Max] at h
    omega
  have hmod0 : 0 < (4294967296 : Nat) := by decide
  have hlt : (a * b) % 4294967296 < 4294967296 :=
    Nat.mod_lt (a * b) hmod0
  exact Nat.lt_of_lt_of_le hlt hge

/-- The concrete audit case: 2^31 * 2 = 2^32 truly overflows u32, and the naive
    wrap reduces it to 0, which a wrap-only detector would wrongly accept. -/
theorem concrete_naive_wrap_evades :
    mulOverflows nrBitsCap 2 ∧
    naiveMulU32 nrBitsCap 2 = 0 := by
  constructor
  · simp [mulOverflows, nrBitsCap, u32Max] <;> decide
  · simp [naiveMulU32, nrBitsCap, u32Max] <;> decide

end BpftimeFormal.BloomBitsetSaturation
