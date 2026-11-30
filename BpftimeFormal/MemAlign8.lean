/-
  BpftimeFormal.MemAlign8 - the 8-byte allocation alignment fix for 32-bit BPF
  atomics (kernel commit 41fb3a63e447, bpf: fix 32-bit object alignment, plus
  the lpm_trie companion 6856b42055e0).

  Source audit + executable gate:
  results/lane-gate-cross-review-memalign-20261129.md (512 misaligned 32-bit
  payloads pre-fix, 1025 failures when ALIGN is removed). The allocator header
  LLIST_NODE_SZ used to equal the pointer width, i.e. 4 on 32-bit, so the
  payload offset base + 4 was 4 mod 8; BPF permits 8-byte atomics whose
  arm32 LDREXD/STREXD fault on a misaligned address. The fix makes
  LLIST_NODE_SZ = ALIGN(sizeof(llist_node), 8), always 8.

  We model 8-byte alignment purely on Nat (no bitwise ops): isAligned8 x is
  x % 8 = 0 and align8 x is the least multiple of 8 not below x, written
  ((x + 7) / 8) * 8. We prove alignment is closed under addition, align8 is the
  least upper 8-multiple (aligned, at least x, below x + 8), the pre-fix
  4-byte header necessarily breaks alignment off an aligned base while the
  fixed 8-byte header preserves it, and the lpm round_up offset never precedes
  the end of the key (it is an upper bound). The actual arm32 fault and the
  1025-case mutation harness stay in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemAlign8

/-! ### 8-byte alignment predicate and the least upper multiple -/

/-- A natural address is 8-byte aligned exactly when it is a multiple of 8. -/
def isAligned8 (x : Nat) : Prop := x % 8 = 0

/-- Round up to the least multiple of 8 not below x (the Nat form of
    ALIGN(x, 8) = (x + 7) & ~7). -/
def align8 (x : Nat) : Nat := ((x + 7) / 8) * 8

/-- Zero is 8-byte aligned. -/
theorem zero_aligned : isAligned8 0 := by
  unfold isAligned8
  decide

/-- The result of align8 is always 8-byte aligned. -/
theorem align8_is_aligned (x : Nat) : isAligned8 (align8 x) := by
  unfold isAligned8 align8
  exact Nat.mul_mod_left ((x + 7) / 8) 8

/-- align8 never rounds down: the result is at least the input. -/
theorem align8_ge (x : Nat) : x ≤ align8 x := by
  unfold align8
  have h := Nat.div_add_mod (x + 7) 8
  omega

/-- align8 rounds up by strictly less than 8, so it is the least upper
    8-multiple (no smaller aligned value would still cover x). -/
theorem align8_lt_x_plus_8 (x : Nat) : align8 x < x + 8 := by
  unfold align8
  have hmod : (x + 7) % 8 < 8 := Nat.mod_lt (x + 7) (by decide)
  have h := Nat.div_add_mod (x + 7) 8
  omega

/-! ### alignment is closed under addition -/

/-- The sum of two 8-aligned addresses is 8-aligned. -/
theorem aligned_add_closed (a b : Nat)
    (ha : isAligned8 a) (hb : isAligned8 b) :
    isAligned8 (a + b) := by
  unfold isAligned8
  rw [Nat.add_mod, ha, hb]

/-- An 8-aligned base plus an 8-byte header stays aligned. -/
theorem aligned_base_plus_eight (base : Nat) (h : isAligned8 base) :
    isAligned8 (base + 8) :=
  aligned_add_closed base 8 h (by unfold isAligned8 <;> decide)

/-! ### the pre-fix 4-byte header breaks alignment; the fixed 8-byte one does not -/

/-- Off an 8-aligned base, a 4-byte header leaves the payload at 4 mod 8, which
    is not 8-byte aligned: the 32-bit atomic-fault condition. -/
theorem four_byte_header_misaligns (base : Nat) (h : isAligned8 base) :
    ¬ isAligned8 (base + 4) := by
  unfold isAligned8 at *
  rw [Nat.add_mod, h]
  decide

/-- The fixed 8-byte header keeps the payload 8-byte aligned off any aligned
    base, so the 64-bit atomic never faults on alignment. -/
theorem eight_byte_header_preserves (base : Nat) (h : isAligned8 base) :
    isAligned8 (base + 8) :=
  aligned_base_plus_eight base h

/-- The two header sizes produce opposite alignment outcomes off an aligned
    base: 4 misaligns, 8 preserves - the structural content of the fix. -/
theorem header_fix_contrast (base : Nat) (h : isAligned8 base) :
    ¬ isAligned8 (base + 4) ∧ isAligned8 (base + 8) :=
  And.intro (four_byte_header_misaligns base h)
    (eight_byte_header_preserves base h)

/-! ### lpm value offset: round_up never precedes the end of the key -/

/-- The rounded-up lpm value offset is an upper bound on the raw offset, so the
    value region never starts before the key ends. -/
theorem lpm_round_up_not_before_key (rawOffset : Nat) :
    rawOffset ≤ align8 rawOffset :=
  align8_ge rawOffset

/-- The rounded-up lpm offset is itself 8-aligned. -/
theorem lpm_round_up_aligned (rawOffset : Nat) :
    isAligned8 (align8 rawOffset) :=
  align8_is_aligned rawOffset

/-! ### concrete decide locks -/

/-- align8 on representative values yields the expected upper multiples. -/
theorem concrete_align_values :
    align8 0 = 0 ∧ align8 1 = 8 ∧ align8 8 = 8 ∧ align8 9 = 16 ∧ align8 4 = 8 :=
  by decide

/-- Off an aligned base 16, a 4-byte header misaligns but an 8-byte one aligns. -/
theorem concrete_header_contrast_at_16 :
    ¬ isAligned8 (16 + 4) ∧ isAligned8 (16 + 8) := by
  unfold isAligned8
  decide

end BpftimeFormal.MemAlign8
