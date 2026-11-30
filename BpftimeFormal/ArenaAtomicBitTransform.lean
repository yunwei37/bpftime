/-
  BpftimeFormal.ArenaAtomicBitTransform - the x86 JIT address rewrite that
  forces a misaligned bpf_arena atomic to fault before it can take a split lock.

  Source audit:
  results/linux-kernel-findings/arena-atomic-align-fix-audit.md (negative;
  commit 62a99ab25c91 emit_arena_align_check). ArenaAtomicAlign already models
  the alignment predicate, the boolean aligned/misaligned gate and the
  locked-RMW scope; this module is orthogonal and models the actual bit-level
  transform the JIT emits. For an atomic of size S = 2^k the rewrite moves the
  low-k address residue t into the high (64-k) bits via
  aux = dst OR (t << (64-k)). When the access is aligned t is zero, so the
  shifted term is zero and aux equals dst (the target is unchanged and stays
  canonical); when misaligned t is nonzero, the shifted term sets a high bit in
  the non-canonical region and the access faults before the bus lock. We prove
  the positive-pow fact the shift relies on, the zero-residue no-op, the
  nonzero-residue high injection and the 2^48 canonical boundary, and the
  concrete zero/nonzero locks. The host non-canonical #GP delivery and extable
  stay in the source audit; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArenaAtomicBitTransform

/-! ### the positive power-of-two fact used by the shift -/

/-- Every power 2^n with n > 0 is positive. -/
theorem pow_two_positive (n : Nat) (hn : 0 < n) : 0 < 2 ^ n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
      cases n with
      | zero => decide
      | succ m => simp [Nat.pow_succ] at * <;> omega

/-! ### the JIT address rewrite -/

/-- The bit count k = ilog2(S) for an atomic size S; the audit only needs k in
    0..3 for the 1/2/4/8-byte atomics. -/
def kInRange (k : Nat) : Prop := k ≤ 3

/-- aux = dst OR (t << (64-k)): OR the low-k residue shifted into the high bits. -/
def auxBuild (dst t k : Nat) : Nat :=
  Nat.lor dst (Nat.shiftLeft t (64 - k))

/-! ### aligned access: zero residue makes the rewrite a no-op -/

/-- When the residue t is zero the shifted high term is zero, so aux equals dst
    regardless of k: the aligned target address is preserved bit-for-bit. -/
theorem zero_residue_is_noop (dst k : Nat) :
    auxBuild dst 0 k = dst := by
  simp [auxBuild]

/-- The effective address is then the original base plus offset unchanged. -/
theorem aligned_effective_address_unchanged (dst r12 off k : Nat) :
    r12 + auxBuild dst 0 k + off = r12 + dst + off := by
  rw [zero_residue_is_noop]

/-! ### misaligned access: a nonzero residue injects a high non-canonical bit -/

/-- A nonzero residue shifted by (64-k), with k <= 3 so the shift is at least 61
    bits, is a strictly positive high-region value. -/
theorem nonzero_residue_shifts_high (t k : Nat)
    (ht : 0 < t) (hk : k ≤ 3) :
    0 < Nat.shiftLeft t (64 - k) := by
  have he : 0 < 64 - k := by omega
  have hp : 0 < 2 ^ (64 - k) := pow_two_positive (64 - k) he
  simp [Nat.shiftLeft_eq, ht, hp]

/-- The smallest high injection (shift of 1 by 48) reaches the 2^48 boundary
    above which a 64-bit address is non-canonical. -/
theorem high_injection_reaches_canonical_boundary :
    Nat.shiftLeft 1 48 = 281474976710656 := by
  simp [Nat.shiftLeft_eq] <;> decide

/-- Any nonzero residue shifted by at most 48 lands at or above the 2^48
    non-canonical threshold (the worst case k = 3 gives a 61-bit shift, even
    higher), so the resulting address faults before the locked instruction. -/
theorem nonzero_residue_breaks_canonical (t k : Nat)
    (ht : 0 < t) (hk : k ≤ 3) :
    Nat.shiftLeft t (64 - k) ≥ 281474976710656 := by
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk3 with (rfl | rfl | rfl | rfl) <;>
    simp [Nat.shiftLeft_eq] <;> omega

/-! ### the transform discriminates the two audit invariants -/

/-- The same dst gives aux = dst for an aligned (zero-residue) access but a
    raised high value for a misaligned (nonzero-residue) access, which is exactly
    the S1 no-false-fault / S2 must-fault split. -/
theorem transform_splits_aligned_from_misaligned (dst t k : Nat)
    (ht : 0 < t) (hk : k ≤ 3) :
    auxBuild dst 0 k = dst ∧
      Nat.shiftLeft t (64 - k) ≥ 281474976710656 :=
  ⟨zero_residue_is_noop dst k,
   nonzero_residue_breaks_canonical t k ht hk⟩

/-! ### concrete locks -/

/-- Representative 8-byte (k = 3) residues: zero is a no-op, one injects at the
    2^61 high bit well past the 2^48 canonical ceiling. -/
theorem concrete_eight_byte_locks :
    auxBuild 100 0 3 = 100 ∧
    Nat.shiftLeft 1 61 ≥ 281474976710656 := by
  constructor
  · simp [auxBuild]
  · simp [Nat.shiftLeft_eq] <;> omega

end BpftimeFormal.ArenaAtomicBitTransform
