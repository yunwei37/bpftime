/-
  BpftimeFormal.DynPtrLinearBound - the dynptr check_off_len linear bounds
  gate shared by every dynptr type, in its in-tree subtraction form, with the
  zero-length no-op and the equivalence to the addition-overflow form.

  Source audit:
  results/linux-kernel-findings/kernel-dynptr-linear-bounds-audit.md (negative;
  include/linux/bpf.h bpf_dynptr_check_off_len). The kernel gate is:
      u64 size = __bpf_dynptr_size(ptr);
      if (len > size || offset > size - len) return -E2BIG;
  The subtraction is evaluated only after len <= size holds, so it cannot
  underflow; offset > size - len is then exactly equivalent to
  offset + len > size. Every dynptr memory access runs this gate first, and a
  zero length is an explicit supported no-op (ARG_MEM_SIZE_OR_ZERO).

  This is distinct from DynPtrSlice, which covers the XDP live-length
  revalidation after packet shrink; here the axis is the static (offset, len)
  window check against one recorded object size. We model the subtraction-form
  predicate in Nat, prove it accepts exactly the in-bounds windows (the
  equivalence to offset + len <= size), rejects over-long and over-offset
  requests, never underflows because of the len <= size precondition, and
  treats zero length as a no-op. The per-type loaders and the verifier ARG
  markers stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrLinearBound

/-! ### the in-tree subtraction-form gate -/

/-- An access window is rejected when its length exceeds the object or, given a
    non-over-long length, its offset passes size - len. -/
def rejected (size offset len : Nat) : Prop :=
  len > size ∨ offset > size - len

/-- The gate accepts exactly the non-rejected windows. -/
def accepted (size offset len : Nat) : Prop := ¬ rejected size offset len

/-! ### the len <= size precondition makes the subtraction safe -/

/-- A rejected over-long length is the first clause; this is checked before the
    subtraction size - len is ever evaluated. -/
theorem over_long_rejected (size len : Nat) (h : len > size) :
    rejected size 0 len := by
  unfold rejected
  exact Or.inl h

/-- When len <= size the Nat subtraction size - len is well behaved and the
    gate reduces to the single offset comparison. -/
theorem non_overflow_subtraction_form (size offset len : Nat)
    (hlen : len ≤ size) :
    rejected size offset len ↔ offset > size - len := by
  unfold rejected
  constructor
  · intro h
    rcases h with (h | h)
    · omega
    · exact h
  · intro h
    exact Or.inr h

/-! ### equivalence to the addition-form offset + len <= size -/

/-- Under len <= size, the subtraction-form offset test is equivalent to the
    addition-form window bound: offset + len <= size. -/
theorem subtraction_equals_addition_form (size offset len : Nat)
    (hlen : len ≤ size) :
    (offset ≤ size - len) ↔ (offset + len ≤ size) := by
  constructor
  · intro h
    omega
  · intro h
    omega

/-- The accepted windows are exactly those whose offset + len fits in size,
    which is the canonical in-bounds condition. -/
theorem accepted_iff_in_bounds (size offset len : Nat)
    (hlen : len ≤ size) :
    accepted size offset len ↔ offset + len ≤ size := by
  constructor
  · intro h
    unfold accepted rejected at h
    have h1 : ¬ len > size := fun ha => h (Or.inl ha)
    have h2 : ¬ offset > size - len := fun hb => h (Or.inr hb)
    omega
  · intro h
    unfold accepted rejected
    intro hr
    rcases hr with (hr | hr)
    · omega
    · omega

/-! ### concrete rejection of out-of-range windows -/

/-- A window whose end runs past size is rejected even with a zero offset. -/
theorem end_past_size_rejected (size len : Nat) (h : len > size) :
    ¬ accepted size 0 len := by
  unfold accepted rejected
  intro hn
  exact hn (Or.inl h)

/-- An in-bounds window is accepted: the canonical offset + len <= size form. -/
theorem in_bounds_window_accepted (size offset len : Nat)
    (h : offset + len ≤ size) :
    accepted size offset len := by
  have hlen : len ≤ size := by omega
  rw [accepted_iff_in_bounds size offset len hlen]
  exact h

/-- An offset that pushes the window past size is rejected. -/
theorem offset_past_window_rejected (size offset len : Nat)
    (hlen : len ≤ size) (h : offset + len > size) :
    ¬ accepted size offset len := by
  rw [accepted_iff_in_bounds size offset len hlen]
  omega

/-! ### zero length is an explicit no-op -/

/-- A zero-length access never exceeds the object size. -/
theorem zero_len_never_over_long (size : Nat) :
    ¬ (0 : Nat) > size := by omega

/-- A zero-length access is accepted for every offset up to and including size
    (the documented ARG_MEM_SIZE_OR_ZERO no-op); offsets beyond size are still
    rejected by the offset clause. -/
theorem zero_len_accepted_within_size (size offset : Nat)
    (h : offset ≤ size) :
    accepted size offset 0 := by
  unfold accepted rejected
  intro hn
  rcases hn with (hn | hn)
  · exact zero_len_never_over_long size hn
  · simp [Nat.sub_zero] at hn
    omega

/-- The zero-length no-op at offset zero is always accepted for any object. -/
theorem zero_len_zero_offset_always_accepted (size : Nat) :
    accepted size 0 0 :=
  zero_len_accepted_within_size size 0 (by omega)

/-! ### concrete decide-style locks -/

/-- An 8-byte object: a 4-byte window at offset 4 fits (4+4=8), at offset 5
    overflows (5+4=9). -/
theorem concrete_window_bounds :
    accepted 8 4 4 ∧ ¬ accepted 8 5 4 := by
  have h1 := in_bounds_window_accepted 8 4 4 (by decide)
  have h2 : ¬ accepted 8 5 4 :=
    offset_past_window_rejected 8 5 4 (by decide) (by decide)
  exact And.intro h1 h2

/-- Zero length at offset 8 (the object boundary) is still accepted. -/
theorem concrete_zero_len_at_boundary :
    accepted 8 8 0 :=
  zero_len_accepted_within_size 8 8 (by decide)

end BpftimeFormal.DynPtrLinearBound
