/-
  BpftimeFormal.ProbeWriteIsolation - the bpftime_probe_write_user fault-
  isolation gate (host-safety contract #4), write-side counterpart to the
  read-side probe modules.

  Source audit + CBMC triad:
  results/helper-host-safety-audit-probe-prandom-time-20261129.md
  PROBE_FIXED passes 6/6; PROBE_BUGGY (accessibility gate removed) fails only
  "success never touches an inaccessible byte"; PROBE_ABLATED (negative-size
  check removed) fails only "negative size never succeeds". The two mutations
  violate distinct single assertions, so the model separates wild-pointer
  isolation from size validation and is non-vacuous.

  We model the destination as a per-byte accessibility list, the gate as a
  propositional success condition, and the two mutations as weakened
  conditions, then prove: a negative size can never succeed; a zero size is a
  no-deref success independent of the region; a positive-size success requires
  every touched byte to be accessible (no partial success); and each mutation
  admits a concrete counterexample the fixed gate rejects. The verifier's
  destination-buffer guarantee (in-range geometry) stays an explicit
  assumption in the bounded CBMC model; accessibility is the sole failure axis
  here. Bit-level process_vm_writev behavior stays in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ProbeWriteIsolation

/-! ### destination region as a per-byte accessibility list -/

/-- Every byte in the first `size` entries of the region is writable. -/
def prefixAccessible (region : List Bool) (size : Nat) : Prop :=
  ∀ b ∈ List.take size region, b = true

/--
  The fixed helper gate. `sizeValid` is the len >= 0 check (a negative len is
  rejected up front). A write succeeds only with a valid size and either a zero
  length (no byte is dereferenced) or every touched byte accessible.
-/
def writeSucceeds (sizeValid : Prop) (region : List Bool) (size : Nat) : Prop :=
  sizeValid ∧ (size = 0 ∨ prefixAccessible region size)

/-- Mutation BUGGY: the accessibility gate is removed (the raw-memcpy opt-out),
    so a "valid" size is reported successful regardless of accessibility. -/
def buggySucceeds (sizeValid : Prop) : Prop := sizeValid

/-- Mutation ABLATED: the negative-size check is removed, leaving only the
    accessibility/zero-length condition. -/
def ablatedSucceeds (region : List Bool) (size : Nat) : Prop :=
  size = 0 ∨ prefixAccessible region size

/-! ### size validation -/

/-- A negative (invalid) size can never pass the fixed gate, for any region and
    length: the sizeValid conjunct is false. -/
theorem negative_size_never_succeeds (region : List Bool) (size : Nat) :
    ¬ writeSucceeds False region size := by
  intro h
  exact h.left

/-- The ablated gate loses exactly this protection: with an invalid size it can
    still report success when the length is zero. -/
theorem ablated_admits_invalid_size (region : List Bool) :
    ablatedSucceeds region 0 := by
  unfold ablatedSucceeds
  exact Or.inl rfl

/-! ### zero length is a no-deref success -/

/-- A zero-length write succeeds on a valid size without touching the region at
    all, so it holds for every region, even a fully inaccessible one. -/
theorem zero_size_no_deref_success (region : List Bool) :
    writeSucceeds True region 0 := by
  unfold writeSucceeds
  constructor
  · trivial
  · exact Or.inl rfl

/-- Zero length does not depend on accessibility: the prefix predicate is not
    even required because the zero branch is selected. -/
theorem zero_size_independent_of_region (r1 r2 : List Bool) :
    writeSucceeds True r1 0 ∧ writeSucceeds True r2 0 :=
  ⟨zero_size_no_deref_success r1, zero_size_no_deref_success r2⟩

/-! ### no partial success: every touched byte must be accessible -/

/-- A positive-size success implies every byte in the touched prefix is
    accessible: the zero branch is excluded, so the accessibility branch holds. -/
theorem success_requires_full_accessibility (region : List Bool) (size : Nat)
    (hpos : size ≠ 0) (h : writeSucceeds True region size) :
    prefixAccessible region size := by
  have : size = 0 ∨ prefixAccessible region size := h.right
  cases this with
  | inl hz => exact absurd hz hpos
  | inr hp => exact hp

/-- If any touched byte is inaccessible, a positive-size write cannot succeed. -/
theorem inaccessible_byte_blocks (region : List Bool) (size : Nat)
    (hpos : size ≠ 0) (hbad : ¬ prefixAccessible region size) :
    ¬ writeSucceeds True region size := by
  intro h
  exact hbad (success_requires_full_accessibility region size hpos h)

/-! ### mutation discrimination (the gate is non-vacuous) -/

/-- On a valid one-byte write to an inaccessible destination, the fixed gate
    refuses while the BUGGY gate reports success: the gates disagree. -/
theorem buggy_gate_disagrees_on_wild_pointer :
    (¬ writeSucceeds True [false] 1) ∧ buggySucceeds True := by
  constructor
  · intro h
    have hp := success_requires_full_accessibility [false] 1 (by decide) h
    unfold prefixAccessible at hp
    simp at hp
  · trivial

/-- On an invalid zero-length write, the fixed gate refuses while the ABLATED
    gate reports success: removing size validation opens a distinct hole. -/
theorem ablated_gate_disagrees_on_invalid_size :
    (¬ writeSucceeds False [true] 0) ∧ ablatedSucceeds [true] 0 :=
  ⟨negative_size_never_succeeds [true] 0, ablated_admits_invalid_size [true]⟩

/-! ### concrete locks (finite lists discharged by simp) -/

/-- A fully accessible two-byte region with a valid positive size succeeds. -/
theorem concrete_all_accessible_succeeds :
    writeSucceeds True [true, true] 2 := by
  unfold writeSucceeds prefixAccessible
  simp

/-- A partially accessible region (second byte inaccessible) is rejected. -/
theorem concrete_partial_access_rejected :
    ¬ writeSucceeds True [true, false] 2 := by
  intro h
  have hp := success_requires_full_accessibility [true, false] 2 (by decide) h
  unfold prefixAccessible at hp
  simp at hp

/-- A zero-length write into a fully inaccessible region still succeeds. -/
theorem concrete_zero_into_inaccessible_succeeds :
    writeSucceeds True [false, false] 0 :=
  zero_size_no_deref_success [false, false]

end BpftimeFormal.ProbeWriteIsolation
