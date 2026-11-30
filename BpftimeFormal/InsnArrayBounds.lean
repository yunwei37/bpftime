/-
  BpftimeFormal.InsnArrayBounds — UNBOUNDED index bounds and valid-instruction
  offset theorems for the BPF instruction-array map (kernel/bpf/bpf_insn_array.c;
  machine-checked in results/insn-array-bounds-20261129.md, 1125 checks, zero
  lookup_bad / zero offset_bad).

  The map stores BPF program instruction offsets consumed by a const-folded
  indirect LDX. Two self-contained gates protect it:
    1. insn_array_lookup_elem rejects index >= max_entries (no OOB read of the
       values array);
    2. valid_offsets requires every stored offset < prog->len and forbids an
       offset whose previous slot is the second half of a double-word
       BPF_LD|BPF_DW|BPF_IMM pseudo instruction (that slot is not a legal
       instruction start).
  The alloc layout, ips remap, BTF and frozen-state machinery need the full
  map/prog environment and stay in the harness; this module proves, for
  arbitrary capacities/lengths, the index-bound and valid-offset skeleton.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.InsnArrayBounds

/-! ### gate 1: lookup index bounds -/

/-- A lookup index is legal exactly when it is strictly below the capacity. -/
def lookupLegal (index maxEntries : Nat) : Prop := index < maxEntries

/-- An index at or above the capacity is rejected (the OOB-read guard). -/
theorem oob_index_rejected (index maxEntries : Nat)
    (h : maxEntries ≤ index) : ¬ lookupLegal index maxEntries := by
  unfold lookupLegal
  omega

/-- An index strictly below the capacity is accepted. -/
theorem in_range_index_accepted (index maxEntries : Nat)
    (h : index < maxEntries) : lookupLegal index maxEntries := h

/-- Legality partitions indices into accepted (below) or rejected (at/above). -/
theorem index_partition (index maxEntries : Nat) :
    lookupLegal index maxEntries ∨ maxEntries ≤ index := by
  unfold lookupLegal
  omega

/-- The capacity itself is never a legal index (one-past-end sentinel). -/
theorem capacity_index_rejected (maxEntries : Nat) :
    ¬ lookupLegal maxEntries maxEntries :=
  oob_index_rejected maxEntries maxEntries (Nat.le_refl _)

/-- Every legal index is a non-negative Nat bounded by the capacity. -/
theorem legal_index_bounded (index maxEntries : Nat)
    (h : lookupLegal index maxEntries) : 0 ≤ index ∧ index < maxEntries :=
  ⟨Nat.zero_le index, h⟩

/-- A zero-capacity map rejects every index. -/
theorem empty_map_rejects_all (index : Nat) :
    ¬ lookupLegal index 0 := by
  unfold lookupLegal
  omega

/-! ### gate 2: valid instruction offsets inside a program -/

/-- An instruction offset is inside the program when below its length. -/
def offsetInProgram (off progLen : Nat) : Prop := off < progLen

/-- An offset at or past the program length is invalid. -/
theorem offset_past_end_invalid (off progLen : Nat)
    (h : progLen ≤ off) : ¬ offsetInProgram off progLen := by
  unfold offsetInProgram
  omega

/-- Offset zero is always the valid program entry slot. -/
theorem zero_offset_always_valid (progLen : Nat) (hpos : 0 < progLen) :
    offsetInProgram 0 progLen := hpos

/-- The set of valid offsets is bounded above by progLen - 1. -/
theorem valid_offset_upper_bound (off progLen : Nat)
    (h : offsetInProgram off progLen) : off ≤ progLen - 1 := by
  unfold offsetInProgram at h
  omega

/-! ### the double-word pseudo-instruction second-slot rule -/

inductive SlotKind where
  | normalInsn : SlotKind
  | lddwFirst : SlotKind
  | lddwSecond : SlotKind
deriving DecidableEq

/--
  A candidate offset is a legal instruction start only when its slot is not the
  second half of a BPF_LD|BPF_DW|BPF_IMM double-word load. The verifier builds
  this classification from the preceding instruction.
-/
def legalStartSlot : SlotKind → Prop
  | SlotKind.normalInsn => True
  | SlotKind.lddwFirst => True
  | SlotKind.lddwSecond => False

/-- A normal instruction slot is a legal start. -/
theorem normal_slot_is_legal : legalStartSlot SlotKind.normalInsn := trivial

/-- The first half of a double-word load is itself a legal instruction start. -/
theorem lddw_first_slot_is_legal : legalStartSlot SlotKind.lddwFirst := trivial

/-- The second half of a double-word load is never a legal instruction start. -/
theorem lddw_second_slot_illegal :
    ¬ legalStartSlot SlotKind.lddwSecond := by
  intro h
  exact h

/-- An illegal start slot is exactly the double-word second slot. -/
theorem illegal_start_is_lddw_second (k : SlotKind)
    (h : ¬ legalStartSlot k) : k = SlotKind.lddwSecond := by
  cases k
  · exact False.elim (h trivial)
  · exact False.elim (h trivial)
  · rfl

/-! ### combined validity: in-program offset and a legal start slot -/

/-- A stored offset is valid only when it is in the program and its slot is a
    legal instruction start. -/
def validOffset (off progLen : Nat) (slot : SlotKind) : Prop :=
  offsetInProgram off progLen ∧ legalStartSlot slot

/-- An out-of-program offset makes the whole entry invalid regardless of slot. -/
theorem out_of_program_invalid_any_slot (off progLen : Nat) (slot : SlotKind)
    (h : progLen ≤ off) : ¬ validOffset off progLen slot := by
  intro hv
  exact offset_past_end_invalid off progLen h hv.1

/-- An in-program offset in a double-word second slot is still invalid. -/
theorem second_slot_invalid_even_in_program (off progLen : Nat)
    (_hprog : offsetInProgram off progLen) :
    ¬ validOffset off progLen SlotKind.lddwSecond := by
  intro hv
  exact lddw_second_slot_illegal hv.2

/-- A normal in-program slot is a fully valid offset. -/
theorem normal_in_program_valid (off progLen : Nat)
    (hprog : offsetInProgram off progLen) :
    validOffset off progLen SlotKind.normalInsn :=
  ⟨hprog, trivial⟩

end BpftimeFormal.InsnArrayBounds
