/-
  BpftimeFormal.RingBufAdmission - producer admission arithmetic for the
  BPF ringbuf (kernel/bpf/ringbuf.c bpf_ringbuf_has_space; audited in
  results/linux-kernel-findings/ringbuf-admission-live-reaudit.md, 1.55M
  exhaustive checks, strict-boundary mutation caught, negative).

  A producer may reserve space only when the span to the new position stays
  strictly within the ring size; a loose boundary would overrun live data.
  Positions reduce modulo a power-of-two size, and modular arithmetic is
  translation-invariant, which is why the U64 wrap-around cannot break
  admission. This module models positions as Nats modulo the size and proves
  the strict boundary, rejection at/over capacity, translation invariance, and
  the 8-aligned record length. The verbatim u64 C arithmetic and the
  1.55M-check exhaustive harness stay in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufAdmission

/-! ### ring positions modulo size -/

/-- A ring position reduced into [0, size). -/
def ringPos (size : Nat) (p : Nat) : Nat := p % size

/-- Reducing a position yields an in-range index. -/
theorem position_in_range (size p : Nat) (hpos : 0 < size) :
    ringPos size p < size := Nat.mod_lt p hpos

/-- Reducing an already in-range position is identity. -/
theorem in_range_position_stable (size p : Nat) (h : p < size) :
    ringPos size p = p := Nat.mod_eq_of_lt h

/-! ### strict admission boundary (propositional, no Bool/if) -/

/-- Admission is granted exactly when the reservation span is strictly below
    the ring size. -/
def admissionGranted (size span : Nat) : Prop := span < size

/-- A span strictly under the size is admitted. -/
theorem under_size_admitted (size span : Nat) (h : span < size) :
    admissionGranted size span := h

/-- A span equal to the full ring size is rejected (strict boundary). -/
theorem full_size_rejected (size : Nat) (_hpos : 0 < size) :
    ¬ admissionGranted size size := by
  unfold admissionGranted
  exact Nat.lt_irrefl size

/-- A span at or beyond the ring size is rejected. -/
theorem at_or_over_size_rejected (size span : Nat) (h : size ≤ span) :
    ¬ admissionGranted size span := by
  unfold admissionGranted
  omega

/-- Admission is exhaustive: a span is either granted or rejected. -/
theorem admission_partition (size span : Nat) :
    admissionGranted size span ∨ ¬ admissionGranted size span := by
  unfold admissionGranted
  by_cases h : span < size
  · exact Or.inl h
  · exact Or.inr h

/-! ### translation invariance (covers U64 wrap-around) -/

/-- Adding a common delta modulo size keeps equal positions equal. -/
theorem translation_preserves_equality (size delta a b : Nat)
    (h : a % size = b % size) :
    (a + delta) % size = (b + delta) % size := by
  have ha : (a + delta) % size = (a % size + delta % size) % size := Nat.add_mod a delta size
  have hb : (b + delta) % size = (b % size + delta % size) % size := Nat.add_mod b delta size
  rw [ha, hb, h]

/-! ### record length is 8-aligned and bounded -/

/-- Round a record length up to an 8-byte boundary. -/
def roundRecord8 (n : Nat) : Nat := ((n + 7) / 8) * 8

/-- A rounded record length is a multiple of 8. -/
theorem record_length_aligned (n : Nat) : roundRecord8 n % 8 = 0 := by
  unfold roundRecord8
  rw [Nat.mul_mod] <;> simp

/-- Rounding never shrinks the requested length. -/
theorem record_not_shrunk (n : Nat) : n ≤ roundRecord8 n := by
  unfold roundRecord8
  omega

/-- Rounding adds at most seven bytes. -/
theorem record_padding_under_8 (n : Nat) : roundRecord8 n < n + 8 := by
  unfold roundRecord8
  omega

/-! ### concrete locks -/

/-- A size-256 ring admits span 255 and rejects span 256. -/
theorem concrete_strict_boundary :
    admissionGranted 256 255 ∧ ¬ admissionGranted 256 256 := by
  unfold admissionGranted
  decide

/-- A concrete record length 13 rounds to 16. -/
theorem concrete_record_round : roundRecord8 13 = 16 := by decide

end BpftimeFormal.RingBufAdmission
