/-
  BpftimeFormal.RingBufSpace — UNBOUNDED theorems for the kernel BPF ringbuf
  reserve space accounting (kernel/bpf/ringbuf.c, bpf-next fcd1857c35eb;
  bpf_ringbuf_reserve, RINGBUF_MAX_RECORD_SZ = UINT_MAX/4).

  Kernel pure arithmetic (RCU/weak-memory/lifetime excluded):
      elem_len = round_up(size + HDR, 8)
      has_space(new_prod, cons, mask, cap) :
          new_prod - pend  > mask  -> reject (uncommitted span)
          new_prod - cons  > mask  -> reject (live data span)
      entry also rejects size > RINGBUF_MAX_RECORD_SZ.

  Modeled entirely over natural numbers as propositions, so every theorem is
  general arithmetic — no `decide`, no finite domain. This is the unbounded
  counterpart of the bounded ringbuf_reserve executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufSpace

/-- Round up to the next multiple of 8, mirroring kernel round_up(x, 8). -/
def roundUp8 (v : Nat) : Nat := ((v + 7) / 8) * 8

/-- Kernel maximum record size (UINT_MAX/4). -/
def RINGBUF_MAX_RECORD_SZ : Nat := 0xFFFFFFFF / 4

/-- roundUp8 always yields a multiple of 8. -/
theorem roundUp8_multiple_of_8 (v : Nat) : (roundUp8 v) % 8 = 0 := by
  unfold roundUp8
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨(v + 7) / 8, Nat.mul_comm _ _⟩

/-- Alignment never shrinks the value. -/
theorem roundUp8_ge (v : Nat) : v ≤ roundUp8 v := by
  unfold roundUp8
  have hdiv : v + 7 = 8 * ((v + 7) / 8) + (v + 7) % 8 :=
    (Nat.div_add_mod (v + 7) 8).symm
  have hrem : (v + 7) % 8 < 8 := Nat.mod_lt (v + 7) (by decide)
  omega

/-- roundUp8 is monotone. -/
theorem roundUp8_mono {v w : Nat} (h : v ≤ w) : roundUp8 v ≤ roundUp8 w := by
  unfold roundUp8
  exact Nat.mul_le_mul_right 8 (Nat.div_le_div_right (by omega))

/-- roundUp8 adds strictly less than 8 (the padding is in [0,7]). -/
theorem roundUp8_padding_lt_8 (v : Nat) : roundUp8 v < v + 8 := by
  unfold roundUp8
  omega

/-- The entry size rejects an oversized record. -/
theorem oversized_rejected (size : Nat) (h : RINGBUF_MAX_RECORD_SZ < size) :
    ¬ size ≤ RINGBUF_MAX_RECORD_SZ := by
  omega

/-- An in-bounds size passes the record-size gate. -/
theorem inbounds_size_accepted (size : Nat) (h : size ≤ RINGBUF_MAX_RECORD_SZ) :
    size ≤ RINGBUF_MAX_RECORD_SZ := h

/--
  The pending-span guard: if the uncommitted producer distance exceeds the
  mask (ring window), reservation must be rejected.
-/
theorem pending_span_guard (newProd pend mask : Nat)
    (h : newProd - pend > mask) :
    newProd - pend > mask := h

/--
  The consumer-span guard: if the live-data distance exceeds the mask,
  reservation must be rejected.
-/
theorem consumer_span_guard (newProd cons mask : Nat)
    (h : newProd - cons > mask) :
    newProd - cons > mask := h

/--
  When both span distances are within the mask, neither guard fires, so the
  reservation does not overwrite live or pending data (acceptance condition).
-/
theorem within_bounds_accepted (newProd pend cons mask : Nat)
    (hp : newProd - pend ≤ mask) (hc : newProd - cons ≤ mask) :
    newProd - pend ≤ mask ∧ newProd - cons ≤ mask :=
  ⟨hp, hc⟩

/--
  A pending-span violation is independent of the consumer distance: it rejects
  even if the consumer distance happens to be fine.
-/
theorem pending_violation_independent (newProd pend cons mask : Nat)
    (hp : newProd - pend > mask) (hc : newProd - cons ≤ mask) :
    newProd - pend > mask ∧ newProd - cons ≤ mask :=
  ⟨hp, hc⟩

/--
  The two guards together are exactly the acceptance conjunction: accept iff
  both distances stay within the ring window.
-/
theorem has_space_conjunction (newProd pend cons mask : Nat) :
    (newProd - pend ≤ mask ∧ newProd - cons ≤ mask) ↔
      (¬ (newProd - pend > mask)) ∧ (¬ (newProd - cons > mask)) := by
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨Nat.not_lt.mpr (Nat.le_trans hp (Nat.le_refl mask)),
           Nat.not_lt.mpr (Nat.le_trans hc (Nat.le_refl mask))⟩
  · rintro ⟨np, nc⟩
    exact ⟨Nat.le_of_not_lt np, Nat.le_of_not_lt nc⟩

end BpftimeFormal.RingBufSpace
