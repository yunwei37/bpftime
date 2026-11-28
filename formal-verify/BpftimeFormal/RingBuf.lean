/-
  BpftimeFormal.RingBuf — UNBOUNDED theorems for the ringbuf reserve()
  admission contract (unbounded counterpart of the bounded CBMC ringbuf model).

  A record of payload `size` occupies
      total size = roundUp8 (size + HDR_SZ),  HDR_SZ = 8
  bytes. With ring capacity `ring` and current write `offset`, the free tail is
  `ring - offset`. Correct admission accepts exactly when `total ≤ free_tail`,
  and a global prefilter `total ≤ ring` guarantees that a wrapping record,
  reset to position 0, still fits. All theorems are quantified over arbitrary
  natural numbers, not a finite domain.
-/

import BpftimeFormal.Stride

namespace BpftimeFormal.RingBuf
open BpftimeFormal.Stride

def hdrSz : Nat := 8

/-- Total on-ring footprint: header plus 8-byte-aligned payload. -/
def ringTotal (size : Nat) : Nat := roundUp8 (size + hdrSz)

/-- The footprint is always a multiple of 8. -/
theorem ringTotal_multiple_of_8 (size : Nat) : ringTotal size % 8 = 0 :=
  roundUp8_is_multiple_of_8 (size + hdrSz)

/-- The footprint covers at least the payload plus its header. -/
theorem ringTotal_ge_size_plus_header (size : Nat) :
    size + hdrSz ≤ ringTotal size :=
  roundUp8_ge (size + hdrSz)

/--
  A1 tail safety (unbounded): whenever the aligned record fits the free tail,
  placing it at the current offset never runs past the end of the ring.
-/
theorem admitted_record_fits_tail (ring offset size : Nat)
    (hoff : offset ≤ ring)
    (haccept : ringTotal size ≤ ring - offset) :
    offset + ringTotal size ≤ ring := by
  have hsub : ring = offset + (ring - offset) := by omega
  rw [hsub]
  exact Nat.add_le_add_left haccept offset

/--
  A2 wrap prefilter (unbounded): a record no larger than the whole ring fits
  when the cursor wraps and resets to position 0.
-/
theorem prefiltered_record_fits_at_zero (ring size : Nat)
    (hprefilter : ringTotal size ≤ ring) :
    0 + ringTotal size ≤ ring := by
  simpa using hprefilter

/--
  The single-buffer-style payload-only check is unsound (the BUGGY variant):
  `size ≤ free_tail` does NOT imply the aligned total fits. A concrete witness
  mirrors the CBMC counterexample — free tail 519 admits payload 508, but the
  520-byte footprint overruns. This is a universal statement that the naive
  implication fails, exhibited by an explicit counterexample.
-/
theorem payload_check_does_not_guarantee_tail :
    ¬ ∀ (ring offset size : Nat),
        offset ≤ ring →
        size ≤ ring - offset →
        ringTotal size ≤ ring - offset := by
  intro h
  -- ring = 2048, offset = 1529 -> free tail = 519; size = 508; total = 520.
  have := h 2048 1529 508 (by decide) (by decide)
  simp [ringTotal, hdrSz, roundUp8] at this
  <;> decide

end BpftimeFormal.RingBuf
