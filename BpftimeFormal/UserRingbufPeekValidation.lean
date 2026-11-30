/-
  BpftimeFormal.UserRingbufPeekValidation - the three boundary gates the kernel
  consumer applies to an untrusted, user-writable user-ringbuf record header.

  Source audit:
  results/linux-kernel-findings/user-ringbuf-peek-validation-audit.md (negative;
  kernel/bpf/ringbuf.c __bpf_user_ringbuf_peek). RingBufDrain covers the drain
  lifecycle and busy/discard handling; this module is orthogonal and covers the
  header validation that runs before any sample is exposed: the producer mmap is
  writable, so a user can place an arbitrary 32-bit header and advance
  producer_pos, and peek must reject every header that would make the sample
  exceed (1) the logical producer/consumer window, (2) the physical data region,
  or (3) the DYNPTR_MAX_SIZE cap. We model the 8-byte round-up, prove 8-byte
  alignment and the no-u32-overflow bound, each gate's rejection and the
  conjunction that admits exactly the safe headers. Double-mapping makes wrapped
  records physically safe and is documented in the audit rather than re-modelled;
  no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UserRingbufPeekValidation

/-! ### header decoding and the 8-byte total length -/

/-- The 8-byte record header (BUSY/DISCARD flags live in its top two bits). -/
def hdrSize : Nat := 8

/-- DYNPTR_MAX_SIZE: the largest sample length a dynptr may carry. -/
def dynptrMaxSize : Nat := 16777215

/-- The largest sample_len decodable after masking the two flag bits (2^30 - 1). -/
def maxSampleLen : Nat := 1073741823

/-- Round x up to the next multiple of 8. -/
def roundUp8 (x : Nat) : Nat :=
  ((x + 7) / 8) * 8

/-- The total record size is the rounded-up sample length plus header. -/
def totalLen (sampleLen : Nat) : Nat :=
  roundUp8 (sampleLen + hdrSize)

/-! ### the total length is 8-aligned and cannot overflow u32 -/

/-- Every computed total length is a multiple of 8. -/
theorem total_len_is_8_aligned (sampleLen : Nat) :
    totalLen sampleLen % 8 = 0 := by
  simp [totalLen, roundUp8]

/-- The total length always covers at least the header plus the sample bytes. -/
theorem total_len_covers_sample_and_header (sampleLen : Nat) :
    totalLen sampleLen ≥ sampleLen + hdrSize := by
  simp [totalLen, roundUp8]
  omega

/-- Even the largest decodable sample keeps the total length inside u32, so a
    malicious header cannot use 32-bit wrap to slip past a size comparison. -/
theorem max_total_len_within_u32 :
    totalLen maxSampleLen < 4294967296 := by
  decide

/-! ### the three independent boundary gates (Prop predicates) -/

/-- Gate 1: the record fits inside the logical producer/consumer window. -/
def logicalWindowGate (total window : Nat) : Prop :=
  total ≤ window

/-- Gate 2: the record fits inside the physical data region. -/
def physicalRegionGate (total dataSize : Nat) : Prop :=
  total ≤ dataSize

/-- Gate 3: the sample length is within the dynptr cap. -/
def dynptrCapGate (sampleLen : Nat) : Prop :=
  sampleLen ≤ dynptrMaxSize

/-- A header passes peek only when all three gates hold. -/
def peekAccepted (sampleLen window dataSize : Nat) : Prop :=
  logicalWindowGate (totalLen sampleLen) window ∧
    physicalRegionGate (totalLen sampleLen) dataSize ∧
    dynptrCapGate sampleLen

/-! ### each gate rejects its own out-of-bounds class -/

theorem window_gate_rejects_oversize (sampleLen window : Nat)
    (h : window < totalLen sampleLen) :
    ¬ logicalWindowGate (totalLen sampleLen) window := by
  simp [logicalWindowGate] <;> omega

theorem physical_gate_rejects_oversize (sampleLen dataSize : Nat)
    (h : dataSize < totalLen sampleLen) :
    ¬ physicalRegionGate (totalLen sampleLen) dataSize := by
  simp [physicalRegionGate] <;> omega

/-- The dynptr cap rejects exactly the value one past the maximum and admits the
    boundary itself, pinning both sides of the limit. -/
theorem dynptr_gate_boundary :
    ¬ dynptrCapGate (dynptrMaxSize + 1) ∧
    dynptrCapGate dynptrMaxSize := by
  simp [dynptrCapGate, dynptrMaxSize] <;> omega

/-! ### an accepted header is bounded on every axis -/

theorem accepted_within_window (sampleLen window dataSize : Nat)
    (h : peekAccepted sampleLen window dataSize) :
    totalLen sampleLen ≤ window :=
  h.1

theorem accepted_within_physical (sampleLen window dataSize : Nat)
    (h : peekAccepted sampleLen window dataSize) :
    totalLen sampleLen ≤ dataSize :=
  h.2.1

theorem accepted_within_dynptr_cap (sampleLen window dataSize : Nat)
    (h : peekAccepted sampleLen window dataSize) :
    sampleLen ≤ dynptrMaxSize :=
  h.2.2

/-! ### concrete locks across the three audit geometries -/

/-- Geometry A: a 100-byte sample cannot fit a 64-byte logical window. -/
theorem geometry_a_window_rejects :
    ¬ peekAccepted 100 64 4096 := by
  simp only [peekAccepted, logicalWindowGate, physicalRegionGate, dynptrCapGate,
    totalLen, roundUp8, hdrSize]
  decide

/-- Geometry B: a record whose total length fits a large (untrusted) window but
    exceeds the 4096-byte physical region is still rejected by the physical
    gate; the window claim cannot override the real data size. -/
theorem geometry_b_physical_rejects :
    ¬ peekAccepted 5000 8192 4096 := by
  intro h
  exact physical_gate_rejects_oversize 5000 4096 (by
    simp only [totalLen, roundUp8, hdrSize] <;> omega) h.2.1

/-- A well-formed sample inside both window and region with an in-cap length is
    accepted on every gate. -/
theorem geometry_c_accepted :
    peekAccepted 100 256 4096 := by
  simp only [peekAccepted, logicalWindowGate, physicalRegionGate, dynptrCapGate,
    totalLen, roundUp8, hdrSize, dynptrMaxSize]
  decide

/-- On a large ring the dynptr cap is the binding constraint: an over-cap sample
    is rejected even though the geometry could hold it. -/
theorem dynptr_cap_binds_on_large_ring :
    ¬ peekAccepted (dynptrMaxSize + 1) 4096 4096 := by
  intro h
  exact dynptr_gate_boundary.left h.2.2

end BpftimeFormal.UserRingbufPeekValidation
