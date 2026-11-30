/-
  BpftimeFormal.ProbeReadContract — UNBOUNDED length/bound theorems for the
  bpf_probe_read* helper family (bpftime runtime/src/bpf_helper.cpp,
  bpftime_probe_read / bpf_probe_read_str / probe_read_memory).

  The string variant forces a NUL at index bufsz-1, so it copies at most
  bufsz-1 source bytes; bufsz=0 returns 0 without touching the source. The
  plain variant copies min(source, requested). The signed negative-size
  rejection and the EFAULT full-buffer zeroing are behavioural contracts
  covered by the bounded probe_read gate (real unit tests, no mock); here the
  pure-Nat truncation / NUL-room / bound arithmetic that those rely on is
  proved for arbitrary lengths.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ProbeReadContract

/-- Pointwise monotonicity of min over Nat. -/
theorem min_mono (a b c d : Nat) (hac : a ≤ c) (hbd : b ≤ d) :
    min a b ≤ min c d := by
  by_cases hcd : c ≤ d
  · rw [Nat.min_eq_left hcd]
    exact Nat.le_trans (Nat.min_le_left a b) hac
  · have hdc : d < c := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hdc)]
    exact Nat.le_trans (Nat.min_le_right a b) hbd

/-- Number of source bytes the string helper copies: none when the buffer has
  no capacity, otherwise the smaller of the source length and bufsz-1 (the
  last byte is reserved for the forced NUL).
-/
def strCopyLen (srcLen bufsz : Nat) : Nat :=
  if bufsz = 0 then 0 else min srcLen (bufsz - 1)

/-- A zero-sized buffer copies nothing and never reads the source. -/
theorem zero_bufsz_no_copy (srcLen : Nat) : strCopyLen srcLen 0 = 0 := by
  unfold strCopyLen
  rw [if_pos rfl]

/-- For a non-empty buffer the copied count leaves room for the trailing NUL. -/
theorem copy_leaves_nul_room (srcLen bufsz : Nat) (hpos : 0 < bufsz) :
    strCopyLen srcLen bufsz < bufsz := by
  unfold strCopyLen
  rw [if_neg (Nat.ne_of_gt hpos)]
  have hmin : min srcLen (bufsz - 1) ≤ bufsz - 1 := Nat.min_le_right _ _
  omega

/-- The string helper never copies more bytes than the source holds. -/
theorem str_copy_not_more_than_source (srcLen bufsz : Nat) :
    strCopyLen srcLen bufsz ≤ srcLen := by
  unfold strCopyLen
  by_cases hz : bufsz = 0
  · rw [if_pos hz]
    exact Nat.zero_le srcLen
  · rw [if_neg hz]
    exact Nat.min_le_left _ _

/-- For a non-empty buffer the copied count is at most bufsz-1. -/
theorem str_copy_within_buf_minus_one (srcLen bufsz : Nat) (hpos : 0 < bufsz) :
    strCopyLen srcLen bufsz ≤ bufsz - 1 := by
  unfold strCopyLen
  rw [if_neg (Nat.ne_of_gt hpos)]
  exact Nat.min_le_right _ _

/-- The forced NUL slot is always a valid in-buffer index for bufsz > 0. -/
theorem nul_slot_in_bounds (bufsz : Nat) (hpos : 0 < bufsz) : bufsz - 1 < bufsz := by omega

/-- Copy length is monotone in the source length (a longer source copies ≥). -/
theorem str_copy_monotone_src (s1 s2 bufsz : Nat) (h : s1 ≤ s2) :
    strCopyLen s1 bufsz ≤ strCopyLen s2 bufsz := by
  unfold strCopyLen
  by_cases hz : bufsz = 0
  · rw [if_pos hz, if_pos hz]
    exact Nat.zero_le _
  · rw [if_neg hz, if_neg hz]
    exact min_mono s1 (bufsz - 1) s2 (bufsz - 1) h (Nat.le_refl (bufsz - 1))

/-- A larger buffer never reduces the copied count. -/
theorem str_copy_monotone_buf (srcLen n1 n2 : Nat) (h : n1 ≤ n2) :
    strCopyLen srcLen n1 ≤ strCopyLen srcLen n2 := by
  unfold strCopyLen
  by_cases h1 : n1 = 0
  · rw [h1, if_pos rfl]
    exact Nat.zero_le _
  · have h2pos : 0 < n2 := by omega
    rw [if_neg h1, if_neg (Nat.ne_of_gt h2pos)]
    have hsub : n1 - 1 ≤ n2 - 1 := by omega
    exact min_mono srcLen (n1 - 1) srcLen (n2 - 1) (Nat.le_refl srcLen) hsub

/-- When the whole source fits before the NUL slot it is copied verbatim. -/
theorem short_source_copied_fully (srcLen bufsz : Nat) (hfit : srcLen + 1 < bufsz) :
    strCopyLen srcLen bufsz = srcLen := by
  unfold strCopyLen
  have hpos : 0 < bufsz := by omega
  rw [if_neg (Nat.ne_of_gt hpos)]
  have hle : srcLen ≤ bufsz - 1 := by omega
  rw [Nat.min_eq_left hle]

/-- When the source reaches the NUL slot the result is exactly bufsz-1 (truncation). -/
theorem long_source_truncated (srcLen bufsz : Nat) (hpos : 0 < bufsz)
    (hlong : bufsz - 1 ≤ srcLen) :
    strCopyLen srcLen bufsz = bufsz - 1 := by
  unfold strCopyLen
  rw [if_neg (Nat.ne_of_gt hpos)]
  rw [Nat.min_eq_right hlong]

/-- Plain probe_read copies the smaller of available source and requested size. -/
def plainReadLen (srcLen size : Nat) : Nat := min srcLen size

/-- The plain read never exceeds the requested size. -/
theorem plain_read_le_size (srcLen size : Nat) :
    plainReadLen srcLen size ≤ size := Nat.min_le_right _ _

/-- The plain read never exceeds the available source. -/
theorem plain_read_le_source (srcLen size : Nat) :
    plainReadLen srcLen size ≤ srcLen := Nat.min_le_left _ _

/-- Plain read length is monotone in both arguments. -/
theorem plain_read_monotone (s1 s2 z1 z2 : Nat) (hs : s1 ≤ s2) (hz : z1 ≤ z2) :
    plainReadLen s1 z1 ≤ plainReadLen s2 z2 :=
  min_mono s1 z1 s2 z2 hs hz

/-- A request fully satisfied by the source returns the requested size. -/
theorem plain_read_exact_when_fits (srcLen size : Nat) (h : size ≤ srcLen) :
    plainReadLen srcLen size = size := Nat.min_eq_right h

end BpftimeFormal.ProbeReadContract
