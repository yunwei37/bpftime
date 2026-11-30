/-
  BpftimeFormal.KtimeMonotonic - the bpf_ktime_get_ns / *_coarse_ns /
  *_boot_ns monotonic-clock and nanosecond-accumulation contract.

  Source audit: results/helper-host-safety-audit-probe-prandom-time-20261129.md
  (negative). ktime_get_ns uses steady_clock (monotonic); the coarse/boot
  helpers use clock_gettime with a CLOCK_BOOTTIME -> CLOCK_MONOTONIC fallback
  and accumulate u64 nanoseconds (sec * 10^9 + nano) with no practical
  overflow. The BPF-visible contract is that successive timestamps never go
  backwards.

  We model a clock as a Nat-indexed monotone sample function and the
  seconds/nanoseconds combine, then prove ordered samples are non-decreasing
  over any interval, the combine reflects lexicographic order of normalized
  pairs, the BOOTTIME->MONOTONIC fallback still yields a well-formed
  timestamp, and the combined value stays inside u64 below the wrap horizon.
  The clock_gettime/steady_clock syscall behavior stays in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.KtimeMonotonic

/-! ### nanosecond accumulation -/

/-- Nanoseconds per second. -/
def nsPerSec : Nat := 1000000000

/-- Combine seconds and a sub-second nanosecond part into total nanoseconds. -/
def combineNs (sec nano : Nat) : Nat := sec * nsPerSec + nano

/-- A normalized sub-second part is strictly below one second in nanoseconds. -/
def normalized (nano : Nat) : Prop := nano < nsPerSec

/-- The nanosecond part of any well-formed timestamp is normalized. -/
theorem normalized_subsecond_bounded (nano : Nat) (h : normalized nano) :
    nano < nsPerSec := h

/-! ### the combine reflects lexicographic order -/

/-- Within the same second, a larger sub-second part gives a larger timestamp. -/
theorem same_second_order (sec n1 n2 : Nat) (h : n1 ≤ n2) :
    combineNs sec n1 ≤ combineNs sec n2 := by
  unfold combineNs
  omega

/-- A timestamp one second ahead dominates any normalized sub-second part of
    the earlier second. -/
theorem next_second_dominates (sec n1 n2 : Nat) (h2 : normalized n2) :
    combineNs sec n2 < combineNs (sec + 1) n1 := by
  unfold combineNs normalized nsPerSec at *
  omega

/-- Strict lexicographic order of normalized pairs is reflected strictly by the
    combined nanosecond value. -/
theorem combine_reflects_lex_order (s1 n1 s2 n2 : Nat)
    (_h1 : normalized n1) (_h2 : normalized n2)
    (hlt : s1 < s2) :
    combineNs s1 n1 < combineNs s2 n2 := by
  unfold combineNs normalized nsPerSec at *
  omega

/-! ### monotonic sample sequence -/

/-- A clock is monotone when every next sample is at least the previous one. -/
def MonotoneClock (t : Nat → Nat) : Prop :=
  ∀ n, t n ≤ t (n + 1)

/-- Adjacent-step monotonicity extends to any interval: for n ≤ m the earlier
    sample never exceeds the later one. Proved by induction on the upper bound. -/
theorem monotone_non_decreasing_over_interval (t : Nat → Nat)
    (hm : MonotoneClock t) (n m : Nat) (h : n ≤ m) :
    t n ≤ t m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]
    exact Nat.le_refl (t 0)
  | succ m ih =>
    by_cases hle : n ≤ m
    · exact Nat.le_trans (ih hle) (hm m)
    · have heq : n = m + 1 := by omega
      rw [heq]
      exact Nat.le_refl (t (m + 1))
/-- Over a fixed three-step window the steady-clock reads never decrease. -/
theorem fold_samples_are_monotone (t : Nat → Nat) (hm : MonotoneClock t)
    (n : Nat) : t n ≤ t (n + 3) :=
  monotone_non_decreasing_over_interval t hm n (n + 3) (by omega)

/-! ### BOOTTIME -> MONOTONIC fallback stays well-formed -/

/-- A clock source is either the primary BOOTTIME pair or the MONOTONIC
    fallback; both carry a normalized sub-second part. -/
inductive ClockSource where
  | primary (sec nano : Nat) (hn : normalized nano) : ClockSource
  | fallback (sec nano : Nat) (hn : normalized nano) : ClockSource

/-- The nanosecond part emitted by whichever source was selected. -/
def chosenNano (c : ClockSource) : Nat :=
  match c with
  | ClockSource.primary _ nano _ => nano
  | ClockSource.fallback _ nano _ => nano

/-- Whichever source is selected, the emitted nanosecond part is normalized:
    the fallback cannot produce a malformed timestamp. -/
theorem fallback_preserves_well_formedness (c : ClockSource) :
    normalized (chosenNano c) := by
  cases c with
  | primary _ _ hn => exact hn
  | fallback _ _ hn => exact hn

/-! ### u64 practical no-overflow bound -/

/-- 2^64, the u64 wrap boundary. -/
def u64Cap : Nat := 18446744073709551616

/-- For any seconds count at or below the realistic horizon and a normalized
    sub-second part, the combined timestamp stays below the u64 wrap point. -/
theorem combine_within_u64 (sec nano : Nat)
    (hsec : sec ≤ 18446744072) (hn : normalized nano) :
    combineNs sec nano < u64Cap := by
  unfold combineNs normalized nsPerSec u64Cap at *
  omega

/-! ### concrete decide locks -/

/-- One second plus 500 ns combines to 1000000500. -/
theorem concrete_combine : combineNs 1 500 = 1000000500 := by decide

/-- The boundary sub-second value 999999999 is still normalized. -/
theorem concrete_max_nano_normalized : normalized 999999999 := by
  unfold normalized nsPerSec
  decide

/-- A strictly larger pair (1,0) vs (0,999999999) orders correctly. -/
theorem concrete_lex_order :
    combineNs 0 999999999 < combineNs 1 0 := by decide

end BpftimeFormal.KtimeMonotonic
