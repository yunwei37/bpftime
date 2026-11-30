/-
  BpftimeFormal.SmpProcessorFallback - the bpftime get_smp_processor_id safe
  fallback that turns a sched_getcpu() failure into CPU 0 instead of a negative
  index.

  Source audit:
  results/helper-host-safety-audit-probe-prandom-time-20261129.md (negative;
  bpftime_get_smp_processor_id maps a my_sched_getcpu() -1 failure to cpu 0).
  This is distinct from PercpuPtrBounds, which covers the kernel
  bpf_per_cpu_ptr explicit-cpu out-of-range NULL return: here the value comes
  from the scheduler id call itself, whose failure is a negative sentinel, and
  the helper must never hand a negative number to a per-cpu table index.

  We model the signed scheduler result and the resolve-to-Nat mapping, prove the
  failure sentinel maps to 0, a successful non-negative id is preserved exactly,
  the resolved CPU is always a non-negative Nat (so it can never be a negative
  table index), and a successful id below the CPU count stays in range. The
  monotonic-clock and PRNG contracts from the same audit live in
  KtimeMonotonic and PrandomState respectively; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SmpProcessorFallback

/-! ### the signed scheduler result and its Nat resolution -/

/-- Resolve a sched_getcpu result: the -1 failure sentinel (or any negative value)
    falls back to CPU 0; a non-negative id is converted to its Nat value. -/
def resolveCpu (raw : Int) : Nat :=
  if raw < 0 then 0 else raw.toNat

/-! ### the failure sentinel is neutralized to CPU 0 -/

/-- The documented -1 failure maps to the safe fallback CPU 0, never -1. -/
theorem failure_sentinel_maps_to_zero :
    resolveCpu (-1) = 0 := by
  simp [resolveCpu]

/-- Every negative scheduler result, not just -1, is treated as failure and
    clamped to 0, so no negative sentinel reaches the index arithmetic. -/
theorem any_negative_resolves_to_zero (raw : Int) (h : raw < 0) :
    resolveCpu raw = 0 := by
  simp [resolveCpu, h]

/-! ### a successful id is preserved, not remapped -/

/-- A non-negative scheduler id round-trips to the same Nat CPU number. -/
theorem success_id_preserved (c : Nat) :
    resolveCpu (c : Int) = c := by
  have hn : ¬ ((c : Int) < 0) := by omega
  simp [resolveCpu, hn]

/-- CPU 0 from a successful call is indistinguishable from the fallback value,
    which is sound because 0 is itself a valid CPU index. -/
theorem zero_is_a_valid_resolution :
    resolveCpu (0 : Int) = 0 := by
  simp [resolveCpu]

/-! ### the resolved index is always non-negative -/

/-- The resolution always yields a Nat, hence a non-negative table index: the
    negative-sentinel class can never propagate. -/
theorem resolved_cpu_is_non_negative (raw : Int) :
    0 ≤ resolveCpu raw := by
  omega

/-! ### in-range success stays within the possible-CPU bound -/

/-- A successful scheduler id below the number of possible CPUs resolves to an
    in-range per-cpu index; the fallback 0 is likewise in range whenever at least
    one CPU exists. -/
theorem successful_id_stays_in_range (raw : Int) (nrCpus : Nat)
    (hnonneg : 0 ≤ raw) (hbound : raw.toNat < nrCpus) :
    resolveCpu raw < nrCpus := by
  have hn : ¬ (raw < 0) := by omega
  simp [resolveCpu, hn, hbound]

/-- The fallback CPU 0 is in range on any machine that has at least one CPU. -/
theorem fallback_zero_in_range (nrCpus : Nat) (hpos : 0 < nrCpus) :
    resolveCpu (-1) < nrCpus := by
  simp [resolveCpu, hpos]

/-! ### contrast with the explicit-cpu NULL path -/

/-- The two safety mechanisms address different sources: this resolver handles
    a scheduler-call failure sentinel, whereas the per-cpu pointer helper rejects
    an explicitly supplied out-of-range cpu with NULL. Both guarantee the value
    used to index the per-cpu table is valid, but neither substitutes for the
    other. -/
inductive CpuSafetySource where
  | schedulerFallback : CpuSafetySource
  | explicitNullCheck : CpuSafetySource
deriving DecidableEq

theorem two_distinct_sources :
    CpuSafetySource.schedulerFallback ≠ CpuSafetySource.explicitNullCheck := by
  decide

/-! ### concrete locks -/

theorem concrete_resolution_table :
    resolveCpu (-1) = 0 ∧
    resolveCpu (0 : Int) = 0 ∧
    resolveCpu (3 : Int) = 3 ∧
    resolveCpu (-7 : Int) = 0 := by
  decide

end BpftimeFormal.SmpProcessorFallback
