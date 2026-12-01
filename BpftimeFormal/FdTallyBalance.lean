/-
  BpftimeFormal.FdTallyBalance - the acquire/close pairing invariant behind the
  kernel-user map fd-lifecycle sweep.

  Source audit: results/fd-lifecycle-sweep-and-cbmc-guard-20261129.md (a sweep
  generalising the percpu dead-initializer defect across every libbpf
  fd-acquiring call, tracing acquire-to-close symmetry; it found concrete btf_fd
  and kernel_perf_fd leaks where an opened descriptor has no matching close).
  PerfEventFdOwnership models a single fd's owner state and PercpuInitFd the
  dead initializer, but neither states the cross-component counting invariant
  that no fd leaks: the number of closes must equal the number of acquires at
  teardown. We model the open/close tally as a Nat difference, prove equal
  counts balance, a strict shortfall leaves a positive unclosed count, and -
  crucially, under the well-formedness precondition closes <= opens (a program
  cannot close a descriptor it never opened; required because Nat subtraction
  saturates and would otherwise hide an over-close) - a zero tally implies
  opens = closes, with concrete decide locks. The per-component CBMC execution
  stays in the harness; no Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.FdTallyBalance

/-- Outstanding descriptors = acquires minus closes. -/
def fdTally (opens closes : Nat) : Nat := opens - closes

/-! ### balance and the unclosed-count direction -/

theorem equal_acquires_and_closes_balance (opens closes : Nat)
    (h : opens = closes) :
    fdTally opens closes = 0 := by
  rw [fdTally, h] <;> simp

theorem a_close_shortfall_leaves_positive_tally (opens closes : Nat)
    (h : closes < opens) :
    0 < fdTally opens closes := by
  simp [fdTally] <;> omega

/-- A zero tally means every acquired fd was closed, but only for a well-formed
    program that never over-closes (closes <= opens); Nat saturating subtraction
    would otherwise mask the distinction. -/
theorem zero_tally_implies_balance_under_wellformedness (opens closes : Nat)
    (hbound : closes ≤ opens) (h : fdTally opens closes = 0) :
    opens = closes := by
  have hle : opens ≤ closes := Nat.sub_eq_zero_iff_le.mp h
  exact Nat.le_antisymm hle hbound

theorem over_close_is_excluded_by_wellformedness (opens closes : Nat)
    (hbound : closes ≤ opens) :
    fdTally opens closes ≤ opens := by
  simp [fdTally] <;> omega

/-! ### n acquire/close pairs and concrete locks -/

theorem n_acquire_close_pairs_balance (n : Nat) :
    fdTally n n = 0 := by simp [fdTally]

theorem concrete_tally_locks :
    fdTally 3 3 = 0 ∧
    fdTally 3 2 = 1 ∧
    fdTally 1 0 = 1 := by decide

theorem concrete_zero_tally_is_balanced :
    fdTally 2 2 = 0 := by decide

end BpftimeFormal.FdTallyBalance
