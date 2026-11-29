/-
  Lean-side AxiomAudit: print the axiom basis of every property.

  A `decide`/`bv_decide`-closed theorem, and the unbounded Nat proofs, should
  depend only on Lean's standard logical core and never on `sorryAx`. Run with
  `lake env lean` and inspect the output; the paired tools/axiom_audit.py
  enforces zero `sorry` tokens at the source level and fails on any gap.
-/

import BpftimeFormal.Properties
import BpftimeFormal.Stride
import BpftimeFormal.HashSlot
import BpftimeFormal.Mem
import BpftimeFormal.RingBuf
import BpftimeFormal.Fd
import BpftimeFormal.ShmRecover
import BpftimeFormal.Cmpxchg
import BpftimeFormal.AluUniv
import BpftimeFormal.ShmLease

open BpftimeFormal.Properties
open BpftimeFormal.Stride
open BpftimeFormal.HashSlot
open BpftimeFormal.Mem
open BpftimeFormal.RingBuf
open BpftimeFormal.Fd
open BpftimeFormal.ShmRecover
open BpftimeFormal.Cmpxchg
open BpftimeFormal.AluUniv
open BpftimeFormal.ShmLease

-- Bounded, decide-closed ALU properties.
#print axioms div64_by_zero_is_zero
#print axioms mod32_by_zero_is_zero
#print axioms alu32_clears_high_half
#print axioms lsh64_masked_mod_64
#print axioms rsh32_masked_mod_32
#print axioms arsh64_sign_extends
#print axioms rsh64_logical_vs_arithmetic

-- Unbounded stride theorems (quantified over all natural inputs).
#print axioms roundUp8_is_multiple_of_8
#print axioms roundUp8_ge
#print axioms roundUp8_mono
#print axioms kernel_windows_disjoint
#print axioms fixed_layout_equals_kernel

-- Unbounded hash slot-pool theorems (quantified over all call indices).
#print axioms slot_in_range
#print axioms slot_rotation_period
#print axioms slots_distinct_in_window
#print axioms single_buffer_always_slot_zero

-- Mem page-boundary bv_decide theorems (BitVec, SAT-closed, no sorry).
#print axioms probe_read_stays_in_page
#print axioms probe_read_no_overflow
#print axioms zero_length_rejected

-- Unbounded ringbuf admission theorems (quantified over all naturals).
#print axioms ringTotal_multiple_of_8
#print axioms ringTotal_ge_size_plus_header
#print axioms admitted_record_fits_tail
#print axioms prefiltered_record_fits_at_zero
#print axioms payload_check_does_not_guarantee_tail

-- Unbounded syscall-server fd lifecycle theorems.
#print axioms mock_and_kernel_fds_disjoint
#print axioms refcount_conservation
#print axioms equal_fd_always_rejected
#print axioms distinct_fd_never_guarded
#print axioms runFrom_balance
#print axioms live_count_nonneg
#print axioms sample_sequence_live_count
#print axioms close_on_empty_is_noop

-- Unbounded robust SHM mutex crash-recovery state machine.
#print axioms latch_is_monotonic
#print axioms recovering_mode_never_latches
#print axioms latched_mutex_never_acquired
#print axioms acquire_implies_unlatched
#print axioms trace_taint_test_two_subsequent_denials
#print axioms trace_recover_test_both_deaths_acquired
#print axioms nonrecovering_owner_death_latches
#print axioms recovering_survives_repeated_deaths

-- CMPXCHG atomic return-value contract (ordering half stays with herd7).
#print axioms cas_return_equals_linearization_value
#print axioms cas_swap_semantics
#print axioms buggy_returns_stale_value_under_concurrent_write
#print axioms buggy_equals_correct_without_intervening_write
#print axioms buggy_stale_iff_cell_changed

-- Universal ALU contracts (bv_decide over every register value).
#print axioms alu32_upper_half_cleared
#print axioms alu32_is_zero_extension
#print axioms div64_zero_returns_zero_universal
#print axioms mod64_zero_returns_zero_universal

-- Upstream #1028 SHM slot lease (modulo rotation + linear probe).
#print axioms probe_index_in_bounds
#print axioms lease_index_in_bounds
#print axioms empty_table_leases_nothing
#print axioms probe_failure_means_all_busy
#print axioms own_slot_first_when_in_range
#print axioms lease_hits_available_preferred_slot
#print axioms lease_failure_all_slots_busy
#print axioms release_rejects_out_of_range
