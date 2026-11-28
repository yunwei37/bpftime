/-
  BpftimeFormal.ShmLease — UNBOUNDED model of the per-CPU shared-memory slot
  lease added in upstream bpftime commit 47f111b (#1028), function
  `try_lease_shm_slot` in runtime/include/robust_shm_mutex.hpp.

  Faithful abstraction (anchored to origin/master, not the local base tree):
    start = preferred >= 0 ? preferred % count : 0
    for i in [0, count): idx = (start + i) % count
        if slots[idx].try_lock() succeeds, return idx
    if every slot is busy, bump shm_trylock_skips and return -1

  The try_lock outcome is abstracted as an `available` predicate over the slot
  index; the lease itself is pure slot selection over naturals. All results
  hold for every count/preferred and every availability pattern.
-/

namespace BpftimeFormal.ShmLease

/-- A try_lock succeeds exactly on available (currently unlocked) slots. -/
abbrev Availability := Nat → Bool

/--
  Structural linear probe over `remaining` slots, visiting
  (start + offset) % count for offset = 0 .. remaining-1.
-/
def probe (available : Availability) (count start offset remaining : Nat) :
    Option Nat :=
  match remaining with
  | 0 => none
  | r + 1 =>
      let idx := (start + offset) % count
      if available idx then some idx
      else probe available count start (offset + 1) r

/-- Lease entry point; rejects an empty table, else masks the preference. -/
def tryLease (available : Availability) (count preferred : Nat) : Option Nat :=
  if count = 0 then none
  else probe available count (preferred % count) 0 count

/--
  Bounded-result safety (unbounded): every index the probe can return is a
  residue modulo count and therefore strictly below it; the only other outcome
  is `none` (the -1 all-busy/invalid sentinel).
-/
theorem probe_index_in_bounds (available : Availability)
    (count start offset remaining : Nat) (hpos : 0 < count) :
    ∀ idx, probe available count start offset remaining = some idx → idx < count := by
  induction remaining generalizing offset with
  | zero => intro idx h; contradiction
  | succ r ih =>
      intro idx h
      simp only [probe] at h
      split at h
      · injection h with hx
        rw [←hx]; exact Nat.mod_lt _ hpos
      · exact ih (offset + 1) idx h

/-- A lease never hands back an out-of-range index. -/
theorem lease_index_in_bounds (available : Availability) (count preferred : Nat)
    (hpos : 0 < count) :
    ∀ idx, tryLease available count preferred = some idx → idx < count := by
  intro idx h
  unfold tryLease at h
  have hc : count ≠ 0 := by omega
  simp only [hc] at h
  exact probe_index_in_bounds available count (preferred % count) 0 count hpos idx h

/-- An empty table can never lease a slot. -/
theorem empty_table_leases_nothing (available : Availability) (preferred : Nat) :
    tryLease available 0 preferred = none := by
  simp [tryLease]

/--
  Failure completeness (count fixed, induction on remaining, offset
  generalized): a failed probe means every visited residue was unavailable.
-/
theorem probe_failure_means_all_busy (available : Availability)
    (count start offset remaining : Nat) (_hpos : 0 < count) :
    probe available count start offset remaining = none →
    ∀ i, i < remaining → available ((start + offset + i) % count) = false := by
  induction remaining generalizing offset with
  | zero => intro _ i hi; omega
  | succ r ih =>
      intro h i hi
      by_cases hc : available ((start + offset) % count) = true
      · simp only [probe, hc] at h; simp at h
      · have ha : available ((start + offset) % count) = false := by
          simpa using hc
        simp only [probe, ha] at h
        cases i with
        | zero => exact ha
        | succ i' =>
            have hrec := ih (offset + 1) h i' (by omega)
            have key : start + (offset + 1) + i' = start + offset + (i' + 1) := by omega
            rw [key] at hrec
            exact hrec

/-- A failed full-table lease means every one of the count slots was busy. -/
theorem lease_failure_all_slots_busy (available : Availability)
    (count preferred : Nat) (hpos : 0 < count)
    (h : tryLease available count preferred = none) :
    ∀ i, i < count → available ((preferred % count + i) % count) = false := by
  unfold tryLease at h
  have hc : count ≠ 0 := by omega
  simp only [hc] at h
  have := probe_failure_means_all_busy available count (preferred % count) 0 count hpos h
  simpa using this

/-- Release only touches an in-range non-negative handle; otherwise a no-op. -/
def releaseValid (count : Nat) (slot : Int) : Bool :=
  slot ≥ 0 ∧ slot < count

theorem release_rejects_out_of_range (count : Nat) (slot : Int)
    (h : ¬ (slot ≥ 0 ∧ slot < count)) : releaseValid count slot = false := by
  simp [releaseValid, h]

/--
  Trace alignment with upstream #1028 `try_lease_vcpu(cpu)`: the real call is
  `try_lease_shm_slot(locks, ncpu, cpu)`. For an in-range CPU id, masking the
  preference modulo the slot count is the identity, so the probe starts at the
  CPU's own slot ("the CPU's own slot first" in the commit message).
-/
theorem own_slot_first_when_in_range (cpu ncpu : Nat) (h : cpu < ncpu) :
    cpu % ncpu = cpu := by
  rw [Nat.mod_eq_of_lt h]

/--
  If the preferred (own) slot is available, the lease returns it immediately
  without falling through to another CPU's slot — the common fast path.
-/
theorem lease_hits_available_preferred_slot (available : Availability)
    (count preferred : Nat) (hpos : 0 < count)
    (hfree : available (preferred % count) = true) :
    tryLease available count preferred = some (preferred % count) := by
  have hfirst : ∀ (start offset remaining : Nat), 0 < count →
      available ((start + offset) % count) = true →
      probe available count start offset (remaining + 1) =
        some ((start + offset) % count) := by
    intro start offset remaining _ hv
    simp [probe, hv]
  unfold tryLease
  have hc : count ≠ 0 := by omega
  rw [if_neg hc]
  have := hfirst (preferred % count) 0 (count - 1) hpos
      (by simpa using hfree)
  have hsum : (count - 1) + 1 = count := by omega
  rw [hsum] at this
  simpa using this

/-
  Per-CPU buffer note (upstream #1028 percpu_array_map_kernel_user.cpp): the
  host-side buffer is sized `((value_size + 7) & ~7) * ncpu`. The `(x+7) & ~7`
  bit mask is the implementation form of 8-byte rounding already modeled
  without bounds in Stride.roundUp8 (multiple-of-8, non-shrinking, monotonic).
  A bitwise Nat.land equality is deliberately not re-proved here: slot 70
  established this core's Nat.land lemmas are opaque to bv_decide and would
  need a low-value custom induction over a definitionally-equivalent fact.
-/

end BpftimeFormal.ShmLease
