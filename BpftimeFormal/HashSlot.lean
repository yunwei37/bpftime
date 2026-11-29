/-
  BpftimeFormal.HashSlot — UNBOUNDED theorems for the per-thread hash lookup
  slot pool (unbounded counterpart of the bounded CBMC/z3 hash models).

  The corrected design maps lookup call `k` to slot `k % n`, where `n` is the
  per-thread pool size (production n = 8). The old single-buffer design is the
  degenerate n = 1 case. The theorems below are quantified over arbitrary
  natural call indices, not a finite horizon, so they hold for every sequence.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.HashSlot

/-- Rotating-pool slot assignment: lookup k lands in slot k % n. -/
def slot (n k : Nat) : Nat := k % n

/-- Capacity: every slot index is strictly inside the pool (no out-of-range). -/
theorem slot_in_range (n k : Nat) (hn : 0 < n) : slot n k < n :=
  Nat.mod_lt k hn
theorem slot_rotation_period (n k : Nat) (_hn : 0 < n) :
    slot n (k + n) = slot n k := by
  unfold slot
  rw [Nat.add_mod, Nat.mod_self]
  <;> simp

/-- Helper: with r,d both below n and d positive, (r+d) mod n differs from r. -/
private theorem mod_add_ne {n r d : Nat}
    (hr : r < n) (hd0 : 0 < d) (hd : d < n) : (r + d) % n ≠ r := by
  by_cases h : r + d < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h2 : n ≤ r + d := by omega
    have h3 : r + d < 2 * n := by omega
    let y := r + d - n
    have hyn : y < n := by omega
    have h4 : r + d = n + y := by omega
    rw [h4, Nat.add_mod_left, Nat.mod_eq_of_lt hyn]
    intro heq
    have h5 : r + d = n + r := by rw [h4, heq]
    have h6 : r + d = r + n := by rwa [Nat.add_comm n r] at h5
    exact Nat.ne_of_lt hd (Nat.add_left_cancel h6)

/--
  Distinctness inside one pool-sized window (the core alias-safety property):
  for a pool of size n > 1, two distinct calls whose indices are fewer than n
  apart never receive the same slot, so all live pointers in that window are
  disjoint. Holds for every pair of natural indices.
-/
theorem slots_distinct_in_window (n : Nat) (hn1 : 1 < n)
    {i j : Nat} (hlt : i < j) (hwin : j - i < n) :
    slot n i ≠ slot n j := by
  unfold slot
  let d := j - i
  have hdpos : 0 < d := by omega
  have hdn : d < n := hwin
  have hj : j = i + d := by omega
  have hdm : d % n = d := Nat.mod_eq_of_lt hdn
  have hrn : i % n < n := Nat.mod_lt i (by omega)
  rw [hj, Nat.add_mod, hdm]
  exact (mod_add_ne hrn hdpos hdn).symm

/--
  The single-buffer defect (n = 1): the modulo collapses every call to slot 0,
  so any two calls alias. This is the unbounded statement of the bug that the
  bounded BUGGY CBMC variant exhibited on a concrete pair.
-/
theorem single_buffer_always_slot_zero (k : Nat) : slot 1 k = 0 := by
  unfold slot
  exact Nat.mod_one k

end BpftimeFormal.HashSlot
