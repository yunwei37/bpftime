/-
  BpftimeFormal.GotoXGuard — UNBOUNDED theorems for the kernel gotox indirect
  jump containment (bpf-next fcd1857c: verifier.c check_indirect_jump +
  cfg.c visit_gotox_insn / sort_insn_array_uniq).

  Two structural facts the bounded gotox gate relies on, proved over arbitrary
  indices (no bounded enumeration — that lives in the Python gotox gate):

  Part A: after sort+uniq the jump-target array is monotone, so checking only
          the two endpoints (first >= subprog_start, last < subprog_end)
          contains EVERY target in the window. Proved from a monotone function
          model, not a concrete list, so it holds for any length.

  Part B: the indirect-edge accumulator is a monotone Nat partial sum with an
          explicit cap. Because Nat addition never wraps, once a partial sum
          reaches the cap every later partial sum is also over the cap — there
          is no wrap-around window that could evade the limit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.GotoXGuard

/-- Monotone (non-decreasing) index→value function: models the sorted array. -/
def Mono (a : Nat → Nat) : Prop := ∀ i j, i ≤ j → a i ≤ a j

/-- Strictly increasing: models the strictly-ascending de-duplicated array. -/
def StrictMono (a : Nat → Nat) : Prop := ∀ i j, i < j → a i < a j

theorem strict_mono_implies_mono (a : Nat → Nat) (h : StrictMono a) : Mono a := by
  intro i j hle
  by_cases heq : i = j
  · rw [heq]
    exact Nat.le_refl (a j)
  · have hlt : i < j := Nat.lt_of_le_of_ne hle heq
    exact Nat.le_of_lt (h i j hlt)

/-! ### Part A: endpoint window containment -/

/--
  If the target array is monotone, non-empty, its first target is at or after
  the window start `lo`, and its last target (index n-1) is before `hi`, then
  EVERY target with index i < n lies inside [lo, hi). This is why the kernel can
  check only the two endpoints after sort_insn_array_uniq.
-/
theorem endpoint_containment (a : Nat → Nat) (hm : Mono a)
    (n lo hi : Nat) (hn : 0 < n)
    (hfirst : lo ≤ a 0) (hlast : a (n - 1) < hi) :
    ∀ i, i < n → lo ≤ a i ∧ a i < hi := by
  intro i hi_i
  have h_from_start : a 0 ≤ a i := hm 0 i (Nat.zero_le i)
  have h_i_le_last : i ≤ n - 1 := by omega
  have h_to_last : a i ≤ a (n - 1) := hm i (n - 1) h_i_le_last
  constructor
  · exact Nat.le_trans hfirst h_from_start
  · exact Nat.lt_of_le_of_lt h_to_last hlast

/-- The lower-bound half alone: every contained target is ≥ lo. -/
theorem endpoint_lower_bound (a : Nat → Nat) (hm : Mono a)
    (n lo : Nat) (hfirst : lo ≤ a 0) :
    ∀ i, i < n → lo ≤ a i := by
  intro i _
  exact Nat.le_trans hfirst (hm 0 i (Nat.zero_le i))

/-- The upper-bound half alone: every target before index n is < hi. -/
theorem endpoint_upper_bound (a : Nat → Nat) (hm : Mono a)
    (n hi : Nat) (hn : 0 < n) (hlast : a (n - 1) < hi) :
    ∀ i, i < n → a i < hi := by
  intro i hi_i
  have h_i_le_last : i ≤ n - 1 := by omega
  exact Nat.lt_of_le_of_lt (hm i (n - 1) h_i_le_last) hlast

/-- A strictly monotone array has distinct values at distinct indices. -/
theorem strict_mono_distinct (a : Nat → Nat) (h : StrictMono a)
    (i j : Nat) (hne : i ≠ j) : a i ≠ a j := by
  by_cases hlt : i < j
  · have := h i j hlt
    omega
  · have hgt : j < i := by omega
    have := h j i hgt
    omega

/-! ### Part B: edge-count accumulation with a hard cap -/

/-- The kernel cap: BPF_MAX_GOTOX_EDGES == BPF_COMPLEXITY_LIMIT_INSNS. -/
def GOTOX_CAP : Nat := 1000000

/-- The cap is the documented one-million limit. -/
theorem cap_value : GOTOX_CAP = 1000000 := rfl

/-- Nat addition never wraps: a partial sum is at least its left operand. -/
theorem nat_add_no_wrap (x y : Nat) : x ≤ x + y := Nat.le_add_right x y

/-- Adding a non-negative edge count keeps the accumulator monotone. -/
theorem accumulator_monotone_step (s : Nat → Nat)
    (hstep : ∀ k, s (k + 1) = s k + 1) : Mono s := by
  have hgrow : ∀ i d, s i ≤ s (i + d) := by
    intro i d
    induction d with
    | zero => exact Nat.le_refl (s i)
    | succ d ih =>
      calc s i ≤ s (i + d) := ih
           _ ≤ s (i + d + 1) := by
             rw [hstep (i + d)]
             exact Nat.le_add_right (s (i + d)) 1
  intro i j hle
  let d := j - i
  have hjd : j = i + d := by omega
  rw [hjd]
  exact hgrow i d

/--
  Once a monotone partial sum reaches the cap, every later partial sum is also
  at or over the cap: there is no index that drops back below it. This is the
  no-evasion property — a fixed-width integer could wrap to a small value, but
  the modeled Nat accumulator (and the kernel's pre-store overflow check) cannot.
-/
theorem cap_crossing_is_permanent (s : Nat → Nat) (hm : Mono s)
    (k j : Nat) (hcap : GOTOX_CAP ≤ s k) (hj : k ≤ j) :
    GOTOX_CAP ≤ s j :=
  Nat.le_trans hcap (hm k j hj)

/-- Before the first cap crossing every partial sum is strictly under the cap. -/
theorem under_cap_before_crossing (s : Nat → Nat) (hm : Mono s)
    (k j : Nat) (hj : j ≤ k) (hunder : s k < GOTOX_CAP) :
    s j < GOTOX_CAP :=
  Nat.lt_of_le_of_lt (hm j k hj) hunder

/-- The cap is far below the 32-bit signed ceiling, leaving no overflow-adjacent
    escape window for a non-wrapping accumulation. -/
theorem cap_well_below_int_max : GOTOX_CAP < 2147483647 := by decide

end BpftimeFormal.GotoXGuard
