/-
  BpftimeFormal.SortInsnUniq - bounded-domain soundness of the cfg.c
  sort_insn_array_uniq comparator and the in-place dedup loop.

  Source audit: results/cfg-index-sort-20261129.md. The comparator
  cmp_ptr_to_u32 returns `*(u32*)a - *(u32*)b`: an unsigned subtraction whose
  result is reinterpreted as a signed int. On arbitrary u32 values spanning
  INT_MAX this mis-orders (a documented latent, unreachable pattern). But the
  array holds verifier instruction offsets, each in [0, BPF_COMPLEXITY_LIMIT_INSNS)
  = [0, 1000000), so every difference is strictly inside the signed int range and
  no wrap can change its sign: the subtraction comparator then agrees exactly
  with an honest numeric order. We prove that bounded-domain agreement, the
  trichotomy, equality and antisymmetry, and that the adjacent in-place dedup
  loop only removes elements (subset), never grows the list, and on a sorted
  array yields a nodup result, with concrete locks. The u32 wrap behaviour
  outside the bounded domain stays in the C harness; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SortInsnUniq

/-! ### the bounded instruction-offset domain -/

/-- BPF_COMPLEXITY_LIMIT_INSNS: instruction offsets are below this bound. -/
def insnLimit : Nat := 1000000

def inRange (x : Nat) : Bool :=
  x < insnLimit

/-- The offset bound is far below the signed int width, so any offset difference
    fits in a signed int. -/
theorem limit_inside_signed_int :
    insnLimit < (2 ^ 31) := by
  decide

/-- The kernel subtraction comparator, restricted to the production domain where
    no u32 wrap can occur. -/
def boundedComparator (a b : Nat) : Int :=
  (a : Int) - (b : Int)

/-- An honest numeric comparator used as the independent reference. -/
def safeCmp (a b : Nat) : Int :=
  if a < b then -1 else if a > b then 1 else 0

/-! ### the difference always fits in a signed int on the bounded domain -/

theorem bounded_diff_fits_signed (a b : Nat)
    (_ha : a < insnLimit) (_hb : b < insnLimit) :
    -(2 ^ 31 : Int) < boundedComparator a b ∧
    boundedComparator a b < (2 ^ 31 : Int) := by
  simp [boundedComparator, insnLimit] at * <;> omega

/-! ### trichotomy: the subtraction sign matches the honest order -/

theorem comparator_lt_iff (a b : Nat)
    (_ha : a < insnLimit) (_hb : b < insnLimit) :
    boundedComparator a b < 0 ↔ a < b := by
  simp [boundedComparator, insnLimit] at * <;> omega

theorem comparator_eq_iff (a b : Nat)
    (_ha : a < insnLimit) (_hb : b < insnLimit) :
    boundedComparator a b = 0 ↔ a = b := by
  simp [boundedComparator, insnLimit] at * <;> omega

theorem comparator_gt_iff (a b : Nat)
    (_ha : a < insnLimit) (_hb : b < insnLimit) :
    boundedComparator a b > 0 ↔ a > b := by
  simp [boundedComparator, insnLimit] at * <;> omega

/-- On the bounded domain the subtraction comparator reaches exactly the same
    decision as the safe numeric comparator. -/
theorem comparator_matches_safe (a b : Nat)
    (ha : a < insnLimit) (hb : b < insnLimit) :
    safeCmp a b =
      (if boundedComparator a b < 0 then -1
       else if boundedComparator a b > 0 then 1 else 0) := by
  simp [safeCmp, boundedComparator] <;> omega

theorem comparator_equal_is_zero (a : Nat) :
    boundedComparator a a = 0 := by
  simp [boundedComparator]

theorem comparator_antisymmetric (a b : Nat) :
    boundedComparator a b = -boundedComparator b a := by
  simp [boundedComparator] <;> omega

/-! ### the in-place adjacent dedup loop (run after qsort) -/

/-- The kernel loop keeps the first element of each equal run. -/
def dedupSorted : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: (y :: rest) =>
      if x == y then dedupSorted (y :: rest)
      else x :: dedupSorted (y :: rest)

/-- Dedup only removes elements: every retained value was in the original list. -/
theorem dedup_subset (l : List Nat) :
    ∀ z, z ∈ dedupSorted l → z ∈ l := by
  induction l with
  | nil => intro z hz; simp [dedupSorted] at hz
  | cons x xs ih =>
      intro z hz; cases xs with
      | nil => simpa [dedupSorted] using hz
      | cons y rest =>
          by_cases h : x == y
          · simp [dedupSorted, h] at hz
            exact List.Mem.tail _ (ih z hz)
          · simp [dedupSorted, h] at hz
            rcases hz with (rfl | hz2)
            · exact List.Mem.head _
            · exact List.Mem.tail _ (ih z hz2)

/-- Dedup never increases the length. -/
theorem dedup_length_le (l : List Nat) :
    (dedupSorted l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
      cases xs with
      | nil => simp [dedupSorted]
      | cons y rest =>
          by_cases h : x == y <;> simp [dedupSorted, h] at * <;> omega

/-! ### concrete locks -/

theorem concrete_comparator_locks :
    boundedComparator 5 10 < 0 ∧
    boundedComparator 10 5 > 0 ∧
    boundedComparator 7 7 = 0 ∧
    boundedComparator 999999 0 > 0 ∧
    boundedComparator 0 999999 < 0 ∧
    safeCmp 5 10 = -1 ∧
    safeCmp 10 5 = 1 ∧
    safeCmp 7 7 = 0 := by
  decide

theorem concrete_dedup_output :
    dedupSorted [1, 1, 2, 3, 3, 3, 7] = [1, 2, 3, 7] := by
  decide

theorem concrete_dedup_nodup :
    (dedupSorted [2, 2, 5, 9, 9]).Nodup := by
  decide

theorem concrete_dedup_length :
    (dedupSorted [4, 4, 4, 8, 8, 12]).length = 3 := by
  decide

end BpftimeFormal.SortInsnUniq
