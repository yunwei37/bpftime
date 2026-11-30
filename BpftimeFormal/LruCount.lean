/-
  BpftimeFormal.LruCount - the bpf-next bpf_lru_list count primitives
  (kernel/bpf/bpf_lru_list.c / .h bpf_lru_list_count_inc/dec and
  bpf_lru_list_inactive_low).

  Source audit + executable gate: results/lru-count-20261129.md (1251 checks,
  zero fails, two mutation controls). The count array has two slots,
  NR_BPF_LRU_LIST_COUNT = 2, for ACTIVE = 0 and INACTIVE = 1; inc/dec guard on
  `type < 2`, so the out-of-range types FREE = 2, LOCAL_FREE = 3 and
  LOCAL_PENDING = 4 are ignored (removing the guard is an OOB write at type
  2/4, caught at compile time in the mutation control). inactive_low is the
  unsigned comparison counts[INACTIVE] < counts[ACTIVE].

  The branching uses literal type indices (0 = ACTIVE, 1 = INACTIVE); the named
  enum constants below document the kernel header values and feed the concrete
  locks. We prove the OOB guard ignores out-of-range types, inc/dec touch only
  their own slot and are inverse under a non-negative count, inactive_low
  reflects the strict comparison, and the reversed-comparison mutation
  disagrees on a concrete pair. List rotation and shrink ordering stay in the
  full-kernel gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LruCount

/-! ### list type enum (kernel header values) -/

def activeType : Nat := 0
def inactiveType : Nat := 1
def freeType : Nat := 2
def localFreeType : Nat := 3
def localPendingType : Nat := 4
def nrLruListCount : Nat := 2

/-- Only ACTIVE and INACTIVE (type < 2) are counted. -/
def isCounted (type : Nat) : Prop := type < nrLruListCount

def activeOf (c : Nat × Nat) : Nat := c.1
def inactiveOf (c : Nat × Nat) : Nat := c.2

/-! ### increment / decrement with the literal type<2 OOB guard -/

/-- Increment slot 0 (ACTIVE) or slot 1 (INACTIVE); type >= 2 is untouched. -/
def countInc (type : Nat) (c : Nat × Nat) : Nat × Nat :=
  if type = 0 then (activeOf c + 1, inactiveOf c)
  else if type = 1 then (activeOf c, inactiveOf c + 1)
  else c

/-- Decrement slot 0 or slot 1 with the same type<2 guard. -/
def countDec (type : Nat) (c : Nat × Nat) : Nat × Nat :=
  if type = 0 then (activeOf c - 1, inactiveOf c)
  else if type = 1 then (activeOf c, inactiveOf c - 1)
  else c

/-! ### the guard ignores every out-of-range type (OOB protection) -/

/-- Any type >= 2 (FREE, LOCAL_FREE, LOCAL_PENDING) increment is a no-op. -/
theorem out_of_range_inc_ignored (type : Nat) (c : Nat × Nat)
    (h : 2 ≤ type) : countInc type c = c := by
  have hn0 : type ≠ 0 := by omega
  have hn1 : type ≠ 1 := by omega
  simp [countInc, hn0, hn1]

/-- The same out-of-range types are ignored on decrement. -/
theorem out_of_range_dec_ignored (type : Nat) (c : Nat × Nat)
    (h : 2 ≤ type) : countDec type c = c := by
  have hn0 : type ≠ 0 := by omega
  have hn1 : type ≠ 1 := by omega
  simp [countDec, hn0, hn1]

/-- The concrete enum boundary FREE = 2 is not counted. -/
theorem free_type_not_counted : ¬ isCounted freeType := by
  unfold isCounted freeType nrLruListCount
  decide

/-! ### inc/dec touch only their own slot -/

/-- An ACTIVE increment raises only the active count. -/
theorem inc_active_only (a i : Nat) :
    countInc 0 (a, i) = (a + 1, i) := by simp [countInc, activeOf, inactiveOf]

/-- An INACTIVE increment raises only the inactive count. -/
theorem inc_inactive_only (a i : Nat) :
    countInc 1 (a, i) = (a, i + 1) := by simp [countInc, activeOf, inactiveOf]

/-- An ACTIVE decrement lowers only the active count (non-negative precond). -/
theorem dec_active_only (a i : Nat) (_ha : 0 < a) :
    countDec 0 (a, i) = (a - 1, i) := by
  simp [countDec, activeOf, inactiveOf]

/-- An INACTIVE decrement lowers only the inactive count. -/
theorem dec_inactive_only (a i : Nat) (_hi : 0 < i) :
    countDec 1 (a, i) = (a, i - 1) := by
  simp [countDec, activeOf, inactiveOf]

/-! ### inc and dec are inverse under a non-negative count -/

/-- Decrement after an ACTIVE increment restores the original counter. -/
theorem active_inc_dec_inverse (a i : Nat) :
    countDec 0 (countInc 0 (a, i)) = (a, i) := by
  simp [countDec, countInc, activeOf, inactiveOf]

/-- Decrement after an INACTIVE increment restores the original counter. -/
theorem inactive_inc_dec_inverse (a i : Nat) :
    countDec 1 (countInc 1 (a, i)) = (a, i) := by
  simp [countDec, countInc, activeOf, inactiveOf]

/-! ### the inactive_low threshold predicate -/

/-- inactive_low holds exactly when inactive count is below active count. -/
def inactiveLow (c : Nat × Nat) : Prop := inactiveOf c < activeOf c

/-- The predicate is true precisely on the strict comparison. -/
theorem inactive_low_iff (a i : Nat) :
    inactiveLow (a, i) ↔ i < a := by
  unfold inactiveLow inactiveOf activeOf
  rfl

/-- At least as many inactive as active entries means the counter is not low. -/
theorem inactive_dominant_not_low (a i : Nat) (h : a ≤ i) :
    ¬ inactiveLow (a, i) := by
  rw [inactive_low_iff]
  omega

/-! ### mutation control: reversing the comparison breaks the threshold -/

/-- The mutated predicate uses the reversed `>` comparison. -/
def inactiveLowReversed (c : Nat × Nat) : Prop := activeOf c < inactiveOf c

/-- On (active=3, inactive=1) the correct predicate is low but the reversed one
    is not, so the comparison-flip mutation is detected. -/
theorem reversed_comparison_disagrees :
    inactiveLow (3, 1) ∧ ¬ inactiveLowReversed (3, 1) := by
  unfold inactiveLow inactiveLowReversed activeOf inactiveOf
  decide

/-! ### concrete decide locks -/

/-- Incrementing ACTIVE then INACTIVE advances each slot once. -/
theorem concrete_two_incs :
    countInc inactiveType (countInc activeType (2, 5)) = (3, 6) := by
  simp [countInc, activeType, inactiveType, activeOf, inactiveOf]

/-- The FREE type increment leaves the counter unchanged. -/
theorem concrete_free_ignored :
    countInc freeType (4, 7) = (4, 7) := by
  have h : 2 ≤ (freeType : Nat) := by unfold freeType <;> decide
  exact out_of_range_inc_ignored freeType (4, 7) h

/-- (active=2, inactive=1) is inactive_low; (1,2) is not. -/
theorem concrete_threshold :
    inactiveLow (2, 1) ∧ ¬ inactiveLow (1, 2) := by
  unfold inactiveLow inactiveOf activeOf
  decide

end BpftimeFormal.LruCount
