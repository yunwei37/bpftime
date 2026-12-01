/-
  BpftimeFormal.IntervalBoundary - the degenerate-interval laws that complete the
  shared signed range gate in IntRangeAcceptance.

  IntRangeAcceptance proves the normal closed-interval membership, both
  rejection sides and widening monotonicity. The boundary cases it does not
  isolate are the degenerate intervals that several concrete gates rely on: an
  inverted interval (lo > hi), which must accept nothing so a mis-computed target
  window cannot sneak through, and a singleton interval [p, p], which accepts
  exactly p and rejects every other point. These back the XDP window edge
  handling, the jump-target exact-match block lookup and the local-call
  zero-width range. We prove both fully unbounded over Int via omega plus a
  representative singleton decide lock, keeping the shared range foundation
  total rather than only covering the well-formed case. No Mathlib import,
  no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.IntervalBoundary

/-- Signed closed-interval membership, same predicate as IntRangeAcceptance. -/
def intInRange (target lo hi : Int) : Bool :=
  lo ≤ target && target ≤ hi

/-! ### an inverted interval accepts nothing -/

theorem inverted_interval_accepts_nothing (target lo hi : Int)
    (h : hi < lo) :
    intInRange target lo hi = false := by
  simp [intInRange] <;> omega

theorem non_empty_interval_has_lo_le_hi (lo hi : Int)
    (h : ∃ t : Int, intInRange t lo hi = true) :
    lo ≤ hi := by
  rcases h with ⟨t, ht⟩
  simp [intInRange] at ht
  omega

/-! ### a singleton interval accepts exactly its one point -/

theorem singleton_accepts_only_its_point (target p : Int) :
    intInRange target p p = true ↔ target = p := by
  simp [intInRange] <;> omega

theorem singleton_accepts_its_point (p : Int) :
    intInRange p p p = true := by
  simp [intInRange]

theorem singleton_rejects_any_other_point (target p : Int)
    (h : target ≠ p) :
    intInRange target p p = false := by
  simp [intInRange] <;> omega

/-! ### concrete decide locks -/

theorem concrete_singleton_locks :
    intInRange 5 5 5 = true ∧
    intInRange 4 5 5 = false ∧
    intInRange 6 5 5 = false := by decide

theorem concrete_inverted_interval_lock :
    intInRange 3 10 5 = false := by decide

end BpftimeFormal.IntervalBoundary
