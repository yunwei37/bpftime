/-
  NEGATIVE-CONTROL file (intentionally NOT imported by the library).

  This weakens the Mem page guard by deleting the load-bearing in-page end
  bound `pageOffset addr + len ≤ pageSize`. The remaining length-range check
  does NOT prevent a read from running off the end of one page into the next,
  so the same-page property becomes FALSE (e.g. offset 4095, len 2: the last
  byte lands on the following page).

  Expected behaviour: `bv_decide` REJECTS this theorem (non-zero exit / unable
  to prove), demonstrating the offset upper-bound clamp in BpftimeFormal.Mem is
  what actually enforces page-boundary safety. The runner asserts this file
  fails; if it ever succeeds, the negative control has stopped working.

  Note: an earlier variant removed only `noWrap` and still passed — correct,
  because the offset bound alone already keeps addr+(len-1) inside the page and
  hence rules out wrap. That experiment established that the offset clamp, not
  the overflow test, is the load-bearing clause for the same-page property.
-/

import Std.Tactic.BVDecide

namespace BpftimeFormal.MemNegative

def pageSize : BitVec 64 := 4096
def pageNumber (addr : BitVec 64) : BitVec 64 := addr >>> 12

/-- Deliberately weakened guard: only the length range is checked. -/
def pageSafeWeak (_addr len : BitVec 64) : Bool :=
  (0 < len) && (len ≤ pageSize)

/--
  FALSE once the end bound is removed. bv_decide is expected to fail here; a
  successful proof would mean the negative control (and the real guard's value)
  is broken.
-/
theorem weak_guard_should_fail (addr len : BitVec 64)
    (h : pageSafeWeak addr len = true) :
    pageNumber (addr + (len - 1)) = pageNumber addr := by
  unfold pageSafeWeak pageNumber pageSize at *
  bv_decide

end BpftimeFormal.MemNegative
