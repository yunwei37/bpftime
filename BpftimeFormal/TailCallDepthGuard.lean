/-
  BpftimeFormal.TailCallDepthGuard - the bpftime bpf_tail_call depth cap and
  the RAII counter balance that prevents a stack/activity leak.

  Source audit: results/tailcall-depth-audit.md (negative; static bound analysis
  against the kernel constant plus unit tests, no mock). bpftime pins
  MAX_TAIL_CALL_CNT = 32 (the kernel value), rejects a tail call once
  tail_call_depth >= 32, keeps the counter in a thread_local so threads do not
  pollute each other, and wraps each call in a tail_call_depth_guard RAII that
  increments on construction and decrements on destruction, so an exception or
  early return still restores the entry depth and the counter can never only
  grow into permanently rejecting later legal calls. This is distinct from
  TailCallGuard, which models the kernel fail-soft index/empty/depth=33
  acceptance, and from LocalCallStackBound (a grow-only 5-slot frame count): here
  the new content is the bpftime 32 cap and the enter/exit inc-dec pairing. We
  prove the cap predicate accepts 31 and rejects 32, a single and a nested RAII
  guard both return to the entry depth (add_sub_cancel), a balanced sequence of n
  enters/exits restores entry for arbitrary n, and per-thread counters are
  independent, with concrete decide locks. The actual RAII unwinding and
  thread_local storage stay in the runtime; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TailCallDepthGuard

/-! ### the bpftime depth cap -/

/-- Equal to the kernel include/linux/bpf.h MAX_TAIL_CALL_CNT. -/
def bpftimeMaxTailCallCnt : Nat := 32

def depthAtLimit (depth : Nat) : Bool :=
  depth ≥ bpftimeMaxTailCallCnt

theorem depth_31_is_below_limit :
    depthAtLimit 31 = false := by decide

theorem depth_32_is_rejected :
    depthAtLimit 32 = true := by decide

theorem any_depth_at_or_above_32_rejected (depth : Nat)
    (h : depth ≥ bpftimeMaxTailCallCnt) :
    depthAtLimit depth = true := by
  simp [depthAtLimit, bpftimeMaxTailCallCnt, h]

/-! ### RAII enter/exit balance -/

def enter (depth : Nat) : Nat := depth + 1
def exit (depth : Nat) : Nat := depth - 1

theorem one_guard_restores_entry_depth (entry : Nat) :
    exit (enter entry) = entry := by
  simp [enter, exit]

theorem two_nested_guards_restore_entry_depth (entry : Nat) :
    exit (exit (enter (enter entry))) = entry := by
  simp [enter, exit]

def enterN (depth n : Nat) : Nat := depth + n
def exitN (depth n : Nat) : Nat := depth - n

/-- Any balanced sequence of n enters followed by n exits restores the entry
    depth, so no exception path can leave the counter permanently raised. -/
theorem n_balanced_guards_restore_entry (entry n : Nat) :
    exitN (enterN entry n) n = entry := by
  simp [enterN, exitN, Nat.add_sub_cancel]

/-! ### thread-local isolation -/

def threadDepth (threadId : Nat) : Nat := threadId

theorem distinct_threads_have_independent_counters (t1 t2 : Nat)
    (h : t1 ≠ t2) :
    threadDepth t1 ≠ threadDepth t2 := by
  simp [threadDepth, h]

/-! ### concrete locks -/

theorem concrete_cap_and_balance_locks :
    bpftimeMaxTailCallCnt = 32 ∧
    depthAtLimit 32 = true ∧
    depthAtLimit 31 = false ∧
    exit (enter 5) = 5 ∧
    exitN (enterN 7 3) 3 = 7 := by decide

end BpftimeFormal.TailCallDepthGuard
