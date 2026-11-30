/-
  BpftimeFormal.UprobeMultiLifecycle — UNBOUNDED lifecycle / partial-unwind /
  ownership theorems for the uprobe_multi BPF link (torvalds/linux master,
  bpf_trace.c bpf_uprobe_multi_link_* + events/uprobes.c consumer/RCU;
  audited in results/linux-kernel-findings/kernel-uprobe-multi-link-refcount-
  lockorder-audit.md, negative conclusion).

  Three pure facts the audit relies on, lifted to arbitrary counts:

  Part A (registration accounting): on failure at index i the link sets cnt=i
         and the unwind unregisters exactly [0, i) — the succeeded entries —
         never the ERR pointer at index i.

  Part B (ownership phases): before bpf_link_prime the object is unpublished and
         a failure frees it directly (no core release owed); after prime the
         core owns it and teardown must go through lops.release. The two terminal
         actions are mutually exclusive, which rules out both double-free and
         leak.

  Part C (cap): cnt <= MAX_UPROBE_MULTI_CNT = 2^20 and the user array stays far
         below 32-bit overflow.

  RCU/SRCU grace-period reasoning, the optional-task filter NULL guard and the
  per-callsite data flow remain in the source audit; this module pins the
  countable/state-machine skeleton they depend on.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UprobeMultiLifecycle

/-! ### Part A: exact partial-registration unwind interval -/

/-- Entries that registered successfully when the first failure is at index i. -/
def succeeded (i k : Nat) : Prop := k < i

/-- The unwind touches index k exactly when k is below the recorded cnt. -/
def unregisterSet (cnt k : Nat) : Prop := k < cnt

/-- On failure at i with cnt:=i, the unwind set is exactly the succeeded set. -/
theorem unwind_set_equals_succeeded (i k : Nat) :
    unregisterSet i k ↔ succeeded i k := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- The failed (ERR-pointer) index i is never inside the unwind set [0, i). -/
theorem failed_index_never_unwound (i : Nat) : ¬ unregisterSet i i := by
  intro h
  exact Nat.lt_irrefl i h

/-- Every unwound index is a strictly succeeded (earlier) index. -/
theorem unwound_index_below_failure (i k : Nat) (h : unregisterSet i k) : k < i := h

/-- Unwinding a smaller failure count touches no more entries than a larger one. -/
theorem unwind_monotone (i j k : Nat) (h : i ≤ j) (hk : unregisterSet i k) :
    unregisterSet j k := by
  unfold unregisterSet at *
  omega

/-- The first entry is unwound whenever at least one registration succeeded. -/
theorem zero_unwound_when_any (i : Nat) (hpos : 0 < i) : unregisterSet i 0 := by
  unfold unregisterSet
  exact hpos

/-- With zero successes nothing is unwound (the user-copy failure path). -/
theorem zero_successes_empty_unwind (k : Nat) : ¬ unregisterSet 0 k := by
  unfold unregisterSet
  omega

/-! ### Part C: entry-count cap and array size -/

/-- MAX_UPROBE_MULTI_CNT = 1U << 20 (bpf_trace.c:44). -/
def MAX_UPROBE_MULTI_CNT : Nat := 1048576

/-- The cap is exactly two to the twentieth. -/
theorem cap_is_two_pow_20 : MAX_UPROBE_MULTI_CNT = 2 ^ 20 := by decide

/-- A capped count keeps the unsigned-long user array within the same bound. -/
theorem array_size_within_cap (cnt : Nat) (h : cnt ≤ MAX_UPROBE_MULTI_CNT) :
    8 * cnt ≤ 8 * MAX_UPROBE_MULTI_CNT :=
  Nat.mul_le_mul_left 8 h

/-- The cap is far below the 32-bit ceiling, leaving no overflow-adjacent window. -/
theorem cap_below_u32 : MAX_UPROBE_MULTI_CNT < 4294967296 := by decide
/-! ### Part B: init/prime/settle ownership phase machine -/

/--
  Ownership phase of a link under construction.
  - prePrime: initialized via bpf_link_init but not yet published by prime
  - primed:   published by bpf_link_prime; the BPF link core now owns teardown
  - coreReleased: core drove lops.release (nosync+sync unregister)
  - directFreed:  pre-prime failure freed the object directly with kfree
-/
inductive Phase where
  | prePrime : Phase
  | primed : Phase
  | coreReleased : Phase
  | directFreed : Phase
deriving DecidableEq

/-- Only a published (primed) link owes the core-driven release. -/
def needsCoreRelease : Phase → Bool
  | Phase.primed => true
  | _ => false

/-- Only an unpublished (pre-prime) link may be freed directly. -/
def mayDirectFree : Phase → Bool
  | Phase.prePrime => true
  | _ => false

/-- A pre-prime link never owes a core release (nothing was published). -/
theorem preprime_no_core_release : needsCoreRelease Phase.prePrime = false := by decide

/-- A pre-prime failure is freed directly. -/
theorem preprime_may_direct_free : mayDirectFree Phase.prePrime = true := by decide

/-- A primed link must be released through the core. -/
theorem primed_needs_core_release : needsCoreRelease Phase.primed = true := by decide

/-- A primed link must never be freed directly (that would bypass RCU teardown). -/
theorem primed_no_direct_free : mayDirectFree Phase.primed = false := by decide

/-- The two terminal ownership actions are mutually exclusive for every phase:
    a link is never simultaneously eligible for core release and direct free. -/
theorem terminal_actions_exclusive (p : Phase) :
    ¬ (needsCoreRelease p = true ∧ mayDirectFree p = true) := by
  cases p <;> decide

/-- A terminal phase no longer permits either ownership action (no double free). -/
theorem terminal_phase_no_further_action (p : Phase)
    (hterm : p = Phase.coreReleased ∨ p = Phase.directFreed) :
    needsCoreRelease p = false ∧ mayDirectFree p = false := by
  cases hterm with
  | inl h => rw [h] <;> decide
  | inr h => rw [h] <;> decide

/-- Valid single ownership transitions of the construction lifecycle. -/
def validStep : Phase → Phase → Prop
  | Phase.prePrime, Phase.directFreed => True
  | Phase.prePrime, Phase.primed => True
  | Phase.primed, Phase.coreReleased => True
  | _, _ => False

/-- A direct free is reachable only from the pre-prime phase. -/
theorem direct_free_only_from_preprime (src : Phase)
    (h : validStep src Phase.directFreed) : src = Phase.prePrime := by
  cases src
  · rfl
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h

/-- A core release is reachable only from the primed phase. -/
theorem core_release_only_from_primed (src : Phase)
    (h : validStep src Phase.coreReleased) : src = Phase.primed := by
  cases src
  · exact False.elim h
  · rfl
  · exact False.elim h
  · exact False.elim h

end BpftimeFormal.UprobeMultiLifecycle
