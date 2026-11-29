/-
  BpftimeFormal.TailCallGuard — UNBOUNDED theorems for the kernel
  bpf_tail_call() fail-soft guards (kernel/bpf/core.c JMP_TAIL_CALL,
  bpf-next fcd1857c35eb; MAX_TAIL_CALL_CNT = 33 in include/linux/bpf.h).

  Kernel decision (each guard rejects with no counter increment):
      index >= max_entries   -> reject (out of bounds)
      tail_cnt >= 33         -> reject (depth cap)
      ptrs[index] == NULL    -> reject (empty slot)
      else jump.

  Modeled as a proposition over natural numbers, so every theorem is ordinary
  logic/arithmetic with no Bool/Prop impedance mismatch. No `decide`, no finite
  domain — results hold for every index/count.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TailCallGuard

/-- Kernel depth constant (include/linux/bpf.h). -/
def MAX_TAIL_CALL_CNT : Nat := 33

/--
  A tail-call configuration: array capacity `maxEntries`, current nested-call
  `count`, and a predicate `populated i` for whether slot i holds a program.
-/
structure TailCallCfg (maxEntries : Nat) where
  count : Nat
  populated : Nat → Prop

/--
  The three kernel fail-soft guards as a conjunction: a tail call is allowed
  exactly when the index is in range, the depth is below the cap, and the
  target slot is populated. Logically identical to the kernel nested-if chain.
-/
def canTailCall (maxEntries : Nat) (cfg : TailCallCfg maxEntries) (index : Nat) : Prop :=
  index < maxEntries ∧
  cfg.count < MAX_TAIL_CALL_CNT ∧
  cfg.populated index

/-- Out-of-bounds index is always rejected. -/
theorem oob_index_rejected (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (h : maxEntries ≤ index) :
    ¬ canTailCall maxEntries cfg index := by
  intro c
  exact Nat.not_le.mpr c.1 h

/-- The depth guard fires once count reaches MAX_TAIL_CALL_CNT. -/
theorem depth_cap_rejects (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (hc : MAX_TAIL_CALL_CNT ≤ cfg.count) :
    ¬ canTailCall maxEntries cfg index := by
  intro c
  exact Nat.not_le.mpr c.2.1 hc

/-- An empty target slot is rejected even when index and depth are fine. -/
theorem empty_slot_rejects (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (he : ¬ cfg.populated index) :
    ¬ canTailCall maxEntries cfg index := by
  intro c
  exact he c.2.2

/-- Every accepted lookup targets an in-range array index (no OOB on jump). -/
theorem accepted_index_in_range (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (h : canTailCall maxEntries cfg index) :
    index < maxEntries := h.1

/-- An accepted call had a count strictly below the depth cap. -/
theorem accepted_count_below_cap (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (h : canTailCall maxEntries cfg index) :
    cfg.count < MAX_TAIL_CALL_CNT := h.2.1

/-- An accepted call targeted a populated slot. -/
theorem accepted_populated (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (h : canTailCall maxEntries cfg index) :
    cfg.populated index := h.2.2

/--
  Depth never exceeds the cap along accepted tail calls: a call accepted at
  count c had c < 33, so the incremented count c+1 is at most 33.
-/
theorem accepted_count_bounded (count : Nat) (h : count < MAX_TAIL_CALL_CNT) :
    count + 1 ≤ MAX_TAIL_CALL_CNT := by omega

/-- No accepted call can happen once the depth cap is reached. -/
theorem no_accept_at_or_above_cap (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries) (hc : MAX_TAIL_CALL_CNT ≤ cfg.count) :
    ¬ canTailCall maxEntries cfg index :=
  depth_cap_rejects maxEntries index cfg hc

/-- Sufficiency: all three guards passing implies the call is allowed. -/
theorem guards_pass_accept (maxEntries index : Nat)
    (cfg : TailCallCfg maxEntries)
    (hi : index < maxEntries) (hc : cfg.count < MAX_TAIL_CALL_CNT)
    (hp : cfg.populated index) : canTailCall maxEntries cfg index :=
  ⟨hi, hc, hp⟩

end BpftimeFormal.TailCallGuard
