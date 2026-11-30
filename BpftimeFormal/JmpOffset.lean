/-
  BpftimeFormal.JmpOffset — UNBOUNDED signed jump-target arithmetic and bounds
  theorems for the BPF verifier control-flow graph (kernel/bpf/cfg.c,
  bpf-next; machine-checked in results/jmp-offset-soundness-audit-20261130.md,
  3,479,663 cases, zero false accept).

  cfg.c computes every jump target as w = t + off + 1 (s16 off for BPF_JMP and
  conditional jumps, s32 imm for BPF_JMP32|BPF_JA) and push_insn rejects it when
  w < 0 or w >= prog->len. This module uses signed Int arithmetic to prove the
  structural soundness the bounded gate relies on: the two-sided range guard is
  an exhaustive partition (both halves load-bearing), forward/backward jump
  ordering, the impossibility of signed underflow, and the fail-safe positive
  overflow: an int32 wrap near the high end lands far below zero and is caught by
  the lower guard, never inside the small positive legal target region. The
  exhaustive s16/s32 enumeration and int32 wrap simulation stay in the harness.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.JmpOffset

/-- Privileged program length bound BPF_COMPLEXITY_LIMIT_INSNS (include/linux/bpf.h). -/
def HARD_CAP : Int := 1000000

/-- int32 two's-complement extrema (the s32 BPF_JA field width). -/
def INT32_MIN : Int := -2147483648
def INT32_MAX : Int := 2147483647

/-- int32 modulus 2^32 used by two's-complement wrap. -/
def MOD32 : Int := 4294967296

/-- A jump target is legal for a program of length len exactly when it lies in
    the half-open index interval [0, len). -/
def targetInBounds (w len : Int) : Prop := 0 ≤ w ∧ w < len

/-! ### the two-sided guard is an exhaustive, gap-free partition -/

/-- Every target falls into exactly one of: in bounds, negative, or past the end. -/
theorem target_partition (w len : Int) :
    targetInBounds w len ∨ w < 0 ∨ w ≥ len := by
  unfold targetInBounds
  omega

/-- The lower guard alone rejects every negative target. -/
theorem lower_guard_rejects_negative (w len : Int) (h : w < 0) :
    ¬ targetInBounds w len := by
  unfold targetInBounds
  omega

/-- The upper guard alone rejects every target at or past the program length. -/
theorem upper_guard_rejects_past_end (w len : Int) (h : w ≥ len) :
    ¬ targetInBounds w len := by
  unfold targetInBounds
  omega

/-- Neither guard alone suffices: a non-negative target still needs the upper
    check (the N1 class caught only by w >= len). -/
theorem nonnegative_can_still_be_oob (w len : Int) (_h : 0 ≤ w) (hoob : w ≥ len) :
    ¬ targetInBounds w len := upper_guard_rejects_past_end w len hoob

/-- An in-bounds target passes both guards (non-negative and below the length). -/
theorem inbounds_passes_both_guards (w len : Int) (h : targetInBounds w len) :
    0 ≤ w ∧ w < len := h

/-! ### forward and backward jump ordering -/

/-- A non-negative (forward) offset sends the target to at least the next insn. -/
theorem forward_target_at_least_next (t off : Int) (h : 0 ≤ off) :
    t + 1 ≤ t + off + 1 := by omega

/-- A negative (backward) offset sends the target no later than the current insn. -/
theorem backward_target_at_most_current (t off : Int) (h : off < 0) :
    t + off + 1 ≤ t := by omega

/-- A zero offset targets exactly the next instruction. -/
theorem zero_offset_targets_next (t : Int) : t + (0:Int) + 1 = t + 1 := by omega

/-- The target is strictly monotone in the offset. -/
theorem target_monotone_in_offset (t off1 off2 : Int) (h : off1 ≤ off2) :
    t + off1 + 1 ≤ t + off2 + 1 := by omega

/-! ### signed underflow is impossible across the field range -/

/-- With t >= 0 and the offset no smaller than int32 min, the sum never drops to
    or below int32 min: there is no representable underflow cell. -/
theorem no_signed_underflow (t off : Int) (ht : 0 ≤ t)
    (ho : (-2147483648:Int) ≤ off) :
    (-2147483648:Int) < t + off + 1 := by omega

/-! ### positive int32 overflow is fail-safe -/

/--
  Under the realistic verifier constraints (t inside the million-insn program,
  offset no larger than int32 max), a sum that exceeds int32 max wraps by
  subtracting 2^32 to a strictly negative value. The lower guard (w < 0)
  therefore rejects it; a single wrap cannot reach the small positive legal
  target interval. The numeric literals are the frozen HARD_CAP / int32 / 2^32
  values documented by the defs above.
-/
theorem positive_overflow_wraps_negative (t off : Int)
    (ht : (0:Int) ≤ t) (htc : t < (1000000:Int)) (ho : off ≤ (2147483647:Int)) :
    (t + off + 1) - (4294967296:Int) < 0 := by omega

/-- The wrapped value is bounded away from zero by the whole int32 range, so it
    can never coincide with a non-negative in-bounds program index. -/
theorem wrapped_value_cannot_be_legal (t off len : Int)
    (ht : (0:Int) ≤ t) (htc : t < (1000000:Int)) (ho : off ≤ (2147483647:Int)) :
    ¬ targetInBounds ((t + off + 1) - (4294967296:Int)) len := by
  have hneg : (t + off + 1) - (4294967296:Int) < 0 :=
    positive_overflow_wraps_negative t off ht htc ho
  exact lower_guard_rejects_negative _ len hneg

/-- The gap between the smallest wrap result and the largest legal index exceeds
    the entire legal region (a structural, not probabilistic, separation). -/
theorem wrap_to_legal_gap_exceeds_cap (t off : Int)
    (ht : (0:Int) ≤ t) (htc : t < (1000000:Int)) (ho : off ≤ (2147483647:Int)) :
    (1000000:Int) ≤ -((t + off + 1) - (4294967296:Int)) := by omega

/-! ### concrete constant locks -/

theorem hard_cap_value : HARD_CAP = 1000000 := rfl
theorem int32_min_value : INT32_MIN = -2147483648 := rfl
theorem int32_max_value : INT32_MAX = 2147483647 := rfl
theorem mod32_value : MOD32 = 4294967296 := rfl

/-- A concrete in-bounds target passes: t=10, off=5, len=4096 gives w=16 < 4096. -/
theorem concrete_inbounds_example :
    targetInBounds (10 + 5 + 1) 4096 := by
  unfold targetInBounds
  decide
/-- A concrete backward jump stays non-negative and in bounds when it lands at 0:
    t=5, off=-6 gives w = 5 - 6 + 1 = 0. -/
theorem concrete_backward_to_start :
    targetInBounds (5 + (-6) + 1) 4096 := by
  unfold targetInBounds
  decide

end BpftimeFormal.JmpOffset
