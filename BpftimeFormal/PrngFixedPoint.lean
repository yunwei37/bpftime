/-
  BpftimeFormal.PrngFixedPoint - the non-collapse guarantee of the
  bpftime_get_prandom_u32 xorshift64 PRNG.

  Real source (runtime/src/bpf_helper.cpp, base local/bpftime):
    s ^= s >> 12; s ^= s << 25; s ^= s >> 27;   // xorshift64 step
    state = s;
    return (uint32_t)(s * 0x2545F4914F6CDD1D);  // low 32 bits
  and before the step, a zero state is reseeded; bpftime_prng_seed_userspace()
  ends in `return z != 0 ? z : 0x9E3779B97F4A7C15`, so a seed is never zero.

  Why this matters: the xorshift step is a linear, invertible map over GF(2),
  and zero is its fixed point (step(0) = 0). Once the state reached zero every
  later output would be zero. We prove the structural contract that keeps this
  from happening: an injective map fixing zero sends every non-zero input to a
  non-zero output, the zero-seed remap always yields a non-zero golden value,
  and by induction a non-zero initial state stays non-zero under any number of
  steps. The bit-level GF(2) invertibility of the concrete shift/xor constants is
  a separate, explicitly stated hypothesis (a bit-vector lemma / CBMC gate), not
  an unproven assertion here; concrete decide locks show the real step on
  representative non-zero states. No Lean module previously covered this helper.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PrngFixedPoint

/-! ### the real xorshift64 step and its zero fixed point -/

/-- One xorshift64 state transition, using the exact shift constants 12/25/27
    from bpf_helper.cpp (Nat bit operations; the values are 64-bit at runtime). -/
def xorshiftStep (s : Nat) : Nat :=
  let a := Nat.xor s (Nat.shiftRight s 12)
  let b := Nat.xor a (Nat.shiftLeft a 25)
  Nat.xor b (Nat.shiftRight b 27)

/-- Zero is a fixed point: a state that has collapsed to zero stays zero forever,
    which is exactly the failure the non-zero seed prevents. -/
theorem step_zero_is_fixed_point : xorshiftStep 0 = 0 := by
  simp [xorshiftStep]

/-! ### an injective map fixing zero preserves non-zeroness -/

/-- For any injective f with f 0 = 0, a non-zero x maps to a non-zero result:
    f x = 0 = f 0 would imply x = 0 by injectivity, a contradiction. -/
theorem injective_fixed_zero_keeps_nonzero
    (f : Nat → Nat) (hinj : Function.Injective f) (h0 : f 0 = 0)
    (x : Nat) (hx : x ≠ 0) : f x ≠ 0 := by
  intro h
  have he : f x = f 0 := by
    rw [h0]
    exact h
  exact hx (hinj he)

/-- Conditional non-zero preservation for the concrete step. The hypothesis is
    the documented GF(2) invertibility of xorshift (a bijection is injective);
    it is taken explicitly rather than asserted silently. -/
theorem step_keeps_nonzero_when_injective
    (hinj : Function.Injective xorshiftStep)
    (x : Nat) (hx : x ≠ 0) : xorshiftStep x ≠ 0 :=
  injective_fixed_zero_keeps_nonzero
    xorshiftStep hinj step_zero_is_fixed_point x hx

/-! ### the zero-seed remap always yields a non-zero golden value -/

/-- The golden-ratio constant used to replace a would-be zero seed. -/
def goldenGamma : Nat := 0x9E3779B97F4A7C15

/-- The replacement constant is itself non-zero (a concrete 64-bit literal). -/
theorem golden_nonzero : goldenGamma ≠ 0 := by decide

/-- bpftime_prng_seed_userspace's tail: return z if non-zero, else the golden
    constant. -/
def remapZeroSeed (z : Nat) : Nat :=
  if z = 0 then goldenGamma else z

/-- Whatever the raw seed material z, the remapped seed is never zero. -/
theorem remapped_seed_never_zero (z : Nat) : remapZeroSeed z ≠ 0 := by
  unfold remapZeroSeed
  by_cases hz : z = 0
  · rw [hz]
    exact golden_nonzero
  · simp [hz]

/-- A non-zero raw seed is passed through unchanged (no spurious remapping). -/
theorem nonzero_seed_passthrough (z : Nat) (hz : z ≠ 0) :
    remapZeroSeed z = z := by
  unfold remapZeroSeed
  simp [hz]

/-! ### iteration and the non-collapse induction -/

/-- Apply f to s for n steps. -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => f (iterate f n s)

/-- Given a step that preserves non-zeroness, a non-zero initial state is still
    non-zero after any number n of steps: the PRNG can never reach its zero
    fixed point. -/
theorem never_collapses
    (f : Nat → Nat) (hkeep : ∀ x, x ≠ 0 → f x ≠ 0)
    (s0 : Nat) (h0 : s0 ≠ 0) (n : Nat) :
    iterate f n s0 ≠ 0 := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hkeep (iterate f n s0) ih

/-- End-to-end contract for the concrete xorshift step: seeded with a remapped
    (hence non-zero) state and assuming the documented invertibility, no number
    of draws ever produces the zero state. -/
theorem prng_never_reaches_zero
    (hinj : Function.Injective xorshiftStep)
    (rawSeed : Nat) (n : Nat) :
    iterate xorshiftStep n (remapZeroSeed rawSeed) ≠ 0 :=
  never_collapses xorshiftStep
    (fun x hx => step_keeps_nonzero_when_injective hinj x hx)
    (remapZeroSeed rawSeed)
    (remapped_seed_never_zero rawSeed) n

/-! ### the returned value is the low 32 bits -/

/-- 2^32, the modulus of the uint32_t truncation. -/
def twoPow32 : Nat := 4294967296

/-- The helper returns s reduced modulo 2^32 (static_cast<uint32_t>). -/
def low32 (s : Nat) : Nat := s % twoPow32

/-- Every returned value is a valid 32-bit unsigned integer. -/
theorem low32_in_range (s : Nat) : low32 s < twoPow32 :=
  Nat.mod_lt s (by decide)

/-- A value already below 2^32 is returned unchanged. -/
theorem low32_idempotent_small (s : Nat) (h : s < twoPow32) :
    low32 s = s := by
  unfold low32 twoPow32
  exact Nat.mod_eq_of_lt h

/-! ### concrete locks on the real step -/

/-- Representative non-zero states all step to non-zero states, while zero stays
    zero: the concrete constants behave as the invertibility argument predicts
    on these samples (decide, no axiom about the general case is hidden here). -/
theorem concrete_step_nonzero_samples :
    xorshiftStep 1 ≠ 0 ∧
    xorshiftStep 42 ≠ 0 ∧
    xorshiftStep 1000000 ≠ 0 ∧
    xorshiftStep 0 = 0 := by decide

/-- A concrete remap: zero raw material becomes the non-zero golden value, and a
    non-zero value passes through. -/
theorem concrete_remap :
    remapZeroSeed 0 = goldenGamma ∧
    remapZeroSeed 7 = 7 := by decide

/-- A concrete 32-bit truncation lock. -/
theorem concrete_low32 :
    low32 4294967296 = 0 ∧ low32 4294967297 = 1 ∧ low32 12345 = 12345 := by
  simp [low32, twoPow32]
  <;> decide

end BpftimeFormal.PrngFixedPoint
