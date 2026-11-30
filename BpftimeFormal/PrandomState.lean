/-
  BpftimeFormal.PrandomState - the bpf_get_prandom_u32 PRNG state non-collapse
  contract and low-32-bit return.

  Source audit: results/helper-host-safety-audit-probe-prandom-time-20261129.md
  (negative for memory safety). The per-thread xorshift PRNG seeds from
  CLOCK_MONOTONIC, the cycle counter and ASLR, then REMAPS a zero seed so the
  xorshift state can never collapse to its fixed point; the helper returns the
  low 32 bits like the kernel helper.

  Why zero is a fixed point: xorshift is built only from XOR and shifts, both
  of which map 0 to 0, so step 0 = 0. Xorshift is an invertible (bijective)
  linear map over GF(2); injectivity plus step 0 = 0 means a nonzero state can
  never map to zero. We prove the non-collapse invariant generically for any
  injective transition fixing zero (the property that actually matters), give
  the concrete xorshift64 step with its step 0 = 0 and a bounded decide lock,
  and pin the seed-remap entry that guarantees a nonzero start. Full GF(2)
  bitwise invertibility of the concrete shifts stays in the executable/test
  gate; here the invariant is carried by the explicit injectivity hypothesis.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PrandomState

/-! ### the concrete xorshift64 transition (shifts 13 / 7 / 17) -/

/-- One xorshift64 round: x ^= x << 13; x ^= x >> 7; x ^= x << 17. -/
def xorshift64Step (x : Nat) : Nat :=
  let x1 := Nat.xor x (Nat.shiftLeft x 13)
  let x2 := Nat.xor x1 (Nat.shiftRight x1 7)
  Nat.xor x2 (Nat.shiftLeft x2 17)

/-- Zero is a fixed point: every XOR/shift of zero is zero. -/
theorem xorshift_zero_fixed_point : xorshift64Step 0 = 0 := by decide

/-- The low-32-bit value returned to the BPF program (kernel helper semantics). -/
def prandomU32 (state : Nat) : Nat := state % 4294967296

/-- The returned value always fits in a u32. -/
theorem prandom_u32_in_range (state : Nat) : prandomU32 state < 4294967296 :=
  Nat.mod_lt state (by decide)

/-- A state already in the u32 range is returned unchanged after masking. -/
theorem prandom_u32_stable_in_range (state : Nat) (h : state < 4294967296) :
    prandomU32 state = state :=
  Nat.mod_eq_of_lt h

/-! ### iteration -/

/-- Apply a transition `n` times to a starting state. -/
def iterate (step : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => step (iterate step n x)

/-! ### zero-seed remap guarantees a nonzero starting state -/

/-- Map a zero seed to a nonzero constant `c`; leave any nonzero seed untouched. -/
def remapSeed (c seed : Nat) : Nat := if seed = 0 then c else seed

/-- Provided the replacement constant is nonzero, the remapped seed is always
    nonzero: this is the entry guard that keeps the PRNG off its fixed point. -/
theorem remapped_seed_nonzero (c seed : Nat) (hc : c ≠ 0) :
    remapSeed c seed ≠ 0 := by
  unfold remapSeed
  split
  · exact hc
  · exact ‹seed ≠ 0›

/-! ### generic non-collapse invariant for an injective transition -/

/-- If `step` is injective and fixes zero, a nonzero state stays nonzero after
    one step: step x = 0 would give step x = step 0 and injectivity would force
    x = 0, a contradiction. -/
theorem injective_step_preserves_nonzero (step : Nat → Nat)
    (hinj : Function.Injective step) (h0 : step 0 = 0) (x : Nat) (hx : x ≠ 0) :
    step x ≠ 0 := by
  intro hz
  have : step x = step 0 := by rw [h0] at * <;> exact hz
  have : x = 0 := hinj this
  exact hx this

/-- For every iteration count, a nonzero starting state remains nonzero under
    an injective zero-fixing transition. Proved by induction on the count. -/
theorem nonzero_never_collapses (step : Nat → Nat)
    (hinj : Function.Injective step) (h0 : step 0 = 0)
    (x : Nat) (hx : x ≠ 0) (n : Nat) :
    iterate step n x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      exact injective_step_preserves_nonzero step hinj h0 (iterate step n x) ih

/-- End-to-end: a remapped (hence nonzero) seed never reaches the fixed point
    under the transition, for any number of rounds. -/
theorem prandom_never_collapses (step : Nat → Nat)
    (hinj : Function.Injective step) (h0 : step 0 = 0)
    (c seed : Nat) (hc : c ≠ 0) (n : Nat) :
    iterate step n (remapSeed c seed) ≠ 0 :=
  nonzero_never_collapses step hinj h0 (remapSeed c seed)
    (remapped_seed_nonzero c seed hc) n

/-! ### concrete decide locks -/

/-- A nonzero seed (1) advances to a nonzero state on the real xorshift64 step. -/
theorem concrete_step_one_nonzero : xorshift64Step 1 ≠ 0 := by decide

/-- The first four rounds from seed 1 are all nonzero (bounded non-collapse). -/
theorem concrete_four_rounds_nonzero :
    iterate xorshift64Step 4 1 ≠ 0 := by decide

/-- A zero seed is remapped to the nonzero constant 0x9E3779B97F4A7C15. -/
theorem concrete_zero_seed_remapped :
    remapSeed 11400714819323198485 0 = 11400714819323198485 := by decide

/-- A nonzero seed passes through the remap untouched. -/
theorem concrete_nonzero_seed_untouched :
    remapSeed 11400714819323198485 7 = 7 := by decide

end BpftimeFormal.PrandomState
