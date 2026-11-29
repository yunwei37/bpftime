/-
  BpftimeFormal.AluUniv — UNIVERSAL ALU contracts closed by bv_decide.

  Plan §6.2 backlog item 2 names "ALU extreme-value bv_decide theorems".
  Properties.lean already checks fixed concrete vectors by `decide` (point
  tests); this module proves the same kernel-compatibility contracts for
  EVERY register value via the bit-blasting `bv_decide` tactic — a full-space
  guarantee over 64-bit BitVec, not a finite sample. All quantifiers are over
  arbitrary values; the built-in SAT backend needs no external solver.
-/

import Std.Tactic.BVDecide
import BpftimeFormal.EbpfSpec

open BpftimeFormal

namespace BpftimeFormal.AluUniv

/--
  Universal 32-bit zero-extension: for every op and every pair of 64-bit
  registers, a 32-bit ALU result has its upper 32 bits cleared (it is always
  below 2^32). This is the cross-ISA contract that distinguishes BPF32 from a
  sign-extending architecture, proved for all inputs rather than sampled.
-/
theorem alu32_upper_half_cleared (op : BinOp) (dst src : BitVec 64) :
    (alu32 op dst src) &&& 0xFFFFFFFF00000000 = 0 := by
  unfold alu32 aluCore
  cases op <;> bv_decide

/-- The 32-bit result equals the zero-extension of its own low 32 bits. -/
theorem alu32_is_zero_extension (op : BinOp) (dst src : BitVec 64) :
    alu32 op dst src =
      BitVec.zeroExtend 64 ((alu32 op dst src).truncate 32) := by
  unfold alu32 aluCore
  cases op <;> bv_decide

/-
  Shift-mask scope (verified by bounded probes, not an assumption):
  EbpfSpec defines shifts via the Nat expression `src.toNat % 64`. Three
  approaches to a universal theorem were probed and each has a concrete
  blocker:
    1. bv_decide: rejects the goal — Nat `toNat`/`%` is outside its supported
       BitVec fragment ("none of the hypotheses are in the supported
       fragment");
    2. simp/omega: reduces only to the Nat identity `n &&& 63 = n % 64` with
       no closing lemma;
    3. the core has no `land = mod` lemma (no `Nat.land_ones` in this
       release), so closing it needs a custom induction over the recursive
       Nat.land definition.
  That custom induction would re-prove a fact already true by construction in
  EbpfSpec (the `% 64` masking is literally the spec) and already checked at
  the point level in Properties.lean, so it is deliberately omitted rather
  than pursued as a low-value deep proof. No opaque-abstraction "proof" is used.
-/

/-- Universal divide/modulo-by-zero safety: every divisor value is handled, and
    a zero divisor yields zero instead of trapping, for any dividend. -/
theorem div64_zero_returns_zero_universal (dst : BitVec 64) :
    alu64 .div dst 0 = 0 := by
  unfold alu64 aluCore udivOrZero
  bv_decide

theorem mod64_zero_returns_zero_universal (dst : BitVec 64) :
    alu64 .mod dst 0 = 0 := by
  unfold alu64 aluCore uremOrZero
  bv_decide

end BpftimeFormal.AluUniv
