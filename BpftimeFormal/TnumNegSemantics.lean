/-
  BpftimeFormal.TnumNegSemantics - the two's-complement modular negation behind
  the master-kernel tnum_neg operation.

  Source audit: results/tnum-master-soundness-audit-20261129.md (all abstract
  states and concrete inputs sound across widths 3/4/5 and 531,441 width-6
  abstract pairs for add/sub/master-mul/neg). torvalds/master kernel/bpf/tnum.c
  adds tnum_neg(a) = tnum_sub(TNUM(0,0), a), whose concrete special case
  (mask == 0, a single known value) is the w-bit two's-complement modular
  negative. TnumDomain models abstract state soundness and TnumOverlap the set
  overlap relations, but neither pins the concrete modular negation arithmetic,
  so this module fills that angle. We define negConcrete = (m - value) mod m so
  zero maps to zero and every result stays inside the w-bit domain, prove the
  range bound for arbitrary input via Nat.mod_lt, the negation of zero and of
  one, and lock the representative values including the double-negation
  involution on 1/15/8/0 and the self-negating patterns (0 and the high-bit-only
  8 at width 4) by decide. The abstract mask propagation of tnum_neg over
  unknown bits and the 531k-case exhaustivity stay in the Python set-oracle
  harness; this module owns the concrete modular arithmetic the abstract rule
  must agree with. No Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TnumNegSemantics

/-! ### the concrete two's-complement modular negation -/

def widthBits : Nat := 4
def modulus : Nat := 16

/-- (m - value) mod m: modular negation that keeps 0 at 0 and the result in
    the w-bit domain. -/
def negConcrete (value : Nat) : Nat :=
  (modulus - value) % modulus

theorem negation_result_is_always_in_domain (value : Nat) :
    negConcrete value < modulus :=
  Nat.mod_lt _ (by decide)

theorem negating_zero_yields_zero :
    negConcrete 0 = 0 := by
  simp [negConcrete]

theorem negating_one_yields_full_minus_one :
    negConcrete 1 = modulus - 1 := by
  simp [negConcrete]

/-! ### representative involution and fixed-point decide locks -/

theorem double_negation_restores_representatives :
    negConcrete (negConcrete 1) = 1 ∧
    negConcrete (negConcrete 15) = 15 ∧
    negConcrete (negConcrete 8) = 8 ∧
    negConcrete (negConcrete 0) = 0 := by
  decide

theorem concrete_negation_value_locks :
    negConcrete 1 = 15 ∧
    negConcrete 15 = 1 ∧
    negConcrete 8 = 8 ∧
    negConcrete 0 = 0 := by
  decide

theorem self_negating_values_are_zero_and_high_bit :
    negConcrete 0 = 0 ∧ negConcrete 8 = 8 := by
  decide

theorem negated_negative_one_is_positive_one :
    negConcrete 15 = 1 := by decide

/-! ### a wider width uses the same shape -/

def modulus32 : Nat := 4294967296

theorem width32_negation_of_one :
    (modulus32 - 1) % modulus32 = modulus32 - 1 := by
  simp [Nat.mod_eq_of_lt] <;> decide

theorem width32_zero_negation :
    (modulus32 - 0) % modulus32 = 0 := by decide

end BpftimeFormal.TnumNegSemantics
