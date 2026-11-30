/-
  BpftimeFormal.EquationDivExact - the exact-division acceptance gate used by
  the verifier linear-equation machinery (kernel/bpf/equation.c
  bpf_expr_div_exact).

  Source audit: results/equation-div-exact-20261129.md (1,517,341 differential
  cases, zero mismatch against an overflow-free __int128 reference). The
  verifier rewrites a coef*var + off expression into a quotient form only when
  the division is exact, and its soundness gate is a round-trip multiplication
  check: accept d dividing a exactly when (a / d) * d recovers a. Accepting a
  non-divisor would build a false linear equation and bias later bounds
  reasoning (unsoundness). We formalise the unbounded integer arithmetic behind
  the gate: a zero divisor is rejected, +/-1 divide every integer, the
  round-trip holds exactly for the divides relation, an accepted quotient
  recovers the original value, a non-divisor can never be accepted, and the
  INT64_MIN divisor edge cases behave, with concrete locks. The s64 mod 2^64
  wrapping round-trip and the 1.5M-case wrap behaviour stay in the C harness;
  this module pins the exact-arithmetic contract the wrap check must agree with.
  Distinct from SdivDivisorTrunc (the llvmbpf SDIV64 codegen defect). No mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.EquationDivExact

/-! ### the honest divisibility gate and the kernel round-trip check -/

/-- Exact division: a nonzero divisor whose remainder is zero. -/
def exactDivides (d a : Int) : Bool :=
  d ≠ 0 && (a % d == 0)

/-- The kernel gate form: the quotient multiplied back must recover a. -/
def roundTrip (d a : Int) : Bool :=
  (a / d) * d == a

def int64Min : Int :=
  -9223372036854775808

/-! ### a zero divisor is always rejected -/

theorem zero_divisor_rejected (a : Int) :
    exactDivides 0 a = false := by
  simp [exactDivides]

/-! ### +/-1 divide every integer -/

theorem one_divides_every_integer (a : Int) :
    exactDivides 1 a = true := by
  simp [exactDivides]

theorem neg_one_divides_every_integer (a : Int) :
    exactDivides (-1) a = true := by
  simp [exactDivides]

/-! ### remainder zero, divides and the round-trip are equivalent -/

theorem emod_zero_iff_dvd (d a : Int) (_hd : d ≠ 0) :
    a % d = 0 ↔ d ∣ a := by
  constructor
  · exact Int.dvd_of_emod_eq_zero
  · exact Int.emod_eq_zero_of_dvd

theorem roundtrip_when_dvd (d a : Int) (h : d ∣ a) :
    (a / d) * d = a :=
  Int.ediv_mul_cancel h

theorem roundtrip_iff_dvd (d a : Int) (_hd : d ≠ 0) :
    roundTrip d a = true ↔ d ∣ a := by
  constructor
  · intro h
    have he : (a / d) * d = a := by simpa [roundTrip] using h
    refine ⟨a / d, ?_⟩
    rw [Int.mul_comm]
    exact he.symm
  · intro h
    simp [roundTrip, Int.ediv_mul_cancel h]

theorem gate_accepts_iff_dvd (d a : Int) (hd : d ≠ 0) :
    exactDivides d a = true ↔ d ∣ a := by
  have he : a % d = 0 ↔ d ∣ a := emod_zero_iff_dvd d a hd
  simp [exactDivides, hd]
  exact he

/-! ### a non-divisor can never pass the gate (the anti-unsoundness property) -/

theorem nondivisor_fails_roundtrip (d a : Int) (hd : d ≠ 0)
    (h : ¬ d ∣ a) :
    roundTrip d a = false := by
  have hc : roundTrip d a = true ↔ d ∣ a := roundtrip_iff_dvd d a hd
  by_cases hb : roundTrip d a
  · exact False.elim (h (hc.mp hb))
  · rfl

theorem nondivisor_fails_gate (d a : Int) (hd : d ≠ 0)
    (h : ¬ d ∣ a) :
    exactDivides d a = false := by
  have hc : exactDivides d a = true ↔ d ∣ a := gate_accepts_iff_dvd d a hd
  by_cases hb : exactDivides d a
  · exact False.elim (h (hc.mp hb))
  · rfl

/-! ### an accepted quotient recovers the original value -/

theorem accepted_quotient_recovers_value (d a : Int)
    (h : d ∣ a) :
    (a / d) * d = a :=
  Int.ediv_mul_cancel h

/-! ### INT64_MIN divisor edge cases -/

theorem int64min_divides_itself :
    exactDivides int64Min int64Min = true := by
  decide

theorem int64Min_does_not_divide_one :
    exactDivides int64Min 1 = false := by
  decide

theorem int64min_divides_zero :
    exactDivides int64Min 0 = true := by
  decide

/-! ### concrete locks -/

theorem concrete_gate_locks :
    exactDivides 3 21 = true ∧
    exactDivides 3 7 = false ∧
    exactDivides 0 100 = false ∧
    exactDivides (-4) (-20) = true ∧
    roundTrip 3 21 = true ∧
    roundTrip 3 7 = false := by
  decide

theorem concrete_quotient_locks :
    (21 : Int) / 3 = 7 ∧
    ((21 : Int) / 3) * 3 = 21 ∧
    ((-20 : Int) / (-4)) * (-4) = -20 := by
  decide

end BpftimeFormal.EquationDivExact
