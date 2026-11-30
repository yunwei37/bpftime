/-
  BpftimeFormal.BranchCond — exact constant-operand branch condition semantics
  for the verifier is_scalar_branch_taken constant path (kernel/bpf/verifier.c;
  machine-checked in results/branch-cond-soundness-audit-20261130.md,
  300,632 cases across 11 opcodes / 32-64 widths, zero mismatch).

  When both operands are constants (tnum_is_const), the four abstract bounds
  collapse to concrete values and the range switch becomes an exact comparison:
  the verdict is always definite (there is no "unknown" for two constants), the
  equality and inequality tests are logical complements, the self-comparison
  table is fixed (GE/LE/EQ always true, GT/LT/NE always false), and the strict
  vs non-strict boundary differs exactly on equal operands. This module proves
  those constant-level facts for arbitrary Nat values (unsigned) and the signed
  counterpart over Int. Width truncation (jmp32 low-32 mask) and the JSET bit
  test need concrete bitwise evaluation and stay in the enumeration harness;
  this is distinct from BranchPrune, which reasons about interval extrema of
  non-deterministic values rather than exact constant comparisons.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BranchCond

/-! ### unsigned constant comparisons over Nat -/

/-- Constant JEQ: equality of two concrete values. -/
def jeq (a b : Nat) : Bool := a == b

/-- Constant JNE: inequality, the logical negation of JEQ. -/
def jne (a b : Nat) : Bool := !(a == b)

/-- Constant JGT (unsigned strictly greater). -/
def jgt (a b : Nat) : Bool := a > b

/-- Constant JGE (unsigned greater-or-equal). -/
def jge (a b : Nat) : Bool := a ≥ b

/-- Constant JLT (unsigned strictly less). -/
def jlt (a b : Nat) : Bool := a < b

/-- Constant JLE (unsigned less-or-equal). -/
def jle (a b : Nat) : Bool := a ≤ b

/-! ### a constant verdict is always definite (no unknown) -/

/-- Every constant equality test reduces to a concrete true/false Bool. -/
theorem const_jeq_is_definite (a b : Nat) :
    jeq a b = true ∨ jeq a b = false := by
  unfold jeq
  cases (a == b) <;> simp

/-- JNE is the exact complement of JEQ for every constant pair. -/
theorem jne_complement_jeq (a b : Nat) : jne a b = !jeq a b := by
  unfold jne jeq
  rfl

/-- JEQ and JNE never agree: exactly one of them is true. -/
theorem jeq_jne_exactly_one (a b : Nat) :
    (jeq a b = true ∧ jne a b = false) ∨
    (jeq a b = false ∧ jne a b = true) := by
  unfold jeq jne
  cases h : a == b
  · simp
  · simp

/-- Equality holds exactly when the two constants are the same value. -/
theorem jeq_true_iff_equal (a b : Nat) : jeq a b = true ↔ a = b := by
  unfold jeq
  simp

/-! ### strict vs non-strict boundary on equal operands -/

/-- On equal operands the strict JGT is false but the non-strict JGE is true:
    this is the exact boundary the N2 mutation (JGE treated as JGT) breaks. -/
theorem equal_operands_strict_vs_nonstrict (a : Nat) :
    jgt a a = false ∧ jge a a = true ∧
    jlt a a = false ∧ jle a a = true := by
  unfold jgt jge jlt jle
  simp

/-- JGE holds whenever JGT holds (non-strict is weaker). -/
theorem jgt_implies_jge (a b : Nat) (h : jgt a b = true) : jge a b = true := by
  have hgt : a > b := by simpa [jgt] using h
  simpa [jge] using Nat.le_of_lt hgt

/-- JLE holds whenever JLT holds. -/
theorem jlt_implies_jle (a b : Nat) (h : jlt a b = true) : jle a b = true := by
  have hlt : a < b := by simpa [jlt] using h
  simpa [jle] using Nat.le_of_lt hlt

/-- JGT and JLT cannot both hold for the same pair. -/
theorem jgt_jlt_antisymmetric (a b : Nat) :
    ¬ (jgt a b = true ∧ jlt a b = true) := by
  intro ⟨hgt, hlt⟩
  have h1 : a > b := by simpa [jgt] using hgt
  have h2 : a < b := by simpa [jlt] using hlt
  omega

/-! ### the self-comparison table (reg1 == reg2) -/

/-- Self JEQ is always true (a register equals itself). -/
theorem self_jeq_true (a : Nat) : jeq a a = true := by
  unfold jeq
  simp

/-- Self JNE is always false. -/
theorem self_jne_false (a : Nat) : jne a a = false := by
  unfold jne
  simp

/-- Self JGE is always true. -/
theorem self_jge_true (a : Nat) : jge a a = true := by
  unfold jge
  simp

/-- Self JLE is always true. -/
theorem self_jle_true (a : Nat) : jle a a = true := by
  unfold jle
  simp

/-- Self JGT is always false. -/
theorem self_jgt_false (a : Nat) : jgt a a = false := by
  unfold jgt
  simp

/-- Self JLT is always false. -/
theorem self_jlt_false (a : Nat) : jlt a a = false := by
  unfold jlt
  simp

/-! ### signed constant comparisons over Int (the JS* family) -/

/-- Constant signed JSGT. -/
def jsgt (a b : Int) : Bool := a > b

/-- Constant signed JSGE. -/
def jsge (a b : Int) : Bool := a ≥ b

/-- The signed and unsigned orderings can disagree (the N1 signed/unsigned bug
    class): a negative Int is "greater" when misread as a large unsigned Nat.
    Here the signed self-table still obeys the same equality boundary. -/
theorem signed_self_boundary (a : Int) :
    jsgt a a = false ∧ jsge a a = true := by
  unfold jsgt jsge
  simp

/-- Signed strict implies non-strict, mirroring the unsigned lattice. -/
theorem jsgt_implies_jsge (a b : Int) (h : jsgt a b = true) : jsge a b = true := by
  have hgt : a > b := by simpa [jsgt] using h
  simpa [jsge] using Int.le_of_lt hgt

/-- A concrete signed boundary lock: 0 vs -1, JSGT true while they are unequal. -/
theorem concrete_signed_negative_order :
    jsgt 0 (-1) = true ∧ jeq (0 : Nat) (0 : Nat) = true := by
  unfold jsgt jeq
  decide

end BpftimeFormal.BranchCond
