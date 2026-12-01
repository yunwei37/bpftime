/-
  BpftimeFormal.StrncmpEquivalence - unbounded equivalence and order-symmetry
  laws for the kernel bpf_strncmp helper comparison.

  StrncmpContract pins the unsigned byte boundaries with concrete decide locks
  and the empty/zero-length structural cases, but it has no theorem that holds
  for strings of ARBITRARY length. This module closes that gap with List/Nat
  double induction over the real strncmp definition:

    * reflexivity: every byte list compares equal to itself at every bound;
    * flipCmp swaps lt/gt and fixes eq, with an involution law;
    * symmetry: swapping the operands flips the verdict, covering the asymmetric
      empty-vs-cons and NUL-vs-nonzero branches as well as the recursive
      equal-prefix case;
    * equality is therefore a symmetric relation.

  All structural laws are fully unbounded proofs (no decide on the induction);
  only representative values use decide locks. No bitwise reasoning, no Mathlib
  import, no mock. The tedious NUL/ordering decision tree is required because
  strncmp treats NUL and the empty list asymmetrically on each operand side.
-/

import BpftimeFormal.EbpfSpec
import BpftimeFormal.StrncmpContract

namespace BpftimeFormal.StrncmpEquivalence

open BpftimeFormal.StrncmpContract

/-- Swap the two strict verdicts; equality is fixed. -/
def flipCmp : Cmp → Cmp
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

/-- Flipping twice is the identity. -/
theorem flip_involution (c : Cmp) : flipCmp (flipCmp c) = c := by
  cases c <;> rfl

/-- Any byte list compares equal to itself at any bound, by double induction on
    the list structure and the comparison bound. -/
theorem strncmp_self_eq (s : List Nat) : ∀ (n : Nat), strncmp s s n = .eq := by
  induction s with
  | nil =>
      intro n
      exact strncmp_empty_eq n
  | cons a as' ih =>
      intro n
      cases n with
      | zero => unfold strncmp <;> rfl
      | succ k =>
          by_cases hNul : a = NUL
          · simp [strncmp, hNul, NUL]
          · have hnz : a ≠ 0 := by simp [NUL] at hNul <;> exact hNul
            simp [strncmp, NUL, Nat.lt_irrefl]
            intro _
            rw [ite_eq_right hnz, ite_eq_right hnz]
            exact ih k

/-- At bound zero both verdicts are eq, so symmetry holds for any operands. -/
theorem zero_len_symmetric (s1 s2 : List Nat) :
    strncmp s2 s1 0 = flipCmp (strncmp s1 s2 0) := by
  simp [strncmp, flipCmp]

/-- Swapping the two strings swaps lt and gt; eq stays eq. Unbounded double
    induction; the leaf cases split on NUL and the byte ordering. -/
theorem strncmp_symmetric (s1 s2 : List Nat) :
    ∀ (n : Nat), strncmp s2 s1 n = flipCmp (strncmp s1 s2 n) := by
  induction s1 generalizing s2 with
  | nil =>
      intro n
      cases s2 with
      | nil => rw [strncmp_empty_eq] <;> rfl
      | cons b bs =>
          cases n with
          | zero => simp [strncmp, flipCmp]
          | succ k =>
              by_cases hb : b = NUL
              · simp [strncmp, flipCmp, NUL, hb]
              · have hbnz : b ≠ 0 := by simp [NUL] at hb <;> exact hb
                simp [strncmp, flipCmp, NUL, hbnz]
  | cons a as' ih =>
      intro n
      cases s2 with
      | nil =>
          cases n with
          | zero => simp [strncmp, flipCmp]
          | succ k =>
              by_cases ha : a = NUL
              · simp [strncmp, flipCmp, NUL, ha]
              · have hanz : a ≠ 0 := by simp [NUL] at ha <;> exact ha
                simp [strncmp, flipCmp, NUL, hanz]
      | cons b bs =>
          cases n with
          | zero => simp [strncmp, flipCmp]
          | succ k =>
              by_cases ha : a = NUL
              · by_cases hb : b = NUL
                · simp [strncmp, flipCmp, NUL, ha, hb]
                · have hbnz : b ≠ 0 := by simp [NUL] at hb <;> exact hb
                  simp [strncmp, flipCmp, NUL, ha, hbnz]
              · have hanz : a ≠ 0 := by simp [NUL] at ha <;> exact ha
                by_cases hb : b = NUL
                · simp [strncmp, flipCmp, NUL, hanz, hb]
                · have hbnz : b ≠ 0 := by simp [NUL] at hb <;> exact hb
                  by_cases hlt : a < b
                  · have hale : a ≤ b := Nat.le_of_lt hlt
                    simp [strncmp, flipCmp, NUL, hanz, hbnz, hlt, hale]
                  · by_cases hgt : a > b
                    · simp [strncmp, flipCmp, NUL, hanz, hbnz, hgt, hlt]
                    · have heq : a = b := by omega
                      simp [strncmp, flipCmp, NUL, hbnz, heq, Nat.lt_irrefl]
                      exact ih bs k

/-- Equality of comparison is symmetric: if one direction reports eq, the
    reversed direction does too. -/
theorem eq_is_symmetric (s1 s2 : List Nat) (n : Nat)
    (h : strncmp s1 s2 n = .eq) : strncmp s2 s1 n = .eq := by
  rw [strncmp_symmetric s1 s2 n, h]
  rfl

/-! ### representative decide locks -/

theorem concrete_self_eq_lock :
    strncmp [1, 2, 3] [1, 2, 3] 3 = .eq ∧
    strncmp [0x41, 0x42] [0x41, 0x42] 2 = .eq := by decide

theorem concrete_symmetric_verdict_lock :
    strncmp [1] [2] 1 = .lt ∧
    strncmp [2] [1] 1 = .gt ∧
    flipCmp .lt = .gt ∧
    flipCmp .gt = .lt := by decide

end BpftimeFormal.StrncmpEquivalence
