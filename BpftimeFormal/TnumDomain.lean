/-
  BpftimeFormal.TnumDomain — abstract-interpretation soundness contract for the
  BPF verifier tri-state number (tnum) domain (kernel/bpf/tnum.c; soundness
  machine-checked across bit widths 3..6 in results/tnum-*-soundness-audit-*.md,
  including the master tnum_union over-approximation and tnum_mul rewrite).

  A tnum abstracts a set of possible concrete values. The verifier is sound only
  if every abstract transfer over-approximates the concrete operation: any value
  that may enter an abstract state must still be represented in the state after
  the transfer. The exhaustive harness checks this against an independent
  set-membership oracle for the actual bitwise formulas (add/sub/and/or/xor/
  shift/mul/neg/union) on concrete bit patterns; general Nat bitwise absorption
  is not expressible in core Lean's sparse bitwise theory, so this module proves
  the set-semantic soundness CONTRACT itself — inclusion order, the least-upper-
  bound duty of tnum_union, and transfer soundness — together with the canonical
  (value & mask == 0) edge cases and concrete bit-pattern locks. It does not
  re-derive the C bit-twiddling, which the bounded harness owns.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.TnumDomain

/-! ### concrete bit representation: canonical form and constant membership -/

/-- Kernel canonical-form invariant: a bit is never both known-one and unknown. -/
def canonical (value mask : Nat) : Prop := (value &&& mask) = 0

/-- Kernel membership predicate: x is represented by (value, mask) when all
    non-unknown bits of x equal the known value bits. -/
def member (x value mask : Nat) : Prop :=
  (x ||| mask) = (value ||| mask)

/-- A constant tnum (empty unknown mask) is canonical for any known value. -/
theorem const_is_canonical (value : Nat) : canonical value 0 := by
  simp [canonical]

/-- A fully unknown tnum (no known-one bits) is canonical for any mask. -/
theorem unknown_is_canonical (mask : Nat) : canonical 0 mask := by
  simp [canonical]

/-- A constant tnum contains exactly its single known value. -/
theorem const_membership_exact (x value : Nat) :
    member x value 0 ↔ x = value := by
  unfold member
  simp

/-- The known value itself is always a member of its constant tnum. -/
theorem const_contains_its_value (value : Nat) : member value value 0 :=
  (const_membership_exact value value).mpr rfl

/-- Concrete W=3 lock: each value under 2^3 is a member of the full-unknown
    tnum (value=0, mask=7); decided on the actual bitwise membership. -/
theorem full_unknown_w3_membership :
    member 0 0 7 ∧ member 1 0 7 ∧ member 2 0 7 ∧ member 3 0 7 ∧
    member 4 0 7 ∧ member 5 0 7 ∧ member 6 0 7 ∧ member 7 0 7 := by
  unfold member
  decide
/-- Concrete W=3 lock: the canonical invariant holds for representative
    (value, mask) pairs the verifier actually produces. -/
theorem canonical_w3_examples :
    canonical 0 7 ∧ canonical 5 2 ∧ canonical 5 0 ∧ canonical 0 0 := by
  simp [canonical]
  <;> decide

/-! ### abstract set domain and the over-approximation order -/

/-- An abstract state is the set (predicate) of concrete values it may represent. -/
def AbsState := Nat → Prop

/-- Abstract inclusion: A over-approximates B when every B member is an A member. -/
def leState (A B : AbsState) : Prop := ∀ x, B x → A x

/-- The singleton abstract state for a single known concrete value. -/
def constState (c : Nat) : AbsState := fun x => x = c

/-- A width-bounded unknown state: every value below 2^widthBits. -/
def boundedUnknown (widthBits : Nat) : AbsState :=
  fun x => x < 2 ^ widthBits

/-- The top state: represents every concrete value (maximal over-approximation). -/
def topState : AbsState := fun _ => True

/-- Abstract union (the set-semantic duty of kernel tnum_union). -/
def unionState (A B : AbsState) : AbsState := fun x => A x ∨ B x

/-- Inclusion is reflexive. -/
theorem leState_refl (A : AbsState) : leState A A := fun _ hx => hx

/-- Inclusion is transitive. -/
theorem leState_trans (A B C : AbsState)
    (hAB : leState A B) (hBC : leState B C) : leState A C := by
  intro x hcx
  exact hAB x (hBC x hcx)

/-- A constant state contains its value and nothing else. -/
theorem const_state_singleton (c x : Nat) : constState c x ↔ x = c := by
  unfold constState
  rfl

/-- The union over-approximates its left operand (the tnum_union soundness duty). -/
theorem union_contains_left (A B : AbsState) : leState (unionState A B) A := by
  intro x hx
  exact Or.inl hx

/-- The union over-approximates its right operand. -/
theorem union_contains_right (A B : AbsState) : leState (unionState A B) B := by
  intro x hx
  exact Or.inr hx

/-- Union is the least upper bound: any state containing both operands contains
    their union. -/
theorem union_least_upper_bound (A B C : AbsState)
    (hA : leState C A) (hB : leState C B) : leState C (unionState A B) := by
  intro x hx
  cases hx with
  | inl ha => exact hA x ha
  | inr hb => exact hB x hb

/-- A width-bounded unknown is contained in the top state. -/
theorem bounded_unknown_below_top (w : Nat) :
    leState topState (boundedUnknown w) := by
  intro x hx
  exact trivial

/-- Monotonicity of 2^exponent over Nat (local; the sparse core library has no
    ready-made pow-monotonicity lemma). -/
theorem pow2_mono : ∀ (a b : Nat), a ≤ b → 2 ^ a ≤ 2 ^ b := by
  intro a b
  induction b with
  | zero =>
    intro h
    have ha : a = 0 := by omega
    rw [ha]
    <;> simp
  | succ b ih =>
    intro h
    by_cases heq : a = b + 1
    · rw [heq]
      <;> exact Nat.le_refl (2 ^ (b + 1))
    · have hle : a ≤ b := by omega
      have ih2 : 2 ^ a ≤ 2 ^ b := ih hle
      have hstep : 2 ^ b ≤ 2 ^ (b + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.le_add_right (2 ^ b) (2 ^ b)
      exact Nat.le_trans ih2 hstep

/-- A wider bounded unknown over-approximates a narrower one. -/
theorem wider_unknown_over_approximates (w1 w2 : Nat) (h : w1 ≤ w2) :
    leState (boundedUnknown w2) (boundedUnknown w1) := by
  intro x hx
  unfold boundedUnknown
  have hpow : 2 ^ w1 ≤ 2 ^ w2 := pow2_mono w1 w2 h
  exact Nat.lt_of_lt_of_le hx hpow

/-! ### transfer soundness: abstract over-approximation of a concrete operation -/

/--
  An abstract transfer `f` is sound for a concrete operation `g` when, for every
  abstract state S and concrete x in S, applying g to x lands in f(S). This is
  the exact property the tnum harness verifies per operation against the set
  oracle (no false concrete value can escape the abstract result).
-/
def soundTransfer (f : AbsState → AbsState) (g : Nat → Nat) : Prop :=
  ∀ (S : AbsState) (x : Nat), S x → f S (g x)

/-- The identity transfer is sound for the identity concrete operation. -/
theorem identity_transfer_sound :
    soundTransfer (fun S => S) (fun x => x) := by
  intro _ x hx
  exact hx

/-- Mapping every abstract state to top is always a sound (maximally wide)
    transfer: no concrete result can escape the top state. -/
theorem to_top_transfer_sound (g : Nat → Nat) :
    soundTransfer (fun _ => topState) g := by
  intro _ _ _
  exact trivial

/--
  Soundness of a union-shaped transfer: if f maps each operand state to a state
  that contains the concrete result, then routing through the union still
  contains it. Over-approximation cannot lose a representable value.
-/
theorem union_transfer_preserves_soundness
    (fA fB : AbsState → AbsState) (g : Nat → Nat)
    (hA : soundTransfer fA g) (hB : soundTransfer fB g)
    (S : AbsState) (x : Nat) (hx : S x) :
    unionState (fA S) (fB S) (g x) ∧
    fA S (g x) ∧ fB S (g x) :=
  have ha : fA S (g x) := hA S x hx
  have hb : fB S (g x) := hB S x hx
  ⟨Or.inl ha, ha, hb⟩

/-- Widening the input state preserves a sound transfer's conclusion. -/
theorem sound_transfer_monotone_in_state (f : AbsState → AbsState) (g : Nat → Nat)
    (hs : soundTransfer f g) (A B : AbsState)
    (hle : leState A B) (x : Nat) (hbx : B x) : f A (g x) := by
  have hax : A x := hle x hbx
  exact hs A x hax

end BpftimeFormal.TnumDomain
