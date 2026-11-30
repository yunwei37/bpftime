/-
  BpftimeFormal.NotInitPtr — register-type classification that keeps
  NOT_INIT out of the scalar stack-read path (verifier __is_pointer_value fix
  bbe2012ece4a; audited in
  results/linux-kernel-findings/notinit-pointer-classification-fix-audit.md,
  all 30 register types enumerated, the only pre/post divergence is NOT_INIT).

  check_stack_read_fixed_off uses the "is this a pointer-like register?"
  predicate to decide whether a spilled register may take the scalar stack-slot
  read path. The regressed helper is_pointer_regtype explicitly excluded
  NOT_INIT (t != SCALAR && t != NOT_INIT), but mark_reg_invalid puts spilled
  registers into NOT_INIT; treating such a slot as a readable scalar let the
  verifier read uninitialized (or pointer-bearing) stack memory. The fix
  restores the predicate to type != SCALAR_VALUE, so NOT_INIT is classified
  pointer-like again and rejected from the scalar path. This module models the
  register-type universe as an inductive classification and proves the fixed
  predicate: only SCALAR_VALUE is non-pointer-like, NOT_INIT is pointer-like
  and thus unreadable as a scalar, and the real pointer types are unaffected.
  The full 30-type C enum sweep is owned by the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.NotInitPtr

/-! ### register type classification (the safety-relevant partition) -/

/--
  The verifier register types reduced to the three classes the predicate
  distinguishes. The 30 concrete bpf_reg_type values fall into exactly these:
  a readable scalar, an uninitialized NOT_INIT slot, or a real pointer type.
-/
inductive RegType where
  | scalar : RegType
  | notInit : RegType
  | pointer : RegType
deriving DecidableEq

/--
  The FIXED predicate __is_pointer_value: every type except SCALAR_VALUE is
  pointer-like. This is the one-line restored condition.
-/
def isPointerLike : RegType → Bool
  | RegType.scalar => false
  | RegType.notInit => true
  | RegType.pointer => true

/--
  The REGRESSED predicate is_pointer_regtype: NOT_INIT is wrongly excluded
  along with SCALAR_VALUE.
-/
def regressedPointerLike : RegType → Bool
  | RegType.scalar => false
  | RegType.notInit => false
  | RegType.pointer => true

/-! ### the fixed predicate rules -/

/-- A scalar is the only non-pointer-like type (N2). -/
theorem scalar_not_pointer_like :
    isPointerLike RegType.scalar = false := rfl

/-- NOT_INIT is classified pointer-like by the fix (N1), so it cannot take the
    scalar read path. -/
theorem not_init_is_pointer_like :
    isPointerLike RegType.notInit = true := rfl

/-- A real pointer type is pointer-like (N4, no regression). -/
theorem pointer_is_pointer_like :
    isPointerLike RegType.pointer = true := rfl

/-- The classification is exhaustive: every register type is one of the three
    classes. -/
theorem regtype_partition (t : RegType) :
    t = RegType.scalar ∨ t = RegType.notInit ∨ t = RegType.pointer := by
  cases t <;> simp

/-! ### NOT_INIT must not be read as a scalar -/

/-- A scalar stack-slot read is allowed only for a non-pointer-like (scalar)
    register. -/
def scalarReadAllowed (t : RegType) : Prop :=
  isPointerLike t = false

/-- NOT_INIT never passes the scalar-read gate (the core safety property). -/
theorem not_init_scalar_read_denied :
    ¬ scalarReadAllowed RegType.notInit := by
  unfold scalarReadAllowed
  rw [not_init_is_pointer_like]
  <;> simp

/-- A genuine scalar does pass the scalar-read gate. -/
theorem scalar_read_allowed_for_scalar :
    scalarReadAllowed RegType.scalar := by
  unfold scalarReadAllowed
  exact scalar_not_pointer_like

/-- A pointer never takes the scalar-read path. -/
theorem pointer_scalar_read_denied :
    ¬ scalarReadAllowed RegType.pointer := by
  unfold scalarReadAllowed
  rw [pointer_is_pointer_like] <;> simp

/-! ### the only pre/post divergence is NOT_INIT (N3) -/

/-- The two predicates agree on SCALAR_VALUE. -/
theorem agree_on_scalar :
    isPointerLike RegType.scalar = regressedPointerLike RegType.scalar := by
  simp [isPointerLike, regressedPointerLike]

/-- The two predicates agree on a real pointer. -/
theorem agree_on_pointer :
    isPointerLike RegType.pointer = regressedPointerLike RegType.pointer := by
  simp [isPointerLike, regressedPointerLike]

/-- The two predicates diverge exactly on NOT_INIT: fixed says pointer-like,
    regressed says non-pointer-like. -/
theorem diverge_only_on_not_init :
    isPointerLike RegType.notInit = true ∧
    regressedPointerLike RegType.notInit = false := by
  simp [isPointerLike, regressedPointerLike]

/-- The regressed predicate is the one that wrongly admits NOT_INIT to the
    scalar path, which the fix closes. -/
theorem regression_admits_uninit_scalar_read :
    regressedPointerLike RegType.notInit = false := by
  simp [regressedPointerLike]

/-! ### monotonicity: invalidation moves a register to NOT_INIT, never back silently -/

/-- mark_reg_invalid forces a register into the NOT_INIT class. -/
def markInvalid : RegType → RegType
  | _ => RegType.notInit

/-- Any invalidated register lands on NOT_INIT. -/
theorem invalidation_yields_not_init (t : RegType) :
    markInvalid t = RegType.notInit := by
  cases t <;> rfl

/-- An invalidated register is therefore always denied the scalar read. -/
theorem invalidated_register_unreadable (t : RegType) :
    ¬ scalarReadAllowed (markInvalid t) := by
  rw [invalidation_yields_not_init t]
  exact not_init_scalar_read_denied

end BpftimeFormal.NotInitPtr
