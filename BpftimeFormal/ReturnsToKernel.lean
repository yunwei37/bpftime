/-
  BpftimeFormal.ReturnsToKernel - the internal decision structure of the two
  struct_ops refleak-fix helper predicates, which StructOpsRefLeak treats as
  opaque booleans.

  Source audit:
  results/linux-kernel-findings/structops-refleak-fix-audit.md (section 2).
  The fix introduces two pure decision helpers:
    st_ops_returns_ptr(prog): the program is struct_ops AND its mounted operator
      prototype returns a pointer;
    returns_to_kernel(state): NOT an async callback AND (the callers are known
      OR the program is in an exception callback) - i.e. the value really leaves
      frame 0 back to the program's caller.
  StructOpsRefLeak models the top-level five-condition conjunction with these
  as atomic inputs; this module opens up the two helpers themselves and pins
  their nested AND/OR truth structure. The BTF type resolution behind the
  operator prototype stays a boolean input (documented audit gap), and no live
  reference counting is attempted.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ReturnsToKernel

/-! ### st_ops_returns_ptr: a conjunction of program kind and operator shape -/

/-- The program is a struct_ops program. -/
def IsStructOps (b : Bool) : Bool := b

/-- The mounted operator's prototype returns a pointer. -/
def OperatorReturnsPtr (b : Bool) : Bool := b

/-- st_ops_returns_ptr holds only when both the kind and the operator shape
    agree. -/
def stOpsReturnsPtr (isStructOps operatorReturnsPtr : Bool) : Bool :=
  isStructOps && operatorReturnsPtr

/-- A non-struct_ops program never satisfies the predicate even if its operator
    looks pointer-returning. -/
theorem non_struct_ops_never (operatorReturnsPtr : Bool) :
    stOpsReturnsPtr false operatorReturnsPtr = false := by
  simp [stOpsReturnsPtr]

/-- A struct_ops program with a non-pointer operator does not qualify. -/
theorem pointer_operator_required (isStructOps : Bool) :
    stOpsReturnsPtr isStructOps false = false := by
  cases isStructOps <;> simp [stOpsReturnsPtr]

/-- Both inputs are necessary and together sufficient. -/
theorem st_ops_ptr_iff_both (isStructOps operatorReturnsPtr : Bool) :
    stOpsReturnsPtr isStructOps operatorReturnsPtr = true ↔
      isStructOps = true ∧ operatorReturnsPtr = true := by
  simp [stOpsReturnsPtr]

/-! ### returns_to_kernel: NOT async AND (known callers OR exception callback) -/

/-- The exit is an async callback whose value does not return synchronously. -/
def AsyncCallback (b : Bool) : Bool := b

/-- The caller frames are known (the value provably leaves frame 0). -/
def CallersKnown (b : Bool) : Bool := b

/-- The program runs inside an exception callback. -/
def InExceptionCallback (b : Bool) : Bool := b

/-- returns_to_kernel: not an async callback, and either the callers are known
    or the program is in an exception callback. -/
def returnsToKernel
    (asyncCallback callersKnown inExceptionCallback : Bool) : Bool :=
  (!asyncCallback) && (callersKnown || inExceptionCallback)

/-- An async exit never returns to the kernel regardless of the other two
    inputs: the async flag alone forces the predicate false. -/
theorem async_never_returns (callersKnown inExceptionCallback : Bool) :
    returnsToKernel true callersKnown inExceptionCallback = false := by
  simp [returnsToKernel]

/-- A synchronous exit with known callers returns to the kernel whether or not
    it is an exception callback. -/
theorem sync_known_callers_returns (inExceptionCallback : Bool) :
    returnsToKernel false true inExceptionCallback = true := by
  simp [returnsToKernel]

/-- A synchronous exception callback returns to the kernel even when the
    callers are not otherwise known. -/
theorem sync_exception_callback_returns (callersKnown : Bool) :
    returnsToKernel false callersKnown true = true := by
  cases callersKnown <;> simp [returnsToKernel]

/-- A synchronous exit that has neither known callers nor an exception callback
    cannot prove the value leaves frame 0, so the predicate is false. -/
theorem sync_no_caller_no_exception_blocked :
    returnsToKernel false false false = false := by
  simp [returnsToKernel]

/-- The inner disjunction: either disjunct alone satisfies the caller/exception
    requirement, so the two are interchangeable for a synchronous program. -/
theorem caller_or_exception_disjunction
    (callersKnown inExceptionCallback : Bool) :
    returnsToKernel false callersKnown inExceptionCallback =
      (callersKnown || inExceptionCallback) := by
  simp [returnsToKernel]

/-- Full characterization: returns_to_kernel is true exactly for the four
    synchronous combinations where at least one of callers/exception holds; all
    four async combinations and the sync/both-false combination are false. -/
theorem returns_to_kernel_truth_table
    (asyncCallback callersKnown inExceptionCallback : Bool) :
    returnsToKernel asyncCallback callersKnown inExceptionCallback = true ↔
      asyncCallback = false ∧
        (callersKnown = true ∨ inExceptionCallback = true) := by
  simp [returnsToKernel]

/-! ### the helper feeds the top-level retention gate -/

/-- When returns_to_kernel is false, the struct_ops retention conjunction
    (StructOpsRefLeak) cannot hold, even if every other condition is satisfied:
    a value that does not leave frame 0 may not retain the reference. -/
theorem no_kernel_return_blocks_retention
    (asyncCallback callersKnown inExceptionCallback : Bool)
    (nonException isExitInsn ptrOperator frameZero : Bool)
    (h : returnsToKernel asyncCallback callersKnown inExceptionCallback = false) :
    (nonException && isExitInsn && ptrOperator &&
       (returnsToKernel asyncCallback callersKnown inExceptionCallback) &&
       frameZero) = false := by
  rw [h]
  simp

/-! ### concrete locks -/

/-- An async callback with both caller knowledge and an exception context still
    fails: the async flag dominates. -/
theorem concrete_async_dominates :
    returnsToKernel true true true = false := by
  simp [returnsToKernel]

/-- The single synchronous combination with neither signal is blocked; the
    other three synchronous combinations return to the kernel. -/
theorem concrete_sync_combos :
    returnsToKernel false false false = false ∧
    returnsToKernel false true false = true ∧
    returnsToKernel false false true = true ∧
    returnsToKernel false true true = true := by
  simp [returnsToKernel]

end BpftimeFormal.ReturnsToKernel
