/-
  BpftimeFormal.MemArgValidation - the verifier's static validation of helper
  memory-argument offset/size (the load-time preconditions behind the runtime
  helper bounds).

  Source audit:
  results/linux-kernel-findings/kernel-verifier-mem-arg-validation-audit.md
  (negative; kernel/bpf/verifier.c __check_mem_access /
  check_mem_region_access / the OR_ZERO derivation). This is orthogonal to Mem,
  which models the runtime probe_read page-boundary arithmetic in BitVec: here
  the axis is the verifier deciding at load time whether a helper memory argument
  is provably in bounds, so a verified program cannot even construct an
  out-of-bounds helper argument.

  The audited predicate __check_mem_access accepts only when
    off >= 0 AND size_ok AND (u64)off + size <= mem_size,
  where size_ok = size > 0 OR (size == 0 AND zero_size_allowed), and
  zero_size_allowed holds only for the *_OR_ZERO arg types. The variable-offset
  envelope separately requires the symbolic minimum to be non-negative and the
  maximum offset to stay below BPF_MAX_VAR_OFF. We prove each rejection class
  (negative offset, size-zero type mismatch, end overflow), the accepted
  in-bounds case, and the OR_ZERO end-to-end consistency. BTF type resolution and
  the rest of the 24k-line verifier are out of scope per the audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemArgValidation

/-! ### arg type and the zero-size derivation -/

/-- The two memory-size argument classes that differ only on whether size == 0
    is legal. -/
inductive MemArgType where
  | memSize : MemArgType
  | memSizeOrZero : MemArgType
deriving DecidableEq

/-- zero_size_allowed = btf || base_type == ARG_*_SIZE_OR_ZERO. For these two
    non-BTF classes only the OR_ZERO variant admits a zero length. -/
def zeroSizeAllowed : MemArgType → Bool
  | MemArgType.memSize => false
  | MemArgType.memSizeOrZero => true

theorem plain_type_rejects_zero_size_flag :
    zeroSizeAllowed MemArgType.memSize = false := by
  simp [zeroSizeAllowed]

theorem or_zero_type_allows_zero_size_flag :
    zeroSizeAllowed MemArgType.memSizeOrZero = true := by
  simp [zeroSizeAllowed]

/-! ### the per-access size_ok and the full mem-access predicate -/

/-- size_ok = size > 0 or (size == 0 and the arg type permits zero). -/
def sizeOk (size : Nat) (zeroAllowed : Bool) : Bool :=
  0 < size || (size == 0 && zeroAllowed)

/-- BPF_MAX_VAR_OFF, the ceiling for a symbolic variable offset. -/
def bpfMaxVarOff : Nat := 16384

/-- __check_mem_access: non-negative offset, an acceptable size, and the end
    address off + size inside the declared mem_size. The offset is signed (Int) so
    the explicit off >= 0 rejection is observable. -/
def memAccessOk (off : Int) (size memSize : Nat) (zeroAllowed : Bool) : Bool :=
  (0 ≤ off) && sizeOk size zeroAllowed &&
    (off + (size : Int) ≤ (memSize : Int))

/-! ### rejection class 1: a negative offset is always rejected -/

theorem negative_offset_rejected (size memSize : Nat) (zeroAllowed : Bool) :
    memAccessOk (-1) size memSize zeroAllowed = false := by
  simp [memAccessOk]

theorem any_negative_offset_rejected (off : Int) (size memSize : Nat)
    (zeroAllowed : Bool) (h : off < 0) :
    memAccessOk off size memSize zeroAllowed = false := by
  have hneg : ¬ (0 ≤ off) := by omega
  simp [memAccessOk, hneg]

/-! ### rejection class 2: size zero depends on the arg type -/

theorem zero_size_plain_type_rejected (memSize : Nat) :
    memAccessOk 0 0 memSize (zeroSizeAllowed MemArgType.memSize) = false := by
  simp [memAccessOk, sizeOk, zeroSizeAllowed]

theorem zero_size_or_zero_type_accepted (memSize : Nat) (_h : 0 < memSize) :
    memAccessOk 0 0 memSize (zeroSizeAllowed MemArgType.memSizeOrZero) = true := by
  simp [memAccessOk, sizeOk, zeroSizeAllowed]
  <;> omega

/-- A positive size satisfies size_ok for either arg type. -/
theorem positive_size_always_size_ok (size : Nat) (h : 0 < size)
    (zeroAllowed : Bool) :
    sizeOk size zeroAllowed = true := by
  simp [sizeOk, h]

/-! ### rejection class 3: end overflow off + size > mem_size -/

theorem end_overflow_rejected :
    memAccessOk 4 8 10 true = false := by
  simp [memAccessOk, sizeOk]

theorem end_overflow_general (off : Int) (size memSize : Nat)
    (h : (memSize : Int) < off + (size : Int)) (_hnonneg : 0 ≤ off)
    (hsize : 0 < size) :
    memAccessOk off size memSize true = false := by
  simp [memAccessOk, sizeOk, hsize]
  omega

/-! ### the accepted in-bounds case -/

theorem in_bounds_access_accepted :
    memAccessOk 2 4 8 true = true := by
  simp [memAccessOk, sizeOk]

/-! ### the variable-offset envelope -/

/-- check_mem_region_access: the symbolic minimum must be non-negative and the
    maximum offset must stay under BPF_MAX_VAR_OFF before any runtime address
    arithmetic. -/
def envelopeOk (minOff maxOff : Int) : Bool :=
  (0 ≤ minOff) && (maxOff < (bpfMaxVarOff : Int))

theorem envelope_rejects_negative_min (maxOff : Int) :
    envelopeOk (-1) maxOff = false := by
  simp [envelopeOk]

theorem envelope_rejects_unbounded_max (minOff : Int) (_h : 0 ≤ minOff) :
    envelopeOk minOff (bpfMaxVarOff : Int) = false := by
  simp [envelopeOk, bpfMaxVarOff]
  <;> omega

theorem envelope_accepts_bounded (minOff maxOff : Int)
    (hlo : 0 ≤ minOff) (hhi : maxOff < (bpfMaxVarOff : Int)) :
    envelopeOk minOff maxOff = true := by
  simp [envelopeOk, hlo, hhi]

/-! ### static-to-runtime OR_ZERO consistency -/

/-- The verifier admits size zero only for OR_ZERO; the matching runtime helper
    treats an admitted zero length as a no-op success, so both ends agree on the
    set of legal (type, size) pairs. -/
theorem zero_admitted_exactly_for_or_zero (argType : MemArgType) :
    sizeOk 0 (zeroSizeAllowed argType) = true ↔
      argType = MemArgType.memSizeOrZero := by
  cases argType <;> simp [sizeOk, zeroSizeAllowed]

/-! ### concrete locks -/

theorem concrete_access_grid :
    memAccessOk 0 4 8 true = true ∧
    memAccessOk 0 0 8 false = false ∧
    memAccessOk 0 0 8 true = true ∧
    memAccessOk (-5) 4 8 true = false ∧
    memAccessOk 7 1 8 true = true ∧
    memAccessOk 8 1 8 true = false := by
  decide

end BpftimeFormal.MemArgValidation
