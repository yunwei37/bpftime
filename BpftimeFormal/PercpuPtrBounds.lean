/-
  BpftimeFormal.PercpuPtrBounds - the cpu-index bound in front of the per-cpu
  offset table for bpf_per_cpu_ptr / bpf_this_cpu_ptr.

  Source audit:
  results/linux-kernel-findings/kernel-helpers-percpu-ptr-bounds-audit.md
  (negative, tenth CBMC triad). bpf_per_cpu_ptr returns NULL when cpu >=
  nr_cpu_ids and otherwise resolves base + __per_cpu_offset[cpu]; the offset
  table has exactly nr_cpu_ids entries, so a bound-checked cpu can never index
  it out of range. cpu is u32, so there is no negative-index case.
  bpf_this_cpu_ptr takes no cpu argument: the current cpu id is by construction
  below nr_cpu_ids, so it needs no check and is never NULL. The verifier's
  per-cpu-base validity is a stated precondition and is not re-checked here.

  The CBMC triad shows two independent controls: removing the range check breaks
  the NULL rejection while keeping the offset arithmetic, whereas an off-by-one
  offset index keeps rejection correct but breaks the in-range guarantee. We
  prove both controls and their independence in Lean. No Lean module previously
  covered this helper.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PercpuPtrBounds

/-! ### the per-cpu pointer resolution and its bound -/

/-- A cpu index is in range exactly when it is strictly below nr_cpu_ids. The
    index is a natural number (the helper argument is u32), so the negative
    case is absent by type. -/
def cpuInRange (cpu nrCpuIds : Nat) : Bool :=
  cpu < nrCpuIds

/-- The result of resolving a per-cpu pointer: either NULL (out of range) or a
    valid pointer carrying the offset-table index to use. -/
inductive PtrResult where
  | null : PtrResult
  | valid : Nat → PtrResult
deriving DecidableEq

/-- bpf_per_cpu_ptr: reject an out-of-range cpu with NULL; otherwise hand the
    cpu straight to the offset table as the index. -/
def resolvePerCpuPtr (cpu nrCpuIds : Nat) : PtrResult :=
  if cpuInRange cpu nrCpuIds then
    PtrResult.valid cpu
  else
    PtrResult.null

/-! ### the rejection contract: NULL exactly when out of range -/

/-- An out-of-range cpu resolves to NULL. -/
theorem oor_returns_null (cpu nrCpuIds : Nat) (h : cpu ≥ nrCpuIds) :
    resolvePerCpuPtr cpu nrCpuIds = PtrResult.null := by
  have hb : cpuInRange cpu nrCpuIds = false := by
    unfold cpuInRange; simp; omega
  unfold resolvePerCpuPtr
  rw [hb]; simp

/-- An in-range cpu resolves to a valid (non-NULL) pointer. -/
theorem in_range_returns_valid (cpu nrCpuIds : Nat) (h : cpu < nrCpuIds) :
    resolvePerCpuPtr cpu nrCpuIds = PtrResult.valid cpu := by
  have hb : cpuInRange cpu nrCpuIds = true := by
    unfold cpuInRange; simp; omega
  unfold resolvePerCpuPtr
  rw [hb]; simp

/-- The result is NULL if and only if the cpu is out of range: the rejection is
    both necessary and sufficient (no spurious NULL, no missed rejection). -/
theorem null_iff_oor (cpu nrCpuIds : Nat) :
    resolvePerCpuPtr cpu nrCpuIds = PtrResult.null ↔ ¬ cpu < nrCpuIds := by
  constructor
  · intro h
    by_cases hc : cpu < nrCpuIds
    · rw [in_range_returns_valid cpu nrCpuIds hc] at h
      contradiction
    · exact hc
  · intro h
    exact oor_returns_null cpu nrCpuIds (by omega)

/-- The boundary cpu == nr_cpu_ids is rejected: the table has indices
    0..nr_cpu_ids-1, so the equal value is already out of range. -/
theorem boundary_value_rejected (nrCpuIds : Nat) :
    resolvePerCpuPtr nrCpuIds nrCpuIds = PtrResult.null :=
  oor_returns_null nrCpuIds nrCpuIds (by omega)

/-! ### the offset-arithmetic control: a valid index is always in table range -/

/-- Every valid result carries an index strictly inside the offset table. -/
theorem valid_index_in_table_range (cpu nrCpuIds idx : Nat)
    (h : resolvePerCpuPtr cpu nrCpuIds = PtrResult.valid idx) :
    idx < nrCpuIds := by
  unfold resolvePerCpuPtr cpuInRange at h
  split at h
  case isTrue hcond =>
    simp at hcond
    injection h with hi
    omega
  case isFalse _ => contradiction

/-- A valid result uses the cpu itself as the offset index (no hidden scaling or
    shift that could move the access out of the table). -/
theorem valid_index_equals_cpu (cpu nrCpuIds : Nat)
    (h : cpu < nrCpuIds) :
    resolvePerCpuPtr cpu nrCpuIds = PtrResult.valid cpu :=
  in_range_returns_valid cpu nrCpuIds h

/-! ### bpf_this_cpu_ptr: always in range, never NULL -/

/-- The current cpu is by construction a possible cpu, hence below nr_cpu_ids. -/
def currentCpuInRange (currentCpu nrCpuIds : Nat) : Prop :=
  currentCpu < nrCpuIds

/-- Given the structural fact that the current cpu is in range, this_cpu_ptr
    never returns NULL and needs no explicit bound check. -/
theorem this_cpu_never_null (currentCpu nrCpuIds : Nat)
    (h : currentCpuInRange currentCpu nrCpuIds) :
    resolvePerCpuPtr currentCpu nrCpuIds = PtrResult.valid currentCpu :=
  in_range_returns_valid currentCpu nrCpuIds h

/-! ### independence of the two controls (the non-vacuous gate) -/

/-- A variant with the range check removed lets an out-of-range cpu reach the
    table instead of returning NULL: it breaks the rejection contract. -/
def resolveNoCheck (cpu : Nat) : PtrResult := PtrResult.valid cpu

/-- An out-of-range cpu is no longer rejected once the check is gone. -/
theorem no_check_breaks_rejection (cpu nrCpuIds : Nat) (h : cpu ≥ nrCpuIds) :
    resolveNoCheck cpu = PtrResult.valid cpu ∧
    resolvePerCpuPtr cpu nrCpuIds = PtrResult.null := by
  exact ⟨rfl, oor_returns_null cpu nrCpuIds h⟩

/-- A variant that keeps the check but offsets the index by one: rejection is
    still correct, but a valid cpu can now address one slot past the table. -/
def resolveOffByOne (cpu nrCpuIds : Nat) : PtrResult :=
  if cpuInRange cpu nrCpuIds then
    PtrResult.valid (cpu + 1)
  else
    PtrResult.null

/-- The off-by-one variant still rejects an out-of-range cpu (rejection control
    intact) ... -/
theorem off_by_one_keeps_rejection (cpu nrCpuIds : Nat) (h : cpu ≥ nrCpuIds) :
    resolveOffByOne cpu nrCpuIds = PtrResult.null := by
  have hb : cpuInRange cpu nrCpuIds = false := by
    unfold cpuInRange; simp; omega
  unfold resolveOffByOne
  rw [hb]; simp

/-- ... while the last valid cpu now yields an index equal to nr_cpu_ids, which
    is outside the table: the offset-arithmetic control is independently broken. -/
theorem off_by_one_breaks_offset (nrCpuIds : Nat) (hpos : 0 < nrCpuIds) :
    resolveOffByOne (nrCpuIds - 1) nrCpuIds = PtrResult.valid nrCpuIds ∧
    ¬ nrCpuIds < nrCpuIds := by
  have hlast : nrCpuIds - 1 < nrCpuIds := by omega
  have hb : cpuInRange (nrCpuIds - 1) nrCpuIds = true := by
    unfold cpuInRange; simp; omega
  constructor
  · unfold resolveOffByOne
    rw [hb]
    simp
    have heq : (nrCpuIds - 1) + 1 = nrCpuIds := by omega
    rw [heq]
  · omega

/-! ### concrete locks -/

/-- On a 4-cpu machine: cpus 0..3 resolve to their own index, cpu 4 is the
    rejected boundary, and cpu 9 is also NULL. -/
theorem concrete_four_cpu_machine :
    resolvePerCpuPtr 0 4 = PtrResult.valid 0 ∧
    resolvePerCpuPtr 3 4 = PtrResult.valid 3 ∧
    resolvePerCpuPtr 4 4 = PtrResult.null ∧
    resolvePerCpuPtr 9 4 = PtrResult.null := by
  decide

/-- The current cpu on that machine (cpu 2) is never NULL. -/
theorem concrete_this_cpu :
    resolvePerCpuPtr 2 4 = PtrResult.valid 2 := by decide

end BpftimeFormal.PercpuPtrBounds
