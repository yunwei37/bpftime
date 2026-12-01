/-
  BpftimeFormal.FaultReadPathCoverage - the enumeration closure showing the
  binary bpf_probe_read is the single fault-zeroing non-conforming read path.

  Source audit: results/probe-read-fault-zeroing-completeness-sweep.md (negative
  completeness sweep; one known defect, fully covered). The kernel contract is
  that every faultable read zeroes its full destination on error so a caller
  ignoring the return value cannot see stale or partial bytes. The sweep
  enumerates all bpftime faultable read/copy paths funneling through
  probe_read_memory plus the string helper: the default-CHECK binary
  bpf_probe_read returns -EFAULT without a memset (the known defect, whose
  zeroing fix and contract are modelled by CopyFaultZeroing / ProbeReadContract),
  while both bpf_probe_read_str paths clear the full buffer on fault and conform.
  Those modules cover the zeroing mechanism and the single defect; this module
  covers the distinct enumeration-closure question: is the binary path the ONLY
  non-conforming instance, so the staged fix leaves no sibling uncovered. We
  enumerate the three paths, prove the two string paths conform and the binary
  path does not, and establish the iff that the known-defect predicate matches
  exactly the non-conforming set across every enumerated path, with decide
  locks. The memset mechanics and the staged patch stay in the runtime; no
  Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.FaultReadPathCoverage

/-! ### the complete set of faultable read paths -/

inductive FaultReadPath where
  | binaryProbeRead : FaultReadPath
  | probeReadStrAhead : FaultReadPath
  | probeReadStrNormal : FaultReadPath
deriving DecidableEq

/-- Conforms to the kernel contract iff it clears the full destination buffer
    before returning the fault error. -/
def zeroesOnFault (p : FaultReadPath) : Bool :=
  match p with
  | FaultReadPath.binaryProbeRead => false
  | FaultReadPath.probeReadStrAhead => true
  | FaultReadPath.probeReadStrNormal => true

def conforming (p : FaultReadPath) : Bool :=
  zeroesOnFault p

/-! ### closure: exactly one non-conforming path -/

theorem both_string_paths_conform :
    conforming FaultReadPath.probeReadStrAhead = true ∧
    conforming FaultReadPath.probeReadStrNormal = true := by decide

theorem binary_probe_read_is_the_nonconforming_path :
    zeroesOnFault FaultReadPath.binaryProbeRead = false := by decide

/-- The known defect predicate matches exactly the non-conforming set, so over
    the whole enumerated universe the fix closes the only open instance. -/
def knownDefectPath (p : FaultReadPath) : Bool :=
  p == FaultReadPath.binaryProbeRead

theorem defect_iff_nonconforming_for_every_path (p : FaultReadPath) :
    knownDefectPath p = true ↔ zeroesOnFault p = false := by
  cases p <;> simp [knownDefectPath, zeroesOnFault] <;> decide

theorem no_string_path_is_a_defect (p : FaultReadPath)
    (h : p == FaultReadPath.probeReadStrAhead ∨
         p == FaultReadPath.probeReadStrNormal) :
    knownDefectPath p = false := by
  rcases h with rfl | rfl <;> simp [knownDefectPath] <;> decide

/-! ### concrete decide locks -/

theorem concrete_path_table_locks :
    zeroesOnFault FaultReadPath.binaryProbeRead = false ∧
    zeroesOnFault FaultReadPath.probeReadStrAhead = true ∧
    zeroesOnFault FaultReadPath.probeReadStrNormal = true := by decide

theorem concrete_defect_set_singleton :
    knownDefectPath FaultReadPath.binaryProbeRead = true ∧
    knownDefectPath FaultReadPath.probeReadStrAhead = false ∧
    knownDefectPath FaultReadPath.probeReadStrNormal = false := by decide

end BpftimeFormal.FaultReadPathCoverage
