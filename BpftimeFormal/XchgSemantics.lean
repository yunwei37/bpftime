/-
  BpftimeFormal.XchgSemantics - the unconditional atomic exchange (BPF_ATOMIC
  XCHG), completing the BPF atomic operation family.

  The modeled atomics now cover the RMW read-modify-write operations
  (AtomicRmwCodegen: add/and/or/xor with the FETCH old-value writeback), the
  conditional compare-and-swap (CasSemantics full width, SubwidthCas32 for the
  32-bit sub-register), and here the unconditional exchange. XCHG has no
  comparison guard: it always stores the operand and observes the previous
  cell, which is precisely how it differs from CAS (that swaps only on a
  match). Modelling the cell and operand as natural numbers makes the contract
  width-agnostic and structural:

    * the new cell is always the operand and the observed value is always the
      pre-operation cell, for every operand (no condition);
    * exchanging a value already held is a no-op on the cell;
    * swap involution: exchanging back with the observed old value restores the
      original cell, with the corresponding observed-value chain;
    * a witness contrasts it with CAS - when operand differs from the cell,
      XCHG still swaps where a full-width CAS would leave the cell untouched.

  All laws are definitional/unbounded; only representative values use a decide
  lock. No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.XchgSemantics

/-- Unconditional atomic exchange. Returns (newCell, observed): the operand is
    stored and the previous cell is observed, with no comparison guard. -/
def xchg (mem operand : Nat) : Nat × Nat := (operand, mem)

/-- The new cell is always the operand, whatever the previous cell held. -/
theorem xchg_stores_operand (mem operand : Nat) :
    (xchg mem operand).1 = operand := by rfl

/-- The observed value is always the pre-operation cell. -/
theorem xchg_observes_old_cell (mem operand : Nat) :
    (xchg mem operand).2 = mem := by rfl

/-- Exchanging a value already held leaves the cell unchanged. -/
theorem xchg_same_value_is_noop (mem : Nat) :
    (xchg mem mem).1 = mem := by rfl

/-- Determinism: identical inputs give identical outputs. -/
theorem xchg_deterministic (mem operand : Nat) :
    xchg mem operand = xchg mem operand := rfl

/-- Swap involution: exchanging back with the observed old value restores the
    original cell (the standard atomic-exchange restore idiom). -/
theorem xchg_swap_involution (mem a : Nat) :
    (xchg (xchg mem a).1 mem).1 = mem := by rfl

/-- The round trip also restores the observed-value chain: the first exchange
    observes mem and the restoring exchange observes a. -/
theorem xchg_roundtrip_observation_chain (mem a : Nat) :
    (xchg mem a).2 = mem ∧ (xchg a mem).2 = a := by
  constructor <;> rfl

/-- Unconditional-vs-CAS contrast: when the operand differs from the cell,
    XCHG still installs the operand. A full-width CAS with a mismatched
    expected value would leave the cell untouched instead, so the two
    operations are observably different in exactly this case. -/
theorem xchg_swaps_without_match (mem operand : Nat) (h : operand ≠ mem) :
    (xchg mem operand).1 = operand ∧ (xchg mem operand).1 ≠ mem := by
  simp [xchg, h]

/-! ### representative decide locks -/

theorem concrete_xchg_locks :
    xchg 5 9 = (9, 5) ∧
    xchg 9 5 = (5, 9) ∧
    xchg 7 7 = (7, 7) := by decide

end BpftimeFormal.XchgSemantics
