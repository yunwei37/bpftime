/-
  BpftimeFormal.ArenaAtomicAlign - alignment gate for arena locked-RMW
  split-lock protection (x86 JIT emit_arena_align_check, commit
  62a99ab25c91; audited in
  results/linux-kernel-findings/arena-atomic-align-fix-audit.md, four atomic
  sizes x bases x low-byte patterns, S1/S2/S3 invariants hold).

  A lock-prefixed RMW in bpf_arena whose effective address crosses a cache
  line triggers a kernel-fatal split lock when split_lock_detect is on. The
  fix rewrites the address register so an aligned target is preserved bit for
  bit while a misaligned target has its low size-bits moved into the high
  non-canonical region, faulting before the bus lock is taken. The concrete
  bit shifts and masks (including the mod-64 shift count) are hardware/JIT
  mechanics owned by the executable bit-model gate. This module proves the
  alignment predicate the gate is built on: an atomic access of size S (a power
  of two) is aligned exactly when the offset low bits are zero, i.e. off is a
  multiple of S; aligned targets must be left untouched and every misaligned
  target is a candidate the rewrite must force to fault. It also pins that the
  check applies only to locked RMW, not to lock-free acquire/release accesses.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArenaAtomicAlign

/-! ### atomic access sizes are powers of two -/

inductive AtomicSize where
  | s1 : AtomicSize
  | s2 : AtomicSize
  | s4 : AtomicSize
  | s8 : AtomicSize
deriving DecidableEq

/-- Byte size of each atomic access. -/
def atomicSize : AtomicSize → Nat
  | AtomicSize.s1 => 1
  | AtomicSize.s2 => 2
  | AtomicSize.s4 => 4
  | AtomicSize.s8 => 8

theorem size_s1 : atomicSize AtomicSize.s1 = 1 := rfl
theorem size_s2 : atomicSize AtomicSize.s2 = 2 := rfl
theorem size_s4 : atomicSize AtomicSize.s4 = 4 := rfl
theorem size_s8 : atomicSize AtomicSize.s8 = 8 := rfl

/-- Every atomic size is a power of two no larger than 8. -/
theorem sizes_are_pow2_le_8 (s : AtomicSize) :
    atomicSize s = 1 ∨ atomicSize s = 2 ∨
    atomicSize s = 4 ∨ atomicSize s = 8 := by
  cases s with
  | s1 => exact Or.inl rfl
  | s2 => exact Or.inr (Or.inl rfl)
  | s4 => exact Or.inr (Or.inr (Or.inl rfl))
  | s8 => exact Or.inr (Or.inr (Or.inr rfl))

/-! ### the alignment predicate -/

/-- An atomic access at off is naturally aligned iff off is a multiple of its
    size (equivalently the low log2(S) bits are all zero). -/
def atomicAligned (off : Nat) (s : AtomicSize) : Prop :=
  off % atomicSize s = 0

/-- Offset zero is aligned for every atomic size. -/
theorem zero_aligned (s : AtomicSize) : atomicAligned 0 s := by
  unfold atomicAligned
  simp

/-- A byte atomic is aligned at every offset (size 1 divides all Nats). -/
theorem byte_always_aligned (off : Nat) :
    atomicAligned off AtomicSize.s1 := by
  unfold atomicAligned atomicSize
  exact Nat.mod_one off

/-- A misaligned access has a nonzero low-bit remainder. -/
theorem misaligned_has_remainder (off : Nat) (s : AtomicSize)
    (h : ¬ atomicAligned off s) : off % atomicSize s ≠ 0 := h

/-- The remainder is strictly below the access size. -/
theorem remainder_bounded (off : Nat) (s : AtomicSize) :
    off % atomicSize s < atomicSize s :=
  Nat.mod_lt off (by cases s <;> decide)

/-! ### aligned targets are preserved, misaligned ones must fault -/

/--
  The gate's soundness contract on the rewrite:
  - aligned: the effective target is unchanged (S1/S2, no false fault);
  - misaligned: the target is forced non-canonical and faults (S3).
  Modeled as a decision on the alignment predicate.
-/
inductive GateOutcome where
  | preserve : GateOutcome
  | forceFault : GateOutcome
deriving DecidableEq

/-- Boolean alignment decision usable in the gate's if. -/
def isAlignedB (off : Nat) (s : AtomicSize) : Bool :=
  off % atomicSize s == 0

/-- The align check preserves aligned addresses and faults misaligned ones. -/
def alignGate (off : Nat) (s : AtomicSize) : GateOutcome :=
  if isAlignedB off s then GateOutcome.preserve else GateOutcome.forceFault

/-- An aligned address (Boolean decision true) is preserved. -/
theorem aligned_preserved (off : Nat) (s : AtomicSize)
    (h : isAlignedB off s = true) :
    alignGate off s = GateOutcome.preserve := by
  unfold alignGate
  rw [h]
  simp

/-- A misaligned address (Boolean decision false) is forced to fault. -/
theorem misaligned_forces_fault (off : Nat) (s : AtomicSize)
    (h : isAlignedB off s = false) :
    alignGate off s = GateOutcome.forceFault := by
  unfold alignGate
  rw [h]
  simp

/-- The gate outcome is exhaustive: every address is either preserved or
    forced to fault. -/
theorem gate_partition (off : Nat) (s : AtomicSize) :
    alignGate off s = GateOutcome.preserve ∨
    alignGate off s = GateOutcome.forceFault := by
  cases hc : isAlignedB off s with
  | true => exact Or.inl (aligned_preserved off s hc)
  | false => exact Or.inr (misaligned_forces_fault off s hc)


/-! ### the check targets locked RMW only -/

/-- Whether an instruction carries a lock prefix (RMW), vs a lock-free
    acquire/release access. -/
inductive LockKind where
  | lockedRmw : LockKind
  | lockFreeAcqRel : LockKind
deriving DecidableEq

/-- The alignment rewrite is inserted only for locked RMW; lock-free atomics
    cannot split-lock and must not be rewritten. -/
def needsAlignCheck : LockKind → Bool
  | LockKind.lockedRmw => true
  | LockKind.lockFreeAcqRel => false

/-- A locked RMW gets the check. -/
theorem locked_rmw_checked :
    needsAlignCheck LockKind.lockedRmw = true := rfl

/-- A lock-free acquire/release access is correctly left untouched. -/
theorem lockfree_not_checked :
    needsAlignCheck LockKind.lockFreeAcqRel = false := rfl

/-! ### concrete locks -/

/-- An 8-byte atomic at offset 16 is aligned and preserved. -/
theorem concrete_aligned_8byte :
    alignGate 16 AtomicSize.s8 = GateOutcome.preserve := by
  simp only [alignGate, isAlignedB, atomicSize]
  decide

/-- An 8-byte atomic at offset 4 is misaligned and forced to fault. -/
theorem concrete_misaligned_8byte :
    alignGate 4 AtomicSize.s8 = GateOutcome.forceFault := by
  simp only [alignGate, isAlignedB, atomicSize]
  decide

end BpftimeFormal.ArenaAtomicAlign
