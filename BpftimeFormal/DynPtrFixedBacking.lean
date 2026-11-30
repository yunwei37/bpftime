/-
  BpftimeFormal.DynPtrFixedBacking - the fixed-backing-size invariant that makes
  a LOCAL/RINGBUF dynptr's snapshot-length gate equivalent to the live bound.

  Source audit:
  results/linux-kernel-findings/dynptr-local-ringbuf-staleness-audit.md
  (negative; kernel/bpf/helpers.c bpf_dynptr_from_mem and kernel/bpf/ringbuf.c
  __bpf_ringbuf_reserve). This is orthogonal to:
    - DynPtrTypeGuard, which only labels LOCAL/RINGBUF with the `fixedSize`
      defense but does not model why the label is sound;
    - DynPtrLinearBound, the check_off_len arithmetic itself;
    - DynPtrSlice, the XDP live-length revalidation for a *mutable* backing.
  Here the axis is the load-bearing precondition shared by LOCAL and RINGBUF:
  the backing object's size is constant for the dynptr's lifetime, so the
  snapshot size taken at creation equals the live backing size at every access,
  and the snapshot-only direct-addressing gate is therefore exactly as strong as
  a current-geometry check. We model the backing evolution over time, prove the
  snapshot/live equivalence under the fixed-size invariant, the gate-equivalence
  it implies, and the counterfactual: if the backing shrank while the snapshot
  stayed, the snapshot gate would admit an out-of-bounds access (the mutation
  the regression gate catches). The concrete memmove addressing stays in C.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrFixedBacking

/-! ### a backing object with a live size and a creation snapshot -/

/-- A dynptr backing: the size captured at creation and the size the object has
    at the current access time. -/
structure Backing where
  snapshotSize : Nat
  liveSize : Nat
deriving DecidableEq

/-- The fixed-size precondition: the live size equals the creation snapshot. -/
def fixedBacking (b : Backing) : Prop :=
  b.liveSize = b.snapshotSize

/-- A time step of a fixed backing leaves the live size untouched (there is no
    BPF primitive that resizes a LOCAL region or a reserved RINGBUF record). -/
def stepFixed (b : Backing) : Backing :=
  { snapshotSize := b.snapshotSize, liveSize := b.liveSize }

/-! ### the fixed invariant is preserved over time and implies equality -/

/-- A backing that starts fixed stays fixed after any number of time steps. -/
theorem fixed_backing_persists (b : Backing) (h : fixedBacking b) :
    fixedBacking (stepFixed b) := by
  simp [fixedBacking, stepFixed]
  exact h

/-- n steps later a fixed backing still has matching snapshot and live sizes. -/
def stepN : Nat → Backing → Backing
  | 0, b => b
  | n + 1, b => stepFixed (stepN n b)

theorem fixed_equivalence_at_any_time (n : Nat) (b : Backing)
    (h : fixedBacking b) :
    (stepN n b).liveSize = (stepN n b).snapshotSize := by
  induction n with
  | zero => exact h
  | succ n ih => simp [stepN, stepFixed, ih]

/-- The snapshot size itself never changes under stepping. -/
theorem snapshot_immutable (n : Nat) (b : Backing) :
    (stepN n b).snapshotSize = b.snapshotSize := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stepN, stepFixed, ih]

/-! ### the snapshot gate and the live gate coincide under the invariant -/

/-- A bound gate over an explicit size: an (offset, len) access fits when
    offset + len <= size (the addition-overflow-free form, offset non-negative). -/
def gateForSize (off len size : Nat) : Bool :=
  off + len ≤ size

/-- The gate the direct-addressing helper actually runs, against the snapshot. -/
def snapshotGate (b : Backing) (off len : Nat) : Bool :=
  gateForSize off len b.snapshotSize

/-- The hypothetical current-geometry gate, against the live backing size. -/
def liveGate (b : Backing) (off len : Nat) : Bool :=
  gateForSize off len b.liveSize

/-- Under the fixed-backing invariant the two gates agree for every access, which
    is why trusting the snapshot cannot go out of bounds. -/
theorem gates_equivalent_when_fixed (b : Backing) (off len : Nat)
    (h : fixedBacking b) :
    snapshotGate b off len = liveGate b off len := by
  simp [snapshotGate, liveGate, gateForSize]
  rw [h]

/-- A concrete fixed LOCAL backing admits exactly the in-bounds accesses. -/
theorem fixed_backing_concrete_gate :
    snapshotGate { snapshotSize := 16, liveSize := 16 } 4 8 = true ∧
    snapshotGate { snapshotSize := 16, liveSize := 16 } 4 13 = false := by
  decide

/-! ### counterfactual: a shrunk backing breaks the snapshot guarantee -/

/-- A mutation that shrinks the live backing while leaving the snapshot in place
    (the MUTATE_LOCAL_SHRINK shape). -/
def shrinkLive (b : Backing) (newLive : Nat) : Backing :=
  { snapshotSize := b.snapshotSize, liveSize := newLive }

/-- After a shrink the fixed invariant no longer holds. -/
theorem shrink_breaks_invariant (b : Backing) (newLive : Nat)
    (h : newLive < b.snapshotSize) :
    ¬ fixedBacking (shrinkLive b newLive) := by
  intro heq
  simp [fixedBacking, shrinkLive] at heq
  omega

/-- The concrete failure: snapshot 16, backing shrunk to 8. An access spanning
    bytes 8..15 passes the snapshot gate but is past the live backing, exactly the
    out-of-bounds the regression gate's mutation reproduces. -/
theorem shrunk_backing_admits_oob :
    snapshotGate (shrinkLive { snapshotSize := 16, liveSize := 16 } 8) 8 8 = true ∧
    liveGate (shrinkLive { snapshotSize := 16, liveSize := 16 } 8) 8 8 = false := by
  decide

/-- On an unmutated fixed backing the same access is correctly in bounds, so the
    OOB is attributable to the shrink rather than the addressing code. -/
theorem same_access_safe_when_fixed :
    liveGate { snapshotSize := 16, liveSize := 16 } 8 8 = true := by
  decide

/-! ### the two fixed dynptr kinds share the identical guarantee -/

/-- The dynptr kinds that rely on the fixed-size precondition. -/
inductive FixedKind where
  | local : FixedKind
  | ringbuf : FixedKind
deriving DecidableEq

/-- Both kinds obtain their soundness from the same invariant; there is no
    kind-specific carve-out. -/
def reliesOnFixedBacking : FixedKind → Bool
  | FixedKind.local => true
  | FixedKind.ringbuf => true

theorem both_kinds_fixed_backing (k : FixedKind) :
    reliesOnFixedBacking k = true := by
  cases k <;> simp [reliesOnFixedBacking]

end BpftimeFormal.DynPtrFixedBacking
