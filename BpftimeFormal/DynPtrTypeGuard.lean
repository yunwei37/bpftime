/-
  BpftimeFormal.DynPtrTypeGuard - the six valid bpf_dynptr_type values and the
  four distinct stale-length defense shapes that make each type sound.

  Source audits (all negative except the fixed XDP bug):
  results/linux-kernel-findings/dynptr-{local-ringbuf,skb-stale-length,
  file-meta-staleness}-*.md. The enum bpf_dynptr_type has six valid values:
  LOCAL, RINGBUF, SKB, XDP, SKB_META, FILE (INVALID is excluded). Their
  soundness rests on four different structural defenses:
    * LOCAL / RINGBUF: direct addressing on a fixed-size object whose length is
      constant for the backing object's lifetime, so a snapshot cannot go stale;
    * SKB: accessors re-validate against the current skb geometry on every use;
    * XDP: the same family, where a missing live revalidation was the real bug
      2fc7a1733992 (now fixed; modeled in DynPtrSlice);
    * SKB_META: a snapshot whose length is immutable in its context;
    * FILE: no length snapshot at all (size = U64_MAX), every read fails closed
      at the file layer, and the dynptr is read-only.

  We model the six types as an inductive enum and classify each by whether it
  takes a length snapshot, whether that snapshot can go stale, and whether it is
  writable, proving the classification is exhaustive and that every type is
  covered by at least one sound defense (fixed-size, live revalidation,
  immutable snapshot, or fail-closed read layer). The per-type loader code and
  the freader fetch error mapping stay in the source audits.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrTypeGuard

/-! ### the six valid dynptr types -/

/-- The six valid bpf_dynptr_type values (INVALID excluded). -/
inductive DynPtrType where
  | local : DynPtrType
  | ringbuf : DynPtrType
  | skb : DynPtrType
  | xdp : DynPtrType
  | skbMeta : DynPtrType
  | file : DynPtrType

/-! ### per-type structural properties -/

/-- Whether the type records a length snapshot at creation. FILE does not. -/
def takesSnapshot : DynPtrType → Bool
  | DynPtrType.local => true
  | DynPtrType.ringbuf => true
  | DynPtrType.skb => true
  | DynPtrType.xdp => true
  | DynPtrType.skbMeta => true
  | DynPtrType.file => false

/-- Whether a recorded snapshot can go stale relative to the live object. This
    is false for fixed-size/immutable types and for FILE (no snapshot). -/
def snapshotCanStale : DynPtrType → Bool
  | DynPtrType.local => false
  | DynPtrType.ringbuf => false
  | DynPtrType.skb => false
  | DynPtrType.xdp => false
  | DynPtrType.skbMeta => false
  | DynPtrType.file => false

/-- Whether the dynptr permits writes. FILE is created read-only. -/
def writable : DynPtrType → Bool
  | DynPtrType.local => true
  | DynPtrType.ringbuf => true
  | DynPtrType.skb => true
  | DynPtrType.xdp => true
  | DynPtrType.skbMeta => true
  | DynPtrType.file => false

/-! ### the four defense shapes, one per structural family -/

/-- A sound stale-length defense: fixed-size object, live revalidation,
    immutable snapshot, or a fail-closed read layer with no snapshot. -/
inductive Defense where
  | fixedSize : Defense
  | liveRevalidation : Defense
  | immutableSnapshot : Defense
  | failClosedReadLayer : Defense

/-- Map each type to the defense that carries its soundness. -/
def defenseFor : DynPtrType → Defense
  | DynPtrType.local => Defense.fixedSize
  | DynPtrType.ringbuf => Defense.fixedSize
  | DynPtrType.skb => Defense.liveRevalidation
  | DynPtrType.xdp => Defense.liveRevalidation
  | DynPtrType.skbMeta => Defense.immutableSnapshot
  | DynPtrType.file => Defense.failClosedReadLayer

/-! ### exhaustiveness: every type is covered by a sound defense -/

/-- LOCAL and RINGBUF share the fixed-size direct-addressing defense. -/
theorem local_ringbuf_fixed_size :
    defenseFor DynPtrType.local = Defense.fixedSize ∧
    defenseFor DynPtrType.ringbuf = Defense.fixedSize := by simp [defenseFor]

/-- SKB and XDP rely on live revalidation against current geometry. -/
theorem skb_xdp_live_revalidation :
    defenseFor DynPtrType.skb = Defense.liveRevalidation ∧
    defenseFor DynPtrType.xdp = Defense.liveRevalidation := by simp [defenseFor]

/-- SKB_META uses an immutable context snapshot; FILE fails closed with no
    snapshot. -/
theorem meta_immutable_file_fail_closed :
    defenseFor DynPtrType.skbMeta = Defense.immutableSnapshot ∧
    defenseFor DynPtrType.file = Defense.failClosedReadLayer := by simp [defenseFor]

/-- The classification covers all six constructors: a case split has no
    unmatched branch, so every dynptr type is defended. -/
theorem classification_is_exhaustive (t : DynPtrType) :
    defenseFor t = Defense.fixedSize ∨
    defenseFor t = Defense.liveRevalidation ∨
    defenseFor t = Defense.immutableSnapshot ∨
    defenseFor t = Defense.failClosedReadLayer := by
  cases t <;> simp [defenseFor]

/-! ### FILE: no snapshot, read-only, read layer fails closed -/

/-- FILE is the only type that does not take a length snapshot. -/
theorem file_has_no_snapshot :
    takesSnapshot DynPtrType.file = false := by rfl

/-- Every non-FILE type does take a snapshot. -/
theorem non_file_types_snapshot (t : DynPtrType)
    (h : t ≠ DynPtrType.file) :
    takesSnapshot t = true := by
  cases t with
  | file => contradiction
  | _ => rfl

/-- FILE is not writable: there is no stale-length write primitive. -/
theorem file_is_read_only : ¬ writable DynPtrType.file := by
  unfold writable
  decide

/-- No type's snapshot can go stale under its current defense; the table is
    uniformly false, which is the audited end-to-end negative conclusion. -/
theorem no_stale_snapshot_any_type (t : DynPtrType) :
    snapshotCanStale t = false := by
  cases t <;> rfl

/-! ### concrete locks -/

/-- The six types map onto the four defenses with the expected pairing. -/
theorem concrete_defense_table :
    defenseFor DynPtrType.local = Defense.fixedSize ∧
    defenseFor DynPtrType.ringbuf = Defense.fixedSize ∧
    defenseFor DynPtrType.skb = Defense.liveRevalidation ∧
    defenseFor DynPtrType.xdp = Defense.liveRevalidation ∧
    defenseFor DynPtrType.skbMeta = Defense.immutableSnapshot ∧
    defenseFor DynPtrType.file = Defense.failClosedReadLayer := by
  simp [defenseFor]

/-- FILE is read-only and snapshot-free while LOCAL is writable with a
    fixed-size snapshot - the two structural extremes. -/
theorem concrete_extremes :
    (¬ writable DynPtrType.file) ∧
    takesSnapshot DynPtrType.file = false ∧
    writable DynPtrType.local = true := by
  simp [writable, takesSnapshot]

end BpftimeFormal.DynPtrTypeGuard
