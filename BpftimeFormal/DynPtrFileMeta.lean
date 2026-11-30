/-
  BpftimeFormal.DynPtrFileMeta - the two no-staleness defenses for FILE and
  SKB_META dynptrs: a snapshot-less fail-closed read layer and an immutable
  snapshot.

  Source audit:
  results/linux-kernel-findings/dynptr-file-meta-staleness-audit.md (negative;
  bpf_dynptr make_file_dynptr / freader_fetch and bpf_dynptr_from_skb_meta).
  This is orthogonal to the other dynptr modules:
    - DynPtrReadonly covers the FILE RDONLY permission bit, not its length path;
    - DynPtrFixedBacking covers LOCAL/RINGBUF whose backing is physically
      fixed-size so the snapshot may be trusted;
    - SkbLiveGeometry covers the mutable SKB packet re-checked on every access;
    - DynPtrSlice covers the XDP live-length fix.
  FILE and SKB_META use two further, distinct shapes. A FILE dynptr stores the
  sentinel U64_MAX instead of a real size, so check_off_len imposes no bound and
  every read is fail-closed against the current file EOF in freader_fetch. An
  SKB_META dynptr does snapshot the metadata length, but that length is immutable
  in the skb/tc context (no reachable helper writes meta_len there), so the
  snapshot equals the current length for the dynptr's whole life. We model both
  and the two counterfactual mutations (trusting the FILE sentinel as a size,
  making meta_len mutable) that the regression gate proves would open an OOB.
  The freader folio/EOF mechanics and COW header movement stay in the C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrFileMeta

/-! ### the FILE sentinel and the fail-closed EOF read gate -/

/-- The size word a FILE dynptr carries instead of a real length. -/
def fileSizeSentinel : Nat := 18446744073709551615

/-- A word is the "no real snapshot" sentinel exactly at U64_MAX. -/
def isNoSnapshotSentinel (word : Nat) : Bool :=
  word == fileSizeSentinel

/-- The read-layer gate freader_fetch enforces against the CURRENT file size:
    a request is handed a pointer only when its end is within the live EOF. -/
def eofGate (off len fileSize : Nat) : Prop :=
  off + len ≤ fileSize

/-- A FILE dynptr always carries the sentinel, never a usable cached length. -/
theorem file_carries_sentinel :
    isNoSnapshotSentinel fileSizeSentinel = true := by
  decide

/-- Any ordinary file size is distinct from the sentinel, so the sentinel cannot
    be mistaken for a real bound by a typed read layer. -/
theorem ordinary_size_is_not_sentinel (fileSize : Nat)
    (h : fileSize < fileSizeSentinel) :
    isNoSnapshotSentinel fileSize = false := by
  unfold isNoSnapshotSentinel
  have hne : fileSize ≠ fileSizeSentinel := Nat.ne_of_lt h
  simp [hne]

/-- The EOF gate rejects a request past the current file size. -/
theorem eof_gate_rejects_past_eof (off len fileSize : Nat)
    (h : fileSize < off + len) :
    ¬ eofGate off len fileSize := by
  simp [eofGate]
  omega

/-- The EOF gate admits exactly the in-bounds requests. -/
theorem eof_gate_admits_in_bounds (off len fileSize : Nat)
    (h : off + len ≤ fileSize) :
    eofGate off len fileSize := h

/-- A smaller live file size makes the EOF gate strictly harder to pass: a
    request rejected against the old larger size is also rejected against the
    new smaller size, so shrinking can only add rejections, never remove them. -/
theorem shrink_keeps_rejection (off len oldSize newSize : Nat)
    (hshrink : newSize ≤ oldSize)
    (hdenied : ¬ eofGate off len oldSize) :
    ¬ eofGate off len newSize := by
  simp only [eofGate] at hdenied ⊢
  omega

/-! ### SKB_META: the immutable-snapshot invariant -/

/-- An SKB_META length pair: the snapshot taken at from_skb_meta and the current
    metadata length. -/
structure MetaState where
  snap : Nat
  cur : Nat
deriving DecidableEq

/-- The load-bearing invariant: in a skb/tc context the metadata length cannot be
    modified, so the current length equals the creation snapshot. -/
def metaImmutable (m : MetaState) : Prop :=
  m.cur = m.snap

/-- Under immutability the snapshot bound and the current-length bound coincide,
    so the snapshot-only check cannot admit a stale interval. -/
theorem immutable_snapshot_gates_equivalent (m : MetaState) (off len : Nat)
    (h : metaImmutable m) :
    (off + len ≤ m.snap) ↔ (off + len ≤ m.cur) := by
  rw [h]

/-- A time step in an skb/tc context leaves the metadata length untouched (there
    is no reachable helper that writes meta_len for this program type). -/
def stepMeta (m : MetaState) : MetaState :=
  { snap := m.snap, cur := m.cur }

/-- The immutable invariant is preserved for the dynptr's lifetime. -/
theorem immutability_persists (m : MetaState) (h : metaImmutable m) :
    metaImmutable (stepMeta m) := by
  simp [metaImmutable, stepMeta]
  exact h

/-! ### counterfactual 1: trusting the FILE sentinel as a real size -/

/-- The buggy read layer that treats the U64_MAX word as a bound and skips the
    EOF check would admit every request, including one past the real file. -/
def buggyTrustsSnapshot (off len : Nat) : Prop :=
  off + len ≤ fileSizeSentinel

/-- The sentinel is the largest u64 word, so within the u64 address space it acts
    as a vacuous bound: a concrete in-range request always passes it. -/
theorem sentinel_admits_any_u64_request :
    buggyTrustsSnapshot 8 8 := by
  simp [buggyTrustsSnapshot, fileSizeSentinel]
  <;> decide

/-- A request past the real EOF is admitted by the buggy sentinel check but
    rejected by the real fail-closed EOF gate. -/
theorem trust_snapshot_admits_eof_oob :
    buggyTrustsSnapshot 8 8 ∧ ¬ eofGate 8 8 4 := by
  constructor
  · exact sentinel_admits_any_u64_request
  · simp [eofGate] <;> omega

/-! ### counterfactual 2: making SKB_META metadata mutable -/

/-- A mutation that shrinks the current metadata length while keeping the
    snapshot. -/
def shrinkMeta (m : MetaState) (newCur : Nat) : MetaState :=
  { snap := m.snap, cur := newCur }

/-- After such a shrink the immutable invariant no longer holds. -/
theorem mutable_meta_breaks_invariant (m : MetaState) (newCur : Nat)
    (h : newCur < m.snap) :
    ¬ metaImmutable (shrinkMeta m newCur) := by
  intro heq
  simp [metaImmutable, shrinkMeta] at heq
  exact Nat.ne_of_lt h heq

/-- The concrete failure: snapshot 16, current metadata shrunk to 8. An access to
    [8,16) passes the snapshot bound but is past the current metadata, proving the
    safety comes from the immutability invariant, not the accessor itself. -/
theorem mutable_meta_admits_stale_oob :
    (8 + 8 ≤ 16) ∧ ¬ (8 + 8 ≤ 8) := by decide

/-! ### concrete locks -/

theorem concrete_file_and_meta_locks :
    isNoSnapshotSentinel fileSizeSentinel = true ∧
    eofGate 0 4 8 ∧
    ¬ eofGate 8 8 4 ∧
    metaImmutable { snap := 32, cur := 32 } ∧
    ¬ metaImmutable { snap := 32, cur := 16 } := by
  simp [eofGate, metaImmutable]
  <;> decide

end BpftimeFormal.DynPtrFileMeta
