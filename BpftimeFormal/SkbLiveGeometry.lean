/-
  BpftimeFormal.SkbLiveGeometry - the SKB dynptr accessors' current-geometry
  gates and their path-independent shrink rejection.

  Source audit:
  results/linux-kernel-findings/dynptr-skb-stale-length-audit.md (negative;
  kernel/bpf/helpers.c SKB slice/read/write and net/core/filter.c
  skb_pointer_if_linear / skb_header_pointer / __bpf_skb_store_bytes). This is
  orthogonal to DynPtrSlice, which covers the single XDP slice path's
  recorded-vs-live length comparison and its fix, and to DynPtrFixedBacking,
  whose LOCAL/RINGBUF objects are fixed-size and may trust the snapshot. An SKB
  can shrink after the dynptr is created, and the load-bearing SKB defense is
  that NONE of its three accessors address through the stored snapshot: each
  re-checks the current geometry, so a shrink cannot open an out-of-bounds window
  the way the pre-fix XDP frag fallback did.

  We model the three paths (linear direct pointer, header-pointer copy fallback,
  writable store) with their current-geometry predicates over the live headlen
  and total skb length, prove all three reject once the request end passes the
  current total, the linear path is stricter (it additionally needs the linear
  region), the copy and writable gates agree, and a linear-valid request is
  always total-valid; then contrast with the buggy XDP shape that trusts the
  snapshot. The pskb_may_pull/frag reassembly side effects and write COW header
  movement stay abstracted in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SkbLiveGeometry

/-! ### the three SKB access paths and their current-geometry gates -/

/-- The three physical access routes an SKB dynptr request can take. -/
inductive SkbPath where
  | linear : SkbPath
  | copy : SkbPath
  | writable : SkbPath
deriving DecidableEq

/-- The request end address (offset plus length). -/
def requestEnd (off len : Nat) : Nat := off + len

/-- Current packet geometry: the linear head length and the whole skb length. -/
structure Geometry where
  headLen : Nat
  totalLen : Nat
deriving DecidableEq

/-- A path gate is sound only against the CURRENT geometry, never the snapshot:
    linear needs the request inside the head region, copy and writable need it
    inside the whole packet. -/
def pathGate (p : SkbPath) (g : Geometry) (off len : Nat) : Prop :=
  match p with
  | SkbPath.linear => requestEnd off len ≤ g.headLen
  | SkbPath.copy => requestEnd off len ≤ g.totalLen
  | SkbPath.writable => requestEnd off len ≤ g.totalLen

/-! ### every path rejects a request past the current total (shrink-safe) -/

/-- The copy fallback rejects once the request end exceeds the live total. -/
theorem copy_rejects_past_total (g : Geometry) (off len : Nat)
    (h : g.totalLen < requestEnd off len) :
    ¬ pathGate SkbPath.copy g off len := by
  simp only [pathGate]
  omega

/-- The writable store rejects the same shrunk request before any memmove. -/
theorem writable_rejects_past_total (g : Geometry) (off len : Nat)
    (h : g.totalLen < requestEnd off len) :
    ¬ pathGate SkbPath.writable g off len := by
  simp only [pathGate]
  omega

/-- The linear pointer also rejects: the head region is no larger than the total,
    so a request past the total is certainly past the head. -/
theorem linear_rejects_past_total (g : Geometry) (off len : Nat)
    (hhead : g.headLen ≤ g.totalLen)
    (h : g.totalLen < requestEnd off len) :
    ¬ pathGate SkbPath.linear g off len := by
  have he : requestEnd off len > g.headLen := by omega
  simp only [pathGate]
  omega

/-! ### the three paths give a coherent verdict on the current geometry -/

/-- The copy and writable gates use the identical current-total predicate. -/
theorem copy_writable_gates_agree (g : Geometry) (off len : Nat) :
    pathGate SkbPath.copy g off len ↔ pathGate SkbPath.writable g off len := by
  rfl

/-- A request valid for the stricter linear gate is necessarily valid for the
    whole-packet copy gate (headLen <= totalLen). -/
theorem linear_valid_implies_copy_valid (g : Geometry) (off len : Nat)
    (hhead : g.headLen ≤ g.totalLen)
    (hlin : pathGate SkbPath.linear g off len) :
    pathGate SkbPath.copy g off len := by
  simp only [pathGate] at hlin ⊢
  omega

/-! ### the snapshot never participates in addressing -/

/-- A recorded snapshot length carried by the dynptr; the SKB gates above take
    only the Geometry, so this value cannot widen an accepted access. -/
def snapshotLength (n : Nat) : Nat := n

/-- Whether a gate would (unsoundly) trust the snapshot instead of the live total:
    the buggy pre-fix XDP frag shape. No SKB path uses this predicate. -/
def buggySnapshotGate (snap off len : Nat) : Prop :=
  requestEnd off len ≤ snap

/-- The concrete XDP-bug shape: snapshot 4, packet shrunk to 0, request at off 4.
    The snapshot gate would admit it while every live SKB gate rejects it, which
    is exactly why SKB accessors must not consult the snapshot. -/
theorem snapshot_gate_admits_what_live_rejects :
    buggySnapshotGate 4 4 0 ∧
      ¬ pathGate SkbPath.copy { headLen := 0, totalLen := 0 } 4 0 ∧
      ¬ pathGate SkbPath.writable { headLen := 0, totalLen := 0 } 4 0 := by
  constructor
  · simp [buggySnapshotGate, requestEnd]
  · constructor
    · simp only [pathGate, requestEnd]; omega
    · simp only [pathGate, requestEnd]; omega

/-- A stale, over-large snapshot cannot change an SKB verdict: even when the
    snapshot exceeds the live total, the live gates still reject a past-total
    request. -/
theorem stale_snapshot_cannot_widen_gate (g : Geometry) (snap off len : Nat)
    (_hstale : g.totalLen < snap) (hpast : g.totalLen < requestEnd off len) :
    ¬ pathGate SkbPath.copy g off len :=
  copy_rejects_past_total g off len hpast

/-! ### concrete ground truth -/

/-- On headLen 10 / total 20: an in-head linear request is accepted on all gates,
    a request spanning 15..21 fails every gate, and a head-only-but-fragmented
    request (10..14) fails linear but passes the whole-packet copy gate. -/
theorem concrete_path_matrix :
    pathGate SkbPath.linear { headLen := 10, totalLen := 20 } 4 6 ∧
      pathGate SkbPath.copy { headLen := 10, totalLen := 20 } 4 6 ∧
      ¬ pathGate SkbPath.linear { headLen := 10, totalLen := 20 } 10 5 ∧
      pathGate SkbPath.copy { headLen := 10, totalLen := 20 } 10 5 ∧
      ¬ pathGate SkbPath.copy { headLen := 10, totalLen := 20 } 15 6 := by
  simp only [pathGate, requestEnd]
  decide

end BpftimeFormal.SkbLiveGeometry
