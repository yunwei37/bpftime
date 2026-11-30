/-
  BpftimeFormal.DynPtrSlice — live-length revalidation for the XDP dynptr_slice
  out-of-bounds read fix (kernel/bpf/helpers.c bpf_dynptr_slice + net/core/
  filter.c; fix 2fc7a1733992 audited in
  results/linux-kernel-findings/dynptr-slice-oob-fix-audit.md, 61,152
  combinations, pre-fix produced 6,414 OOB copy windows, post-fix zero).

  A dynptr records the packet length at creation, but bpf_xdp_adjust_tail can
  later shrink the packet, leaving the recorded length stale. The old
  check_off_len validated only against the stale length, so a request whose
  end now passes the live packet tail was accepted and the copy fallback read
  past the linear buffer into stale skb_shared_info. The fix revalidates
  against the CURRENT live length before any copy: a slice request at offset
  `off` of length `len` is safe only when off + len <= liveLen. This module
  proves, for arbitrary Nat lengths, that checking the live length (not the
  stale recorded length) is necessary and sufficient to bound the request,
  that a shrunk packet rejects every over-tail request, and that no in-live
  request is over-rejected. The skb/frag memory routing and copy mechanics are
  kernel internals owned by the executable C gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrSlice

/-! ### request end and the two length views -/

/-- The exclusive byte end of a slice request starting at off with length len. -/
def requestEnd (off len : Nat) : Nat := off + len

/-- The stale length captured when the dynptr was created. -/
def RecordedLen (n : Nat) : Nat := n

/-- The current live packet length after possible tail adjustment. -/
def LiveLen (n : Nat) : Nat := n

/--
  The fixed safety predicate (I-OOB): the copy fallback runs only when the
  request end does not exceed the CURRENT live packet length. The dynptr base
  offset is folded into `off` by the caller.
-/
def sliceSafe (off len liveLen : Nat) : Prop :=
  requestEnd off len ≤ liveLen

/-- The pre-fix predicate checked only the stale recorded length. -/
def preFixCheck (off len recordedLen : Nat) : Prop :=
  requestEnd off len ≤ recordedLen

/-! ### the live-length check bounds every accepted request -/

/-- Any accepted slice lies fully within the live packet. -/
theorem safe_request_within_live (off len liveLen : Nat)
    (h : sliceSafe off len liveLen) :
    off ≤ liveLen ∧ len ≤ liveLen := by
  unfold sliceSafe requestEnd at h
  constructor
  · omega
  · omega

/-- A request ending past the live tail is rejected by the fixed predicate. -/
theorem over_tail_rejected (off len liveLen : Nat)
    (h : liveLen < requestEnd off len) : ¬ sliceSafe off len liveLen := by
  unfold sliceSafe
  omega

/-- A zero-length request at the live boundary is safe (end == liveLen allowed). -/
theorem zero_len_at_boundary_safe (off liveLen : Nat)
    (h : off ≤ liveLen) : sliceSafe off 0 liveLen := by
  unfold sliceSafe requestEnd
  omega

/-! ### stale recorded length cannot replace the live check -/

/--
  When the packet has shrunk (live < recorded), a request can pass the stale
  check yet exceed the live tail. The stale check alone is therefore unsound:
  this is the exact 6,414-window OOB class the fix closes.
-/
theorem stale_check_admits_live_oob (off len recordedLen liveLen : Nat)
    (_hshrink : liveLen < recordedLen)
    (hstale : preFixCheck off len recordedLen)
    (hoob : liveLen < requestEnd off len) :
    preFixCheck off len recordedLen ∧ ¬ sliceSafe off len liveLen :=
  ⟨hstale, over_tail_rejected off len liveLen hoob⟩

/-- A packet that never shrunk (live == recorded) makes the two checks agree on
    every request, so the fix introduces no regression for stable packets. -/
theorem stable_packet_checks_agree (off len n : Nat) :
    (sliceSafe off len n) ↔ (preFixCheck off len n) := by
  unfold sliceSafe preFixCheck
  rfl

/-! ### shrink monotonicity: smaller live length means stricter predicate -/

/-- If a request is safe under a smaller live length, it is safe under any
    larger live length (the predicate is monotone decreasing in strictness). -/
theorem safety_monotone_in_live_len (off len live1 live2 : Nat)
    (h : live1 ≤ live2) (hsafe : sliceSafe off len live1) :
    sliceSafe off len live2 := by
  unfold sliceSafe at *
  exact Nat.le_trans hsafe h

/-- A request that is unsafe at the larger pre-shrink length remains unsafe
    after the packet shrinks: shrinking the tail cannot make an over-tail
    request become in-bounds. -/
theorem shrink_keeps_unsafe (off len live1 live2 : Nat)
    (hshrink : live2 < live1) (hunsafe : ¬ sliceSafe off len live1) :
    ¬ sliceSafe off len live2 := by
  unfold sliceSafe at *
  omega

/-! ### no over-rejection: every in-live request is accepted -/

/-- The fixed predicate accepts exactly the requests within the live packet:
    soundness (no OOB) and completeness (no false rejection) together. -/
theorem check_is_exact (off len liveLen : Nat) :
    sliceSafe off len liveLen ↔ requestEnd off len ≤ liveLen := by
  unfold sliceSafe
  rfl

/-- A request fully before the live tail is always accepted by the fix. -/
theorem in_live_request_accepted (off len liveLen : Nat)
    (h : requestEnd off len ≤ liveLen) : sliceSafe off len liveLen := h

/-! ### concrete locks -/

/-- Concrete OOB case from the audit: liveLen=0, recorded=4, len=1 must be
    rejected by the fixed check even though the stale check passes. -/
theorem concrete_shrunk_zero_live_rejects :
    ¬ sliceSafe 0 1 0 := by
  unfold sliceSafe requestEnd
  omega

/-- A concrete in-range request is accepted under the same live length. -/
theorem concrete_in_range_accepted :
    sliceSafe 2 3 10 := by
  unfold sliceSafe requestEnd
  decide

end BpftimeFormal.DynPtrSlice
