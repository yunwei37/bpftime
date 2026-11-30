/-
  BpftimeFormal.MapLookupRef - the map-in-map inner-map lookup temporary-
  reference semantics and the no-temp-ref TOCTOU window.

  Source audit: results/map-in-maps-refcount-audit.md (negative, one narrow
  residual observation). The kernel map-in-map lookup helper does bpf_map_inc
  while the handle is in flight and bpf_map_put on completion, so a single
  concurrent release cannot free the inner map under the lookup. The bpftime
  userspace helper returns the inner id WITHOUT a temporary reference; under
  the narrow interleaving (helper in flight + a concurrent syscall replaces
  the slot + the original inner fd already closed), one release can drop the
  sole reference to zero and free the impl while the id is held. The five
  update/replace/delete/fail/destroy paths are otherwise symmetric
  (dup inc / release dec); references backing a live outer slot are not
  releasable, modeled here as a live-slot floor.

  We model the refcnt as a Nat with pattern-matched saturating decrement and an
  inc/dec event stream. We prove the saturating-dec laws, monotonicity of the
  folded count in its starting value, the precise single-release contrast
  between the safe (entry-inc) and bare lookups at start count one, and that a
  live-slot floor is never crossed. The exact slot-to-reference mapping and the
  full data-flow coverage stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MapLookupRef

/-! ### reference count with pattern-matched saturating decrement -/

/-- A reference-count event: a dup/inc or a release/dec. -/
inductive RefEvent where
  | inc : RefEvent
  | dec : RefEvent

/-- One reference-count step; decrement saturates at zero so a Nat count can
    never go negative (a dec at zero is a no-op, matching "already freed"). -/
def refStep : Nat → RefEvent → Nat
  | n, RefEvent.inc => n + 1
  | 0, RefEvent.dec => 0
  | n + 1, RefEvent.dec => n

/-- Fold an event stream into a final reference count. -/
def runRefs : Nat → List RefEvent → Nat
  | count, [] => count
  | count, e :: rest => runRefs (refStep count e) rest

/-- Increment raises the count by exactly one. -/
theorem inc_raises_by_one (count : Nat) :
    refStep count RefEvent.inc = count + 1 := by rfl

/-- A decrement at zero is a no-op. -/
theorem dec_at_zero_is_noop : refStep 0 RefEvent.dec = 0 := by rfl

/-- A decrement at a positive count subtracts exactly one. -/
theorem dec_at_succ_subtracts_one (n : Nat) :
    refStep (n + 1) RefEvent.dec = n := by rfl

/-- Every step keeps the count non-negative. -/
theorem step_non_negative (count : Nat) (e : RefEvent) :
    0 ≤ refStep count e := by
  cases e <;> simp [refStep] <;> omega

/-! ### the folded count is monotone in its starting value -/

/-- A larger starting count yields a larger-or-equal count after one step,
    including under the saturating decrement. -/
theorem step_monotone (c1 c2 : Nat) (e : RefEvent) (h : c1 ≤ c2) :
    refStep c1 e ≤ refStep c2 e := by
  cases e
  · simp [refStep] <;> omega
  · cases c1 with
    | zero => simp [refStep] <;> omega
    | succ c1 =>
      cases c2 with
      | zero => omega
      | succ _c2 => simp [refStep] <;> omega

/-- Monotonicity extends over an arbitrary event stream. -/
theorem run_refs_monotone (c1 c2 : Nat) (events : List RefEvent)
    (h : c1 ≤ c2) : runRefs c1 events ≤ runRefs c2 events := by
  induction events generalizing c1 c2 with
  | nil => exact h
  | cons e events ih =>
    unfold runRefs
    exact ih (refStep c1 e) (refStep c2 e) (step_monotone c1 c2 e h)

/-! ### safe (entry-inc) vs bare lookup under one concurrent release -/

/-- A bare lookup emits no reference events; the id is handed out untouched. -/
def bareLookupEvents : List RefEvent := []

/-- The bare lookup does not change the reference count. -/
theorem bare_lookup_no_count_change (start : Nat) :
    runRefs start bareLookupEvents = start := by
  unfold bareLookupEvents runRefs
  rfl

/-- TOCTOU witness: at a single reference, one concurrent release frees the
    inner map under a bare in-flight id (the in-flight count reaches zero). -/
theorem bare_inflight_release_frees :
    runRefs 1 [RefEvent.dec] = 0 := by rfl

/-- A safe lookup takes an entry reference before the body runs. The in-flight
    event stream is therefore the entry inc followed by the concurrent release
    (the matching put happens only after the BPF program finishes). -/
def safeInflightEvents (body : List RefEvent) : List RefEvent :=
  RefEvent.inc :: body

/-- Under the safe lookup the same concurrent release leaves one reference in
    flight, so the inner map is not freed while the BPF program still holds it. -/
theorem safe_inflight_release_survives :
    runRefs 1 (safeInflightEvents [RefEvent.dec]) = 1 := by rfl

/-- The protection is exactly the entry reference: on the single-release
    interleaving the bare in-flight count is zero while the safe in-flight
    count is one, so the map is freed under bare but not under safe. -/
theorem inflight_paths_disagree :
    runRefs 1 [RefEvent.dec] = 0 ∧
    runRefs 1 (safeInflightEvents [RefEvent.dec]) = 1 := by
  constructor <;> rfl

/-! ### live-slot floor: references backing held slots are not releasable -/

/-- A floor-aware step: inc always adds; dec subtracts only while above the
    live count, otherwise it stays (the slot-held reference is not releasable). -/
def refStepFloor : Nat → Nat → RefEvent → Nat
  | _live, count, RefEvent.inc => count + 1
  | live, count, RefEvent.dec => if live < count then count - 1 else count

/-- Fold events under a fixed live-slot floor. -/
def runRefsFloor : Nat → Nat → List RefEvent → Nat
  | _live, count, [] => count
  | live, count, e :: rest =>
      runRefsFloor live (refStepFloor live count e) rest

/-- One floor-aware step never crosses below the live count. -/
theorem floor_step_keeps_live (live count : Nat) (e : RefEvent)
    (h : live ≤ count) : live ≤ refStepFloor live count e := by
  cases e
  · simp [refStepFloor] <;> omega
  · simp [refStepFloor]
    split <;> omega

/-- Any event stream leaves a count that started at/above the floor at/above it. -/
theorem live_floor_never_crossed (live start : Nat) (events : List RefEvent)
    (h : live ≤ start) : live ≤ runRefsFloor live start events := by
  induction events generalizing start with
  | nil => exact h
  | cons e events ih =>
    unfold runRefsFloor
    exact ih (refStepFloor live start e)
      (floor_step_keeps_live live start e h)

/-! ### concrete decide locks -/

/-- An inc then dec on count 3 returns to 3. -/
theorem concrete_inc_dec_balanced :
    runRefs 3 [RefEvent.inc, RefEvent.dec] = 3 := by rfl

/-- A dec at zero saturates and stays zero across repeated releases. -/
theorem concrete_dec_at_zero_saturates :
    runRefs 0 [RefEvent.dec, RefEvent.dec] = 0 := by rfl

/-- The in-flight contrast on concrete values: bare frees, safe survives. -/
theorem concrete_inflight_contrast :
    runRefs 1 [RefEvent.dec] = 0 ∧
    runRefs 1 (safeInflightEvents [RefEvent.dec]) = 1 :=
  inflight_paths_disagree

end BpftimeFormal.MapLookupRef
