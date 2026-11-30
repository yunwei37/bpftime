/-
  BpftimeFormal.UprobeSession - the uprobe_multi session-mode configuration and
  handler-return semantics.

  Source audit:
  results/linux-kernel-findings/kernel-uprobe-multi-link-refcount-lockorder-audit.md
  (negative conclusion, section 5). Session mode (is_uprobe_session) only adds a
  ret_handler and a session boolean; it reuses the identical
  attach/release/dealloc lifecycle as the non-session link, introducing no
  separate refcount path. The entry handler returns UPROBE_HANDLER_IGNORE only
  for session probes when the BPF program errors; the ret_handler always
  returns 0. This is behavioral with no memory-safety impact, but pinning it
  prevents a future change from wiring the IGNORE return or the ret_handler into
  the wrong (non-session) path.

  This is distinct from UretStackUnwind (the trap-backend return-address stack)
  and UprobeMultiLifecycle (registration/ownership) and UprobeFilterGuard
  (optional-task filter): here the axis is the session configuration flag and
  which handlers / return codes are enabled. We model the mode as an inductive
  flag and the handler table as a pattern-matched function, proving ret_handler
  exists only in session mode, the IGNORE-on-error return is gated on the same
  flag, and the ret_handler return is unconditionally zero.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UprobeSession

/-! ### session mode and the handler table -/

/-- Whether a link is created in session mode. -/
inductive SessionMode where
  | normal : SessionMode
  | session : SessionMode

/-- The entry-handler return code. -/
inductive HandlerReturn where
  | handled : HandlerReturn
  | ignore : HandlerReturn

/-- A ret_handler is present only in session mode; a normal link has none. -/
inductive RetHandler where
  | absent : RetHandler
  | present : RetHandler

/-- The configuration decides whether a return handler is installed. -/
def retHandlerFor : SessionMode → RetHandler
  | SessionMode.normal => RetHandler.absent
  | SessionMode.session => RetHandler.present

/-- On a BPF program error the entry handler returns IGNORE only for a session
    probe; a normal link still reports handled (the IGNORE path is session-only). -/
def entryReturnOnError : SessionMode → HandlerReturn
  | SessionMode.normal => HandlerReturn.handled
  | SessionMode.session => HandlerReturn.ignore

/-! ### ret_handler presence is gated on session mode -/

/-- A normal link installs no ret_handler. -/
theorem normal_has_no_ret_handler :
    retHandlerFor SessionMode.normal = RetHandler.absent := by rfl

/-- A session link installs a ret_handler. -/
theorem session_has_ret_handler :
    retHandlerFor SessionMode.session = RetHandler.present := by rfl

/-- The ret_handler is present if and only if the link is in session mode. -/
def retHandlerIffSession (mode : SessionMode) : Prop :=
  match mode with
  | SessionMode.normal =>
      retHandlerFor mode = RetHandler.absent
  | SessionMode.session =>
      retHandlerFor mode = RetHandler.present

/-- The configuration invariant holds for both modes. -/
theorem ret_handler_invariant (mode : SessionMode) :
    retHandlerIffSession mode := by
  cases mode with
  | normal =>
    unfold retHandlerIffSession
    exact normal_has_no_ret_handler
  | session =>
    unfold retHandlerIffSession
    exact session_has_ret_handler

/-- A normal link can never present a ret_handler (no accidental cross-wiring). -/
theorem no_ret_handler_in_normal_mode :
    retHandlerFor SessionMode.normal ≠ RetHandler.present := by
  rw [normal_has_no_ret_handler]
  intro h
  contradiction

/-! ### the IGNORE-on-error return is session-only -/

/-- A normal link reports handled even when the program errors. -/
theorem normal_error_is_handled :
    entryReturnOnError SessionMode.normal = HandlerReturn.handled := by rfl

/-- A session link returns IGNORE when the program errors. -/
theorem session_error_is_ignored :
    entryReturnOnError SessionMode.session = HandlerReturn.ignore := by rfl

/-- The IGNORE return never appears on the normal-link error path. -/
theorem ignore_only_in_session :
    entryReturnOnError SessionMode.normal ≠ HandlerReturn.ignore := by
  rw [normal_error_is_handled]
  intro h
  contradiction

/-- Session mode is precisely what enables both the ret_handler and the
    IGNORE-on-error return, so the two stay consistently gated on one flag. -/
theorem session_gates_both_features :
    entryReturnOnError SessionMode.session = HandlerReturn.ignore ∧
    retHandlerFor SessionMode.session = RetHandler.present :=
  And.intro session_error_is_ignored session_has_ret_handler

/-! ### ret_handler return is unconditionally zero -/

/-- The ret_handler return code, modeled as a constant: always zero regardless
    of mode, matching the audit's "ret_handler always returns 0". -/
def retHandlerReturn (_mode : SessionMode) : Nat := 0

/-- The ret_handler return is zero in both modes. -/
theorem ret_handler_always_zero (mode : SessionMode) :
    retHandlerReturn mode = 0 := by rfl

/-- Concrete lock: the two modes give the same zero ret_handler return. -/
theorem concrete_ret_return_zero_in_both_modes :
    retHandlerReturn SessionMode.normal = 0 ∧
    retHandlerReturn SessionMode.session = 0 := by
  simp [retHandlerReturn]

/-! ### concrete decide-style locks (rfl, no decide on inductives) -/

/-- The two modes select distinct ret_handler presence and error returns. -/
theorem concrete_mode_table :
    retHandlerFor SessionMode.normal = RetHandler.absent ∧
    retHandlerFor SessionMode.session = RetHandler.present ∧
    entryReturnOnError SessionMode.normal = HandlerReturn.handled ∧
    entryReturnOnError SessionMode.session = HandlerReturn.ignore := by
  simp [retHandlerFor, entryReturnOnError]

end BpftimeFormal.UprobeSession
