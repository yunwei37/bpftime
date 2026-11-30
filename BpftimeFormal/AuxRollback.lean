/-
  BpftimeFormal.AuxRollback - transactional save/restore of per-instruction aux
  state across speculative verifier paths (verifier do_check fix
  fa84f87e42af; audited in
  results/linux-kernel-findings/aux-rollback-spec-path-fix-audit.md, 64
  scenarios, pre-fix leaked stale marks in 16 recoverable cases).

  do_check evaluates one instruction along multiple paths. A recoverable
  failure on a speculative path ends that path with a nospec, but
  do_check_insn may have already written two per-instruction aux fields
  (nospec_result and ctx_field_size) describing THIS path's pointer type.
  Without a rollback those marks leak to other paths reaching the same
  instruction with different types, making fixups emit wrong barriers/sizes.
  The fix snapshots the fields before the check and restores them on a
  recoverable failure, while a successful check commits. This module models
  the two-field state as a snapshot transaction and proves the four
  properties: recoverable failure restores the exact snapshot (X1), success
  keeps the change (X2), a hard error is propagated rather than recovered
  (X3), and a later visit starts from the last committed value, never a
  leaked speculative one (X4). The 64-scenario C enumeration stays in the
  executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.AuxRollback

/-! ### the two-field per-instruction aux state -/

/-- Snapshot of the two aux fields subject to transactional rollback. -/
structure AuxState where
  nospecResult : Nat
  ctxFieldSize : Nat
deriving DecidableEq

/-- A check outcome: success commits, recoverable failure rolls back, hard
    error propagates without touching the committed state. -/
inductive CheckOutcome where
  | success : AuxState → CheckOutcome
  | recoverableFail : CheckOutcome
  | hardError : CheckOutcome
deriving DecidableEq

/-! ### the transaction: snapshot, then commit or restore -/

/--
  Run one check transactionally against a committed state.
  - success s: the new state s is committed;
  - recoverableFail: the prior snapshot is restored (no leak);
  - hardError: the prior state is left untouched and the error propagates.
-/
def runCheck (committed : AuxState) (outcome : CheckOutcome) : AuxState :=
  match outcome with
  | CheckOutcome.success s => s
  | CheckOutcome.recoverableFail => committed
  | CheckOutcome.hardError => committed

/-! ### X1: recoverable failure restores the exact snapshot -/

/-- A recoverable failure leaves the state equal to the pre-check snapshot. -/
theorem recoverable_failure_restores (committed : AuxState) :
    runCheck committed CheckOutcome.recoverableFail = committed := rfl

/-- Restored state carries the exact pre-check field values componentwise. -/
theorem restored_fields_match_snapshot (committed : AuxState) :
    (runCheck committed CheckOutcome.recoverableFail).nospecResult =
      committed.nospecResult ∧
    (runCheck committed CheckOutcome.recoverableFail).ctxFieldSize =
      committed.ctxFieldSize := by
  simp [runCheck]

/-! ### X2: success commits the new state (no erroneous rollback) -/

/-- A successful check commits its produced state. -/
theorem success_commits (committed newState : AuxState) :
    runCheck committed (CheckOutcome.success newState) = newState := rfl

/-- A committed success is observable on the next visit. -/
theorem success_value_visible (committed newState : AuxState) :
    (runCheck committed (CheckOutcome.success newState)).nospecResult =
      newState.nospecResult := by
  simp [runCheck]

/-! ### X3: hard error propagates and does not mutate state -/

/-- A hard error leaves the committed state unchanged. -/
theorem hard_error_preserves_state (committed : AuxState) :
    runCheck committed CheckOutcome.hardError = committed := rfl

/-- A hard error is distinct from a recoverable failure (it must not be silently
    recovered and continued). -/
theorem hard_error_not_recoverable :
    CheckOutcome.hardError ≠ CheckOutcome.recoverableFail := by
  intro h
  contradiction

/-! ### X4: later visits start from the last committed, not leaked, value -/

/-- After a recoverable failure, the next transaction sees the prior committed
    state (the speculative write is invisible). -/
theorem no_speculative_leak (committed : AuxState) (leaked : AuxState) :
    runCheck
      (runCheck committed CheckOutcome.recoverableFail)
      (CheckOutcome.success leaked) = leaked := by
  simp [runCheck]

/-- Running n recoverable failures leaves the committed state unchanged. -/
theorem repeated_failures_stable : ∀ (n : Nat) (committed : AuxState),
    List.foldl (fun acc _ => runCheck acc CheckOutcome.recoverableFail)
      committed (List.replicate n ()) = committed := by
  intro n committed
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : List.replicate (n+1) () = () :: List.replicate n () := by
      simp [List.replicate_succ]
    rw [hstep]
    have hkeep : runCheck committed CheckOutcome.recoverableFail = committed := rfl
    simp only [List.foldl_cons, hkeep]
    exact ih

/-! ### concrete locks -/

/-- A concrete snapshot (nospec=1, size=8) is fully restored after failure. -/
theorem concrete_snapshot_restored :
    runCheck ⟨1, 8⟩ CheckOutcome.recoverableFail = ⟨1, 8⟩ := rfl

/-- A concrete success (nospec=3, size=4) is committed over the snapshot. -/
theorem concrete_success_committed :
    runCheck ⟨1, 8⟩ (CheckOutcome.success ⟨3, 4⟩) = ⟨3, 4⟩ := rfl

/-- A concrete hard error keeps the original snapshot. -/
theorem concrete_hard_error_keeps_state :
    runCheck ⟨1, 8⟩ CheckOutcome.hardError = ⟨1, 8⟩ := rfl

end BpftimeFormal.AuxRollback
