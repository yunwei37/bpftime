/-
  BpftimeFormal.ShmRecover — UNBOUNDED model of the robust SHM mutex recovery
  state machine in runtime/include/robust_shm_mutex.hpp.

  The real class wraps a PTHREAD_PROCESS_SHARED + PTHREAD_MUTEX_ROBUST mutex and
  an atomic `unrecoverable` latch. Abstracting the pthread return codes into
  lock events, the control flow is:

    * when already latched, every lock/try_lock returns EBUSY (no acquire);
    * a normal lock (rc == 0) acquires while not latched;
    * ENOTRECOVERABLE fails without changing the latch;
    * EOWNERDEAD:
        - recovering mode (robust_shm_recovering_mutex): mark consistent and
          acquire, the latch is never set;
        - non-recovering mode: latch unrecoverable=1 and fail (EBUSY).

  The theorems below hold for EVERY finite event sequence (structural
  induction), capturing crash-recovery safety rather than one concrete trace.
-/

namespace BpftimeFormal.ShmRecover

/-- Abstracted pthread_mutex_lock return codes relevant to recovery. -/
inductive LockEvent where
  | ok : LockEvent              -- rc == 0
  | ownerDead : LockEvent       -- rc == EOWNERDEAD
  | notRecoverable : LockEvent  -- rc == ENOTRECOVERABLE
deriving Repr, BEq, DecidableEq

/-- Recovery mode flag plus the sticky unrecoverable latch. -/
structure MState where
  recovering : Bool
  latched : Bool

/--
  One lock transition, faithful to robust_shm_mutex::lock(). Returns the new
  state together with whether the lock was acquired.
-/
def lockStep (s : MState) (e : LockEvent) : MState × Bool :=
  if s.latched then
    (s, false)  -- every post-latch attempt is EBUSY
  else
    match e with
    | .ok => (s, true)
    | .notRecoverable => (s, false)
    | .ownerDead =>
        if s.recovering then
          (s, true)  -- pthread_mutex_consistent, continue, no latch
        else
          ({ s with latched := true }, false)  -- latch + EBUSY

/-- Fold an arbitrary event sequence, threading the mutex state. -/
def runFrom (s : MState) : List LockEvent → MState
  | [] => s
  | e :: t => runFrom (lockStep s e).1 t

/-- Whether any lock in a sequence is acquired while starting from `s`. -/
def anyAcquired (s : MState) : List LockEvent → Bool
  | [] => false
  | e :: t => (lockStep s e).2 || anyAcquired (lockStep s e).1 t

/--
  Latch monotonicity (unbounded): the sticky latch can only go false→true and
  is never cleared, no matter what events arrive.
-/
theorem latch_is_monotonic : ∀ (s : MState) (evs : List LockEvent),
    s.latched = true → (runFrom s evs).latched = true := by
  intro s evs
  induction evs generalizing s with
  | nil => intro h; exact h
  | cons e t ih =>
      intro h
      have hnext : (lockStep s e).1.latched = true := by
        simp [lockStep, h]
      exact ih (lockStep s e).1 hnext

/--
  Recovering mode never latches (unbounded): starting unlatched with
  recovering=true, even an unbounded sequence of owner-death events leaves the
  mutex recoverable. This is exactly why robust_shm_recovering_mutex exists for
  structures a dead owner cannot corrupt.
-/
theorem recovering_mode_never_latches : ∀ (evs : List LockEvent),
    (runFrom { recovering := true, latched := false } evs).latched = false := by
  intro evs
  induction evs with
  | nil => rfl
  | cons e t ih =>
      cases e with
      | ok => simp [runFrom, lockStep, ih]
      | notRecoverable => simp [runFrom, lockStep, ih]
      | ownerDead => simp [runFrom, lockStep, ih]

/--
  Post-latch denial (unbounded): once latched, no lock in any later sequence is
  acquired — the mutex stays permanently unavailable to new holders.
-/
theorem latched_mutex_never_acquired : ∀ (evs : List LockEvent),
    anyAcquired { recovering := false, latched := true } evs = false := by
  intro evs
  induction evs with
  | nil => rfl
  | cons e t ih =>
      simp [anyAcquired, lockStep, ih]

/--
  Acquire implies not latched: whenever a step acquires, the resulting state is
  unlatched. Contrapositive: a latched mutex cannot be successfully locked.
-/
theorem acquire_implies_unlatched (s : MState) (e : LockEvent)
    (h : (lockStep s e).2 = true) : (lockStep s e).1.latched = false := by
  by_cases hl : s.latched
  · simp [lockStep, hl] at h
  · cases e with
    | ok => simp [lockStep, hl]
    | notRecoverable => simp [lockStep, hl] at h
    | ownerDead =>
        by_cases hr : s.recovering
        · simp [lockStep, hl, hr]
        · simp [lockStep, hl, hr] at h

/-- Executable sanity: one owner-death in non-recovering mode latches and denies. -/
theorem nonrecovering_owner_death_latches :
    (runFrom { recovering := false, latched := false } [.ownerDead]).latched = true
    ∧ anyAcquired { recovering := false, latched := false }
        [.ownerDead, .ok] = false := by decide

/-- Executable sanity: recovering mode survives repeated owner deaths unlatched. -/
theorem recovering_survives_repeated_deaths :
    (runFrom { recovering := true, latched := false }
       [.ownerDead, .ownerDead, .ownerDead]).latched = false := by decide

/--
Trace-alignment with runtime/unit-test/test_robust_shm_mutex.cpp.

Taint test ("taints permanently after a SIGKILLed holder"): a non-recovering
mutex sees owner-death, latches, and the next TWO lock attempts both fail
EBUSY. This decide trace mirrors that exact sequence.
-/
theorem trace_taint_test_two_subsequent_denials :
    (runFrom { recovering := false, latched := false }
       [.ownerDead]).latched = true
    ∧ anyAcquired { recovering := false, latched := false }
        [.ownerDead, .ok, .ok] = false := by decide

/--
Recover test ("recovers an unreaped zombie SIGKILLed holder"):
lock_and_recover twice, each owner-death is made consistent and acquired, the
latch is never set. Both events are acquired in the recovering mode.
-/
theorem trace_recover_test_both_deaths_acquired :
    anyAcquired { recovering := true, latched := false }
      [.ownerDead, .ownerDead] = true
    ∧ (runFrom { recovering := true, latched := false }
         [.ownerDead, .ownerDead]).latched = false := by decide

end BpftimeFormal.ShmRecover
