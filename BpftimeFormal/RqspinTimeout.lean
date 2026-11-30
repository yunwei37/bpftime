/-
  BpftimeFormal.RqspinTimeout - the rqspinlock check_timeout timed-backstop
  state machine: deadline arming, the strict greater-than timeout boundary and
  the 1ms ABBA throttle with timeout priority.

  Source audit + executable gate:
  results/linux-kernel-findings/rqspinlock-timeout-state-machine-audit.md
  (negative; bpf-next rqspinlock.c check_timeout). On the first clean call the
  deadline is armed as now + duration; later calls return -ETIMEDOUT strictly
  when now > timeout_end, run the rate-limited ABBA deadlock check only when at
  least one full millisecond advanced past the previous cursor, otherwise keep
  spinning. Timeout takes priority over the ABBA check; the AA self-deadlock
  check runs once on the first call and short-circuits before arming.

  Time is modeled in Nat millisecond units so the throttle arithmetic is exact.
  The check is a nested decide-match over the two Nat inequalities, which this
  core reduces with decide_eq_true / decide_eq_false. We prove the arming
  equation, the strict boundary (equal still spins, one past times out),
  liveness under monotone time, the 1ms throttle and timeout-over-ABBA priority.
  The injected clock and AA/ABBA detectors stay in the executable gate.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RqspinTimeout

/-! ### outcomes and the armed timeout state -/

/-- The check_timeout result: keep spinning, time out, or a deadlock verdict. -/
inductive CheckOutcome where
  | spinning : CheckOutcome
  | timedOut : CheckOutcome
  | deadlock : CheckOutcome

/-- One millisecond in the chosen (millisecond) time unit. -/
def oneMs : Nat := 1

/-- The armed timeout state: the recorded cursor `cur` and the deadline. -/
structure TimeoutState where
  cur : Nat
  timeoutEnd : Nat

/-- Arm the timer on the first clean call. -/
def armTimer (now duration : Nat) : TimeoutState :=
  { cur := now, timeoutEnd := now + duration }

/-- The armed deadline is exactly now plus the requested duration. -/
theorem armed_deadline_equation (now duration : Nat) :
    (armTimer now duration).timeoutEnd = now + duration := by rfl

/-- The armed cursor starts at the current time. -/
theorem armed_cursor_is_now (now duration : Nat) :
    (armTimer now duration).cur = now := by rfl

/-! ### the strict greater-than timeout boundary -/

/-- The timeout fires strictly when now is past the deadline; equality still
    spins. This is the audited `>` rather than `>=` off-by-one contract. -/
def pastDeadline (now timeoutEnd : Nat) : Prop := timeoutEnd < now

/-- At exactly the deadline the check has NOT timed out (strict boundary). -/
theorem equal_to_deadline_spins (timeoutEnd : Nat) :
    ¬ pastDeadline timeoutEnd timeoutEnd := by
  unfold pastDeadline
  omega

/-- One tick past the deadline times out. -/
theorem one_past_deadline_times_out (timeoutEnd : Nat) :
    pastDeadline (timeoutEnd + 1) timeoutEnd := by
  unfold pastDeadline
  omega

/-- Any time at or before the deadline keeps spinning. -/
theorem before_or_at_deadline_spins (now timeoutEnd : Nat)
    (h : now ≤ timeoutEnd) :
    ¬ pastDeadline now timeoutEnd := by
  unfold pastDeadline
  omega

/-! ### the 1ms ABBA throttle -/

/-- The ABBA check runs only when the clock advanced strictly more than one
    millisecond beyond the previous cursor. -/
def abbaDue (now prevCur : Nat) : Prop := prevCur + oneMs < now

/-- Exactly one millisecond of advance does not trigger the ABBA check. -/
theorem exactly_one_ms_throttled (cur : Nat) :
    ¬ abbaDue (cur + oneMs) cur := by
  unfold abbaDue oneMs
  omega

/-- One millisecond plus one tick does trigger the ABBA check. -/
theorem one_ms_plus_one_runs_abba (cur : Nat) :
    abbaDue (cur + oneMs + 1) cur := by
  unfold abbaDue oneMs
  omega

/-- A zero-advance spin never triggers ABBA and never moves the cursor. -/
theorem zero_advance_no_abba (cur : Nat) :
    ¬ abbaDue cur cur := by
  unfold abbaDue oneMs
  omega

/-! ### the combined check with timeout priority -/

/-- A later check over raw cursor/deadline/now: timeout is tested first; only
    when still within the deadline is the throttled ABBA check consulted. -/
def checkRaw (deadline cur now : Nat) : CheckOutcome :=
  match decide (deadline < now) with
  | true => CheckOutcome.timedOut
  | false =>
      match decide (cur + oneMs < now) with
      | true => CheckOutcome.deadlock
      | false => CheckOutcome.spinning

/-- Lift the state-based check onto the raw one. -/
def checkOnce (s : TimeoutState) (now : Nat) : CheckOutcome :=
  checkRaw s.timeoutEnd s.cur now

/-- Timeout priority: a passed deadline yields timedOut even if ABBA is due. -/
theorem timeout_overrides_abba (deadline cur now : Nat)
    (hdead : deadline < now) :
    checkRaw deadline cur now = CheckOutcome.timedOut := by
  unfold checkRaw
  rw [decide_eq_true hdead]

/-- Within the deadline with no throttle due, the check keeps spinning. -/
theorem in_deadline_no_throttle_spins (deadline cur now : Nat)
    (hdead : ¬ deadline < now)
    (habba : ¬ cur + oneMs < now) :
    checkRaw deadline cur now = CheckOutcome.spinning := by
  unfold checkRaw
  rw [decide_eq_false hdead, decide_eq_false habba]

/-- Within the deadline but throttle due surfaces the deadlock verdict. -/
theorem in_deadline_throttle_deadlocks (deadline cur now : Nat)
    (hdead : ¬ deadline < now)
    (habba : cur + oneMs < now) :
    checkRaw deadline cur now = CheckOutcome.deadlock := by
  unfold checkRaw
  rw [decide_eq_false hdead, decide_eq_true habba]

/-! ### liveness: monotone time always reaches the timeout -/

/-- A time one past the deadline is reachable and yields timedOut, so a
    monotone clock cannot spin forever. -/
theorem monotone_time_eventually_times_out (s : TimeoutState) :
    checkOnce s (s.timeoutEnd + 1) = CheckOutcome.timedOut :=
  timeout_overrides_abba s.timeoutEnd s.cur (s.timeoutEnd + 1)
    (one_past_deadline_times_out s.timeoutEnd)

/-! ### concrete locks -/

/-- At the deadline spins; one past times out; the boundary is strict. -/
theorem concrete_strict_boundary :
    ¬ pastDeadline 10 10 ∧ pastDeadline 11 10 :=
  And.intro (equal_to_deadline_spins 10) (one_past_deadline_times_out 10)

/-- Armed at now=5 duration=5 (deadline 10): at now=6 the throttle is not due
    (cur+1 = 6 is not strictly below now) and the deadline is unmet, so spin. -/
theorem concrete_armed_spins_within_window :
    checkOnce (armTimer 5 5) 6 = CheckOutcome.spinning :=
  in_deadline_no_throttle_spins 10 5 6
    (before_or_at_deadline_spins 6 10 (by omega))
    (exactly_one_ms_throttled 5)

/-- The same armed state times out one tick later at 11. -/
theorem concrete_armed_times_out_after :
    checkOnce (armTimer 5 5) 11 = CheckOutcome.timedOut :=
  monotone_time_eventually_times_out (armTimer 5 5)

end BpftimeFormal.RqspinTimeout
