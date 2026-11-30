/-
  BpftimeFormal.UprobeFilterGuard - the uprobe_multi optional-task filter
  NULL-deref guard: a consumer .filter callback is installed if and only if the
  link holds a non-NULL task.

  Source audit:
  results/linux-kernel-findings/kernel-uprobe-multi-link-refcount-lockorder-audit.md
  (negative conclusion, section 2). uprobe_multi_link_filter dereferences
  uprobe->link->task->mm with no NULL check on task. task is optional: it is
  acquired only when the requested pid is nonzero (get_pid_task; a failed lookup
  returns -ESRCH). The dereference is safe because the consumer's .filter is
  installed on the very same condition (`if (pid) ...consumer.filter = ...`), so
  a system-wide link (pid 0) has task == NULL and a NULL .filter, meaning the
  callback is never present in its consumer. The invariant "filter set iff task
  non-NULL" is established at attach and never mutated afterward.

  This is distinct from UprobeMultiLifecycle (registration accounting,
  ownership phases and the cnt cap). We model the pid-to-task-to-filter decision
  as pattern-matched Nat/inductive data and prove the bidirectional invariant,
  the system-wide no-filter case, and that a present filter always has a task to
  dereference. The get_pid_task lookup and the RCU/SRCU grace periods stay in
  the source audit; this module pins the NULL-safety precondition the filter
  relies on.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UprobeFilterGuard

/-! ### optional task derived from the requested pid -/

/-- A task handle: absent for a system-wide link (pid 0), present otherwise. -/
inductive TaskHandle where
  | none : TaskHandle
  | some (taskId : Nat) : TaskHandle

/-- Whether a consumer filter callback is installed. -/
inductive FilterInstalled where
  | no : FilterInstalled
  | yes : FilterInstalled

/-- The attach decision: a zero pid means system-wide with no task; a nonzero
    pid acquires a task (modeled as present; a failed get_pid_task rejects the
    whole attach rather than yielding a null task with a filter). -/
def acquireTask (pid : Nat) : TaskHandle :=
  match pid with
  | 0 => TaskHandle.none
  | p + 1 => TaskHandle.some (p + 1)

/-- The filter is installed exactly when a task was acquired. -/
def installFilter : TaskHandle → FilterInstalled
  | TaskHandle.none => FilterInstalled.no
  | TaskHandle.some _ => FilterInstalled.yes

/-- The full attach composition maps a pid to its filter-installation decision. -/
def filterForPid (pid : Nat) : FilterInstalled :=
  installFilter (acquireTask pid)

/-! ### the bidirectional filter/task invariant -/

/-- A zero (system-wide) pid acquires no task. -/
theorem zero_pid_no_task : acquireTask 0 = TaskHandle.none := by rfl

/-- A nonzero pid always yields a present task. -/
theorem nonzero_pid_has_task (pid : Nat) (h : 0 < pid) :
    ∃ t : Nat, acquireTask pid = TaskHandle.some t := by
  cases pid with
  | zero => omega
  | succ p => exact ⟨p + 1, by rfl⟩

/-- Forward direction: a present task implies the filter is installed. -/
theorem task_present_implies_filter (taskId : Nat) :
    installFilter (TaskHandle.some taskId) = FilterInstalled.yes := by rfl

/-- Reverse direction: an absent task implies no filter is installed. -/
theorem task_absent_implies_no_filter :
    installFilter TaskHandle.none = FilterInstalled.no := by rfl

/-- The core invariant as a proposition over an arbitrary task handle: the
    filter is present exactly when the task is present. -/
def filterIffTask (handle : TaskHandle) : Prop :=
  match handle with
  | TaskHandle.none =>
      installFilter handle = FilterInstalled.no
  | TaskHandle.some _ =>
      installFilter handle = FilterInstalled.yes

/-- The invariant holds for every possible task handle (the attach-time
    guarantee that never mutates afterward). -/
theorem filter_task_invariant_holds (handle : TaskHandle) :
    filterIffTask handle := by
  cases handle with
  | none =>
    unfold filterIffTask
    exact task_absent_implies_no_filter
  | some t =>
    unfold filterIffTask
    exact task_present_implies_filter t

/-! ### system-wide link: no filter means the NULL task is never dereferenced -/

/-- A system-wide (pid 0) link never installs a filter, so the optional-task
    dereference path cannot run on its NULL task. -/
theorem system_wide_link_has_no_filter :
    filterForPid 0 = FilterInstalled.no := by
  unfold filterForPid
  rfl

/-- A per-pid link always installs a filter, and by construction that filter has
    a non-NULL task backing it. -/
theorem per_pid_link_filter_backed (pid : Nat) (h : 0 < pid) :
    filterForPid pid = FilterInstalled.yes := by
  unfold filterForPid
  rcases nonzero_pid_has_task pid h with ⟨t, ht⟩
  rw [ht]
  rfl

/-- There is no reachable state combining an absent task with an installed
    filter: the NULL-deref configuration is excluded by construction. -/
theorem no_null_task_with_filter (pid : Nat) :
    ¬ (acquireTask pid = TaskHandle.none ∧
       filterForPid pid = FilterInstalled.yes) := by
  intro conj
  have htask := conj.left
  have hfilter := conj.right
  unfold filterForPid at hfilter
  rw [htask, task_absent_implies_no_filter] at hfilter
  contradiction

/-! ### concrete decide locks -/

/-- pid 0 is system-wide (no filter); pid 7 is per-pid (filter installed). -/
theorem concrete_pid_filter_mapping :
    filterForPid 0 = FilterInstalled.no ∧
    filterForPid 7 = FilterInstalled.yes := by
  unfold filterForPid installFilter acquireTask
  simp

/-- The two filter outcomes are distinct constructors. -/
theorem concrete_filter_outcomes_distinct :
    FilterInstalled.no ≠ FilterInstalled.yes := by
  intro h
  contradiction

end BpftimeFormal.UprobeFilterGuard
