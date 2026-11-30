/-
  BpftimeFormal.ProgArrayFd - the prog_array userspace-fd encoding/sentinel
  distinction and the open/close fd lifetime balance.

  Source audit: results/prog-array-lifecycle-audit.md (negative, one narrow
  residual observation). Two pure facts are not covered by other modules.

  (1) Encoding: a userspace bpftime fake fd is encoded as a negative tag
      (-fd-2 in C) so it can never collide with the INVALID_ENTRY sentinel -1.
      We model the nonnegative tag space directly: tag(fd) = fd + 2, the invalid
      sentinel occupies tag 1 and 0 is reserved, so every encoded fd has tag >= 2
      and is distinct from the sentinel; encode/decode are inverse on the valid
      range and encode is injective (different fds get different tags).

  (2) Lifetime: the tail_call path opens a kernel fd and closes it on BOTH the
      success and failure paths, so opens and closes are balanced (net zero, no
      leak). The narrow residual is that a generic map_lookup helper on a kernel
      id slot opens an fd with no close available to the BPF program, so every
      such lookup leaks one fd (net +1). We model a saturating fd counter over
      open/close event streams and prove the balanced path returns to the
      starting count while the open-only path strictly raises it.

  The lock-free i32 vector bounds, thread_local snapshot and the actual
  GET_FD_BY_ID syscall/retry mechanics stay in the source audit and tests.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ProgArrayFd

/-! ### userspace fd encoding and the invalid-entry sentinel -/

/-- The invalid-entry sentinel occupies tag 1; tag 0 is reserved. -/
def invalidEntryTag : Nat := 1
def reservedTag : Nat := 0

/-- Encode a userspace fake fd (a nonnegative id) into its storage tag. The
    +2 shift keeps every real fd at tag >= 2, clear of the sentinel. -/
def encodeFd (fd : Nat) : Nat := fd + 2

/-- Decode a tag back to the fd; only tags >= 2 represent encoded fds. -/
def decodeFd (tag : Nat) : Nat := tag - 2

/-- Every encoded fd lands strictly above the invalid-entry sentinel. -/
theorem encoded_tag_above_sentinel (fd : Nat) :
    invalidEntryTag < encodeFd fd := by
  unfold encodeFd invalidEntryTag
  omega

/-- An encoded fd can never be mistaken for the invalid sentinel. -/
theorem encoded_tag_ne_sentinel (fd : Nat) :
    encodeFd fd ≠ invalidEntryTag := by
  unfold encodeFd invalidEntryTag
  omega

/-- Encode then decode is the identity on any fd (round trip). -/
theorem encode_decode_roundtrip (fd : Nat) :
    decodeFd (encodeFd fd) = fd := by
  unfold encodeFd decodeFd
  omega

/-- Encoding is injective: distinct fds produce distinct tags, so a slot cannot
    alias two different programs. -/
theorem encode_injective (fd1 fd2 : Nat)
    (h : encodeFd fd1 = encodeFd fd2) : fd1 = fd2 := by
  unfold encodeFd at h
  omega

/-- The sentinel itself is not a valid encoded fd (it decodes below the valid
    range), matching the runtime is_prog_fd validity check. -/
theorem sentinel_is_not_encoded_fd :
    ∀ fd : Nat, encodeFd fd ≠ invalidEntryTag :=
  encoded_tag_ne_sentinel

/-- Distinct concrete fds get distinct tags, both above the sentinel. -/
theorem concrete_encoding_separates :
    encodeFd 0 = 2 ∧ encodeFd 1 = 3 ∧ invalidEntryTag = 1 := by
  unfold encodeFd invalidEntryTag
  decide

/-! ### fd open/close lifetime over an event stream -/

/-- A fd lifetime event: an open (e.g. GET_FD_BY_ID) or a close. -/
inductive FdEvent where
  | open : FdEvent
  | close : FdEvent

/-- Saturating fd-count step: close at zero is a no-op so the Nat count never
    goes negative. -/
def fdStep : Nat → FdEvent → Nat
  | n, FdEvent.open => n + 1
  | 0, FdEvent.close => 0
  | n + 1, FdEvent.close => n

/-- Fold an event stream into the number of currently-open fds. -/
def runFd : Nat → List FdEvent → Nat
  | n, [] => n
  | n, e :: rest => runFd (fdStep n e) rest

/-- A close at zero is a no-op (no negative fd count). -/
theorem close_at_zero_noop : fdStep 0 FdEvent.close = 0 := by rfl

/-- An open followed by a close restores the starting count: the balanced
    tail_call success/failure pairing. -/
theorem open_close_balanced (start : Nat) :
    runFd start [FdEvent.open, FdEvent.close] = start := by rfl

/-- The tail_call kernel-fd path is one open then one close, so its net fd
    contribution is zero (no leak on either success or failure path). -/
theorem tail_call_no_fd_leak (start : Nat) :
    runFd start [FdEvent.open, FdEvent.close] = start :=
  open_close_balanced start

/-! ### the narrow residual: open without a close leaks one fd per lookup -/

/-- A generic map_lookup on a kernel id slot opens an fd but the BPF program has
    no way to close it, modeled as an open-only event stream. -/
def genericLookupEvents : List FdEvent := [FdEvent.open]

/-- Each such lookup raises the open-fd count by exactly one: the leak witness. -/
theorem generic_lookup_leaks_one_fd (start : Nat) :
    runFd start genericLookupEvents = start + 1 := by
  unfold genericLookupEvents runFd fdStep
  rfl

/-- Repeated generic lookups accumulate leaks without bound: k lookups add k
    open fds with no matching close. -/
theorem repeated_lookups_leak_k (start k : Nat) :
    runFd start (List.replicate k FdEvent.open) = start + k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    unfold runFd
    have hstep : fdStep start FdEvent.open = start + 1 := by rfl
    rw [hstep, ih (start + 1)] <;> omega

/-- The balanced path and the leaky path disagree after one lookup, which is the
    structural difference between tail_call and the generic helper. -/
theorem balanced_vs_leaky_disagree (start : Nat) :
    runFd start [FdEvent.open, FdEvent.close] ≠
    runFd start [FdEvent.open] := by
  intro heq
  have ho : runFd start [FdEvent.open] = start + 1 := by rfl
  simp only [open_close_balanced start, ho] at heq
  omega

/-! ### concrete decide locks -/

/-- Two opens and two closes return to the starting count. -/
theorem concrete_two_balanced :
    runFd 3 [FdEvent.open, FdEvent.open, FdEvent.close, FdEvent.close] = 3 :=
  by decide

/-- An open-only stream on count 3 reaches 4. -/
theorem concrete_leak_raises_count :
    runFd 3 genericLookupEvents = 4 := by
  unfold genericLookupEvents runFd fdStep
  rfl

end BpftimeFormal.ProgArrayFd
