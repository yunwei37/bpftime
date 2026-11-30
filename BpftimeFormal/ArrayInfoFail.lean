/-
  BpftimeFormal.ArrayInfoFail - the array_map_kernel_user init_map_fd
  info-failure path: fd cleanup state machine and the 1-byte fallback buffer
  overflow condition.

  Source audit: results/array-map-info-fail-finding-20261129.md (defect on
  mainline a0afcb8, fixed in fbd7d59). In init_map_fd the map_fd is opened via
  bpf_map_get_fd_by_id, then bpf_obj_get_info_by_fd is called. On the buggy
  path an info failure returned success WITHOUT closing/resetting map_fd and
  skipped value_data.resize, leaving:
    * map_fd open and >= 0, so later calls take the fast path and the bad state
      persists for the object's whole lifetime;
    * the fallback elem_lookup unconditionally copying _value_size bytes into a
      1-element SHM buffer, i.e. an out-of-bounds write whenever value_size > 1.
  The fix closes the fd, resets it to -1 and returns failure, so the three
  callers' existing `if (!init_map_fd())` guards fail cleanly and a transient
  info failure retries on the next call.

  We model the init outcome as an inductive state and the fd cleanup transition,
  then prove the buggy failure leaves a dangling open fd that fast-path
  precondition still treats as valid (the stuck-state witness), the fixed
  failure releases the fd so no open fd remains (clean failure), and the
  fallback copy is in-bounds only when value_size <= buffer capacity, so the
  1-byte buffer overflows for every larger value. The actual libbpf calls and
  the resource-pressure trigger stay in the source audit (not deterministically
  testable without mocks, per R099).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.ArrayInfoFail

/-! ### init state and the fd-cleanup transition -/

/-- The post-init fd state. The invalid marker -1 is represented by Nat zero
    here (a nonnegative tag space); a valid open fd is any tag > 0. -/
inductive InitState where
  | uninitialized : InitState
  | openFd (fdTag : Nat) : InitState
  | released : InitState

/-- A valid open fd is a positive tag; tag zero means no fd is held. -/
def fdHeld : InitState → Prop
  | InitState.uninitialized => False
  | InitState.openFd 0 => False
  | InitState.openFd (_n + 1) => True
  | InitState.released => False

/-! ### buggy vs fixed handling of an info failure -/

/-- The buggy info-failure handler keeps the freshly opened fd (returns success
    with the fd still open and no resize). -/
def buggyInfoFail (fdTag : Nat) : InitState := InitState.openFd fdTag

/-- The fixed handler releases the fd and marks the init as failed. -/
def fixedInfoFail : InitState := InitState.released

/-- After the buggy handler the fd is still considered held whenever it was a
    positive tag: the bad state that makes later calls take the fast path. -/
theorem buggy_fail_leaves_fd_held (fdTag : Nat) (h : 0 < fdTag) :
    fdHeld (buggyInfoFail fdTag) := by
  unfold buggyInfoFail fdHeld
  cases fdTag with
  | zero => omega
  | succ _ => trivial

/-- After the fixed handler no fd is held, so the callers' init guard fails and
    the next call re-runs the full acquisition (transient retry). -/
theorem fixed_fail_releases_fd : ¬ fdHeld fixedInfoFail := by
  unfold fixedInfoFail fdHeld
  trivial

/-- The two handlers disagree precisely on whether an fd survives the failure,
    which is the structural difference between the defect and the fix. -/
theorem buggy_vs_fixed_disagree (fdTag : Nat) (h : 0 < fdTag) :
    fdHeld (buggyInfoFail fdTag) ∧ ¬ fdHeld fixedInfoFail :=
  And.intro (buggy_fail_leaves_fd_held fdTag h) fixed_fail_releases_fd

/-- A successful init keeps a held fd; the fixed failure path is the only one
    that returns to the released state rather than an open one. -/
theorem success_holds_fd (fdTag : Nat) (h : 0 < fdTag) :
    fdHeld (InitState.openFd fdTag) := by
  unfold fdHeld
  cases fdTag with
  | zero => omega
  | succ _ => trivial

/-! ### fallback copy bounds: value_size vs the 1-byte buffer -/

/-- The SHM fallback buffer holds exactly one byte when resize was skipped. -/
def fallbackBufferCapacity : Nat := 1

/-- A copy fits only when the value size does not exceed the buffer capacity. -/
def copyFits (valueSize bufferCap : Nat) : Prop := valueSize ≤ bufferCap

/-- The fallback copy into the un-resized 1-byte buffer fits only for a value
    of size at most one. -/
theorem fallback_copy_fits_bound (valueSize : Nat) :
    copyFits valueSize fallbackBufferCapacity ↔ valueSize ≤ 1 := by
  unfold copyFits fallbackBufferCapacity
  rfl

/-- Every value larger than one byte overflows the un-resized fallback buffer:
    the out-of-bounds write condition triggered by the buggy init path. -/
theorem larger_value_overflows_one_byte_buffer (valueSize : Nat)
    (h : 1 < valueSize) :
    ¬ copyFits valueSize fallbackBufferCapacity := by
  rw [fallback_copy_fits_bound]
  omega

/-- A one-byte value is the largest value that still fits the fallback buffer. -/
theorem one_byte_value_fits :
    copyFits 1 fallbackBufferCapacity := by
  unfold copyFits fallbackBufferCapacity
  omega

/-- After the fix the buffer is resized to the real value size, so a correctly
    sized buffer always fits the value (capacity equals value size). -/
theorem resized_buffer_always_fits (valueSize : Nat) :
    copyFits valueSize valueSize := by
  unfold copyFits
  omega

/-! ### concrete decide locks -/

/-- The buggy handler on a positive fd leaves an open fd; the fixed releases it. -/
theorem concrete_handling_contrast :
    fdHeld (buggyInfoFail 4) ∧ ¬ fdHeld fixedInfoFail := by
  unfold buggyInfoFail fixedInfoFail fdHeld
  decide

/-- A 16-byte value overflows the 1-byte fallback buffer; a 1-byte value fits. -/
theorem concrete_overflow_and_fit :
    ¬ copyFits 16 fallbackBufferCapacity ∧
    copyFits 1 fallbackBufferCapacity := by
  unfold copyFits fallbackBufferCapacity
  decide

end BpftimeFormal.ArrayInfoFail
