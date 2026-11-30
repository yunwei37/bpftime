/-
  BpftimeFormal.RingBufPollReadiness - the epoll/poll readiness predicates for
  the BPF ringbuf consumer and producer ends.

  Source audit:
  results/linux-kernel-findings/ringbuf-poll-readiness-contract-model.md
  (positive contract model of stable code; kernel/bpf/ringbuf.c
  ringbuf_map_poll_kern / ringbuf_map_poll_user / ringbuf_avail_data_sz). This
  is distinct from RingBufDrain (the peek/sample-release/drain lifecycle) and
  RingBufWakeup (the post-commit irq_work wake decision): here the axis is the
  readiness boolean returned to epoll on each poll end.

  The two poll entries share one wait queue but use opposite predicates over the
  available data size avail in [0, total], where total = mask + 1 is a power of
  two and reserve keeps new_prod - cons <= mask:
    kern (consumer): ready iff avail > 0, returning EPOLLIN|EPOLLRDNORM (0x41);
    user (producer): ready iff avail < total, returning EPOLLOUT|EPOLLWRNORM
                     (0x104); a full ring blocks.
  In overwrite mode avail = min (prod-cons) (prod-over). We prove the six
  contract invariants, the empty/full boundary complement, the overwrite min
  bound, and the non-overlapping read/write poll masks. The poll_wait
  registration ordering and wake-up re-poll interaction stay in the audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.RingBufPollReadiness

/-! ### available size, total capacity and the two readiness predicates -/

/-- Total ring capacity (a power of two, mask + 1). -/
def total (mask : Nat) : Nat := mask + 1

/-- Available data in normal mode is the producer/consumer position gap. -/
def availNormal (prodPos consPos : Nat) : Nat :=
  prodPos - consPos

/-- Available data in overwrite mode is the smaller of the two gaps. -/
def availOverwrite (prodPos consPos overPos : Nat) : Nat :=
  min (prodPos - consPos) (prodPos - overPos)

/-- Consumer (kern) readiness: at least one record is available. -/
def kernReady (avail : Nat) : Bool := 0 < avail

/-- Producer (user) readiness for a ring of the given total capacity: there is
    still room, i.e. avail has not reached total. -/
def userReady (avail cap : Nat) : Bool := avail < cap

/-- The poll masks reported, kept separate so read and write bits never mix. -/
def kernPollMask : Nat := 0x41
def userPollMask : Nat := 0x104

/-! ### P1: consumer ready iff avail > 0; an empty ring blocks -/

theorem kern_ready_when_data (avail : Nat) (h : 0 < avail) :
    kernReady avail = true := by
  simp [kernReady, h]

theorem empty_ring_kern_blocks :
    kernReady 0 = false := by
  simp [kernReady]

theorem kern_ready_iff_nonzero (avail : Nat) :
    kernReady avail = true ↔ avail ≠ 0 := by
  cases avail <;> simp [kernReady]

/-! ### P2: producer ready iff avail < total; a full ring blocks -/

theorem user_ready_with_room (avail cap : Nat) (h : avail < cap) :
    userReady avail cap = true := by
  simp [userReady, h]

theorem full_ring_user_blocks (cap : Nat) :
    userReady cap cap = false := by
  simp [userReady]

theorem user_ready_iff_below_cap (avail cap : Nat) :
    userReady avail cap = true ↔ avail < cap := by
  simp [userReady]

/-! ### P3: the empty/full boundary complements across the two ends -/

/-- An empty ring: the consumer blocks but the producer can write. -/
theorem empty_boundary_complement (cap : Nat) (hpos : 0 < cap) :
    kernReady 0 = false ∧ userReady 0 cap = true := by
  simp [kernReady, userReady, hpos]

/-- A full ring: the consumer can read but the producer blocks. -/
theorem full_boundary_complement (cap : Nat) (hpos : 0 < cap) :
    kernReady cap = true ∧ userReady cap cap = false := by
  simp [kernReady, userReady, hpos]

/-- For any interior avail (strictly between empty and full) both ends are ready,
    so the only blocking states are the two exact boundaries. -/
theorem interior_both_ready (avail cap : Nat) (hlo : 0 < avail) (hhi : avail < cap) :
    kernReady avail = true ∧ userReady avail cap = true := by
  simp [kernReady, userReady, hlo, hhi]

/-! ### P4: overwrite avail is a min, bounded and never exceeds either gap -/

theorem overwrite_avail_is_min (a b : Nat) :
    availOverwrite (a + b) b a = min a b := by
  simp [availOverwrite]
  <;> omega

/-- The overwrite avail never exceeds the producer-consumer gap. -/
theorem overwrite_le_consumer_gap (prodPos consPos overPos : Nat) :
    availOverwrite prodPos consPos overPos ≤ prodPos - consPos := by
  simp [availOverwrite]
  apply Nat.min_le_left

/-- The overwrite avail is bounded within [0, total] once the consumer gap is. -/
theorem overwrite_within_capacity (prodPos consPos overPos cap : Nat)
    (hgap : prodPos - consPos ≤ cap) :
    availOverwrite prodPos consPos overPos ≤ cap := by
  have hle : availOverwrite prodPos consPos overPos ≤ prodPos - consPos :=
    overwrite_le_consumer_gap prodPos consPos overPos
  exact Nat.le_trans hle hgap

/-! ### P6: the read and write poll masks are disjoint -/

/-- The two masks share no set bit: a poll reports either read or write events,
    never a mix. -/
theorem poll_masks_disjoint :
    Nat.land kernPollMask userPollMask = 0 := by
  decide

/-- The masks are the exact documented constants. -/
theorem poll_mask_constants :
    kernPollMask = 0x41 ∧ userPollMask = 0x104 := by
  decide

/-! ### concrete locks -/

/-- A four-slot ring (cap = 4) across the empty/interior/full grid. -/
theorem concrete_four_slot_ring :
    kernReady 0 = false ∧ userReady 0 4 = true ∧
    kernReady 2 = true ∧ userReady 2 4 = true ∧
    kernReady 4 = true ∧ userReady 4 4 = false := by
  decide

/-- A concrete overwrite min: gaps 3 and 5 yield avail 3. -/
theorem concrete_overwrite_min :
    availOverwrite 8 5 3 = 3 := by
  simp [availOverwrite] <;> decide

end BpftimeFormal.RingBufPollReadiness
