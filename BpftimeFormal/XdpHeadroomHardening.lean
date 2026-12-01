/-
  BpftimeFormal.XdpHeadroomHardening - the wrap-free headroom check that
  replaces an unsigned subtraction exposed to underflow.

  Source audit: results/xdp-headroom-hardening-proposal-20261129.md (an
  exhaustive equivalence verification across base addresses, buffer sizes and
  offsets showing zero behaviour change for legal inputs). The current
  bpftime_xdp_adjust_head tests data > data_end - ETH_HLEN, but data_end -
  ETH_HLEN is an unsigned subtraction that wraps when data_end < 14. The
  hardened form first rejects an inverted window (data_end < data), which makes
  the later data_end - data subtraction wrap-free, then checks the remaining
  gap is at least ETH_HLEN (14). This is distinct from XdpPacketWindow, which
  states the ideal Nat headroom invariant rather than why the unsigned rewrite
  cannot underflow. We prove that under an ordered window data <= data_end the
  subtraction data_end - data reconstructs the true gap (add_sub_of_le), the
  "gap < 14" test is equivalent to "data + 14 > data_end" without any wrap, an
  inverted window is always rejected by the hardened predicate, and lock the
  representative ordered/inverted/tight/boundary cases by decide, including the
  exact ETH_HLEN boundary (gap 14 accepted, gap 13 rejected). The actual helper
  rewrite stays in the runtime; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.XdpHeadroomHardening

/-! ### the wrap-prone and hardened headroom predicates -/

def ethHeaderLen : Nat := 14

/-- Old form: data > data_end - ETH_HLEN, unsafe when data_end < 14. -/
def oldHeadroomReject (data dataEnd : Nat) : Bool :=
  data > dataEnd - ethHeaderLen

/-- An inverted window has data past the frame end. -/
def windowInverted (data dataEnd : Nat) : Bool :=
  dataEnd < data

/-- The wrap-free remaining headroom, only meaningful after ordering. -/
def remainingHeadroom (data dataEnd : Nat) : Nat :=
  dataEnd - data

/-- Hardened form: reject inversion first, then a wrap-free gap test. -/
def hardenedReject (data dataEnd : Nat) : Bool :=
  windowInverted data dataEnd ||
  remainingHeadroom data dataEnd < ethHeaderLen

/-! ### ordering makes the unsigned subtraction wrap-free -/

theorem ordered_subtraction_reconstructs_the_gap (data dataEnd : Nat)
    (h : data ≤ dataEnd) :
    data + (dataEnd - data) = dataEnd :=
  Nat.add_sub_of_le h

theorem ordered_headroom_tests_are_equivalent (data dataEnd : Nat)
    (h : data ≤ dataEnd) :
    (dataEnd - data < ethHeaderLen) ↔
    (data + ethHeaderLen > dataEnd) := by
  omega

/-- A non-inverted window guarantees the subtraction input is ordered, so the
    hardened predicate never evaluates a wrapping unsigned subtraction. -/
theorem non_inverted_window_is_ordered (data dataEnd : Nat)
    (h : windowInverted data dataEnd = false) :
    data ≤ dataEnd := by
  simp [windowInverted] at h
  omega

/-! ### rejection behaviour -/

theorem inverted_window_is_always_rejected (data dataEnd : Nat)
    (h : windowInverted data dataEnd = true) :
    hardenedReject data dataEnd = true := by
  simp [hardenedReject, h]

theorem sufficient_headroom_is_accepted (data dataEnd : Nat)
    (h : remainingHeadroom data dataEnd ≥ ethHeaderLen)
    (ho : windowInverted data dataEnd = false) :
    hardenedReject data dataEnd = false := by
  simp [hardenedReject, ho, h]

/-! ### concrete decide locks -/

theorem concrete_ordered_window_is_wrap_free :
    remainingHeadroom 16 66 = 50 ∧
    hardenedReject 16 66 = false := by decide

theorem concrete_inverted_window_rejected :
    hardenedReject 70 66 = true := by decide

theorem concrete_tight_headroom_rejected :
    hardenedReject 60 66 = true ∧
    remainingHeadroom 60 66 = 6 := by decide

theorem exact_eth_hlen_boundary :
    hardenedReject 52 66 = false ∧
    hardenedReject 53 66 = true ∧
    remainingHeadroom 52 66 = 14 ∧
    remainingHeadroom 53 66 = 13 := by decide

theorem eth_header_len_is_14 : ethHeaderLen = 14 := by rfl

end BpftimeFormal.XdpHeadroomHardening
