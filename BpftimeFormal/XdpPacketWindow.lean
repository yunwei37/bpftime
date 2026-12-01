/-
  BpftimeFormal.XdpPacketWindow - the userspace XDP packet-window order/bounds
  invariant and the adjust_head / adjust_tail acceptance gates.

  Source audit: results/xdp-packet-window-audit-20261129.md (negative for memory
  safety, with a packet-window CBMC triad). The XDP helpers maintain the linear
  packet window invariant buffer_start <= data <= data_end <= buffer_end plus the
  Ethernet headroom data <= data_end - ETH_HLEN (14 bytes). xdp_adjust_tail
  computes new_end = data_end + delta as a signed move and rejects a window
  inversion (new_end < data) or an end outside [buffer_start, buffer_end];
  xdp_adjust_head computes new_data = data + offset and rejects a lost headroom
  (new_data + 14 > data_end) or a data pointer outside the backing buffer. We
  model the four-pointer window, the order and headroom predicates, and the two
  signed acceptance conditions over Int, then prove an accepted tail move keeps
  data <= new_end and an accepted head move keeps the Ethernet headroom and the
  lower bound, while inversion, overrun, headroom-loss and underflow are all
  rejected, with concrete decide locks on a sample window. This is a new
  subsystem with no prior XDP module and is distinct from the RingBuf admission
  modules (a circular shared buffer) and GetStackBounds (a stack pointer range).
  The memmove relocation and backing allocation stay in the runtime; no Mathlib
  tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.XdpPacketWindow

/-! ### the four-pointer linear packet window -/

def ethHeaderLen : Nat := 14

structure Window where
  bufStart : Nat
  data : Nat
  dataEnd : Nat
  bufEnd : Nat
deriving DecidableEq

/-- buffer_start <= data <= data_end <= buffer_end. -/
def validWindow (w : Window) : Bool :=
  w.bufStart ≤ w.data && w.data ≤ w.dataEnd && w.dataEnd ≤ w.bufEnd

/-- At least an Ethernet header (14 bytes) fits between data and data_end. -/
def headroomOk (w : Window) : Bool :=
  w.data + ethHeaderLen ≤ w.dataEnd

theorem headroom_implies_data_le_end (w : Window)
    (h : headroomOk w = true) :
    w.data ≤ w.dataEnd := by
  have hle : w.data + ethHeaderLen ≤ w.dataEnd := by
    simpa [headroomOk] using h
  omega

/-! ### adjust_tail: signed end move with inversion and bounds gates -/

def tailAccept (w : Window) (delta : Int) : Bool :=
  let newEnd : Int := (w.dataEnd : Int) + delta
  (w.bufStart : Int) ≤ newEnd &&
  (w.data : Int) ≤ newEnd &&
  newEnd ≤ (w.bufEnd : Int)

theorem accepted_tail_keeps_window_order (w : Window) (delta : Int)
    (h : tailAccept w delta = true) :
    (w.data : Int) ≤ (w.dataEnd : Int) + delta := by
  simp [tailAccept] at h
  exact h.1.2

theorem accepted_tail_stays_in_buffer (w : Window) (delta : Int)
    (h : tailAccept w delta = true) :
    (w.dataEnd : Int) + delta ≤ (w.bufEnd : Int) := by
  simp [tailAccept] at h
  exact h.2

theorem tail_inversion_is_rejected (w : Window) (delta : Int)
    (h : (w.dataEnd : Int) + delta < (w.data : Int)) :
    tailAccept w delta = false := by
  simp [tailAccept, h] <;> omega

/-! ### adjust_head: signed data move with headroom and bounds gates -/

def headAccept (w : Window) (offset : Int) : Bool :=
  let newData : Int := (w.data : Int) + offset
  (w.bufStart : Int) ≤ newData &&
  newData + (ethHeaderLen : Int) ≤ (w.dataEnd : Int) &&
  newData ≤ (w.bufEnd : Int)

theorem accepted_head_preserves_headroom (w : Window) (offset : Int)
    (h : headAccept w offset = true) :
    (w.data : Int) + offset + (ethHeaderLen : Int) ≤ (w.dataEnd : Int) := by
  simp [headAccept] at h
  exact h.1.2

theorem accepted_head_above_buffer_start (w : Window) (offset : Int)
    (h : headAccept w offset = true) :
    (w.bufStart : Int) ≤ (w.data : Int) + offset := by
  simp [headAccept] at h
  exact h.1.1

theorem head_losing_headroom_is_rejected (w : Window) (offset : Int)
    (h : (w.data : Int) + offset + (ethHeaderLen : Int) > (w.dataEnd : Int)) :
    headAccept w offset = false := by
  simp [headAccept, h] <;> omega

/-! ### concrete sample window and decide locks -/

def sampleWindow : Window :=
  { bufStart := 0, data := 16, dataEnd := 66, bufEnd := 128 }

theorem sample_window_is_valid_with_headroom :
    validWindow sampleWindow = true ∧
    headroomOk sampleWindow = true := by decide

theorem concrete_tail_locks :
    tailAccept sampleWindow 0 = true ∧
    tailAccept sampleWindow (-60) = false ∧
    tailAccept sampleWindow 100 = false := by decide

theorem concrete_head_locks :
    headAccept sampleWindow (-2) = true ∧
    headAccept sampleWindow 40 = false ∧
    headAccept sampleWindow (-20) = false := by decide

theorem eth_header_len_is_14 : ethHeaderLen = 14 := by rfl

end BpftimeFormal.XdpPacketWindow
