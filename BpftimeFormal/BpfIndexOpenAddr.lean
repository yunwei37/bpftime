/-
  BpftimeFormal.BpfIndexOpenAddr - architecture-independent invariants of the
  kernel/bpf/cfg.c bpf_index open-addressing table (index_slot /
  bpf_index_find / bpf_index_add).

  Source audit: results/cfg-index-sort-20261129.md (7186 checks, zero failures
  under both the GOLDEN_RATIO and an identity collision hash). A wrong lookup in
  this index misses a CFG edge. We do not re-run the concrete hash distribution
  or the allocator behaviour (the C harness owns those); we formalise the
  hash-independent invariants that keep every probe inside the table and every
  stored value decodable: linear probing advances modulo the capacity, the
  free-slot marker 0 can never collide with a stored next_val = val + 1, find
  decodes val + 1 back to val, an empty table returns -1, and a half-full grow
  quadruples the capacity so the new table is no longer at the grow threshold
  while the entry count is preserved. No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.BpfIndexOpenAddr

/-! ### capacity and the linear-probe step -/

def capacity (bits : Nat) : Nat :=
  2 ^ bits

theorem capacity_positive (bits : Nat) :
    0 < capacity bits := by
  simp [capacity] <;> apply Nat.pow_pos <;> decide

/-- One linear-probe step: `(i + 1) & (2^bits - 1)`, modelled as modulo. -/
def nextIdx (bits i : Nat) : Nat :=
  (i + 1) % capacity bits

/-- A probe step never leaves the table. -/
theorem next_idx_in_range (bits i : Nat)
    (_h : i < capacity bits) :
    nextIdx bits i < capacity bits := by
  simp [nextIdx, capacity] <;> apply Nat.mod_lt <;> exact capacity_positive bits

/-- After any number k of probe steps the position is still a valid index. -/
theorem probe_position_in_range (bits start k : Nat) :
    (start + k) % capacity bits < capacity bits :=
  Nat.mod_lt (start + k) (capacity_positive bits)

/-! ### the next_val = val + 1 encoding and the free marker -/

/-- A slot is free exactly when next_val is 0. -/
def freeMarker : Nat := 0

/-- A stored entry records value + 1 so that 0 is reserved for "free". -/
def encode (val : Nat) : Nat :=
  val + 1

theorem encoded_entry_is_never_free (val : Nat) :
    encode val ≠ freeMarker := by
  simp [encode, freeMarker]

theorem encode_decode_roundtrip (val : Nat) :
    encode val - 1 = val := by
  simp [encode]

/-- find returns next_val - 1; an encoded entry decodes back to its value. -/
theorem stored_entry_decodes (val : Nat)
    (stored : Nat) (h : stored = encode val) :
    stored - 1 = val := by
  rw [h] <;> simp [encode]

/-! ### find on an empty table -/

/-- bpf_index_find returns -1 when cnt is zero, otherwise next_val - 1. -/
def indexFind (cnt stored : Nat) : Int :=
  if cnt = 0 then -1 else (stored : Int) - 1

theorem empty_table_find_returns_neg_one (stored : Nat) :
    indexFind 0 stored = -1 := by
  simp [indexFind]

theorem nonempty_find_decodes_value (k val : Nat) :
    indexFind (k + 1) (encode val) = (val : Int) := by
  simp [indexFind, encode] <;> omega

/-! ### half-full grow: capacity quadruples and leaves headroom -/

/-- The kernel grows when 2 * cnt reaches capacity - 1. -/
def shouldGrow (cnt bits : Nat) : Bool :=
  2 * cnt ≥ capacity bits - 1

theorem grow_quadruples_capacity (bits : Nat) :
    capacity (bits + 2) = 4 * capacity bits := by
  unfold capacity <;> rw [Nat.pow_add] <;> simp [Nat.mul_comm]

/-- A table that cannot hold more entries than its slots is below the grow
    threshold immediately after the capacity is quadrupled. -/
theorem post_grow_below_threshold (cnt bits : Nat)
    (hcap : cnt < capacity bits) :
    2 * cnt < capacity (bits + 2) - 1 := by
  have hq := grow_quadruples_capacity bits
  rw [hq] <;> have hp := capacity_positive bits <;> omega

theorem below_threshold_means_no_grow (cnt bits : Nat)
    (h : 2 * cnt < capacity bits - 1) :
    shouldGrow cnt bits = false := by
  unfold shouldGrow <;> simp [Nat.not_le] <;> omega

/-- Reaching half of the capacity is exactly what trips the grow condition. -/
theorem half_full_trips_grow (bits : Nat) :
    shouldGrow (capacity bits / 2) bits := by
  simp [shouldGrow, capacity] <;> cases bits with
  | zero => decide
  | succ b => simp [Nat.pow_succ] <;> omega

/-! ### concrete locks -/

theorem concrete_grow_thresholds :
    shouldGrow 4 3 = true ∧
    shouldGrow 3 3 = false := by
  decide

theorem concrete_probe_wrap :
    nextIdx 3 7 = 0 ∧
    nextIdx 3 0 = 1 ∧
    (7 + 100) % capacity 3 = 3 := by
  decide

theorem concrete_wrapped_probe_in_range :
    probe_position_in_range 3 7 100 :=
  probe_position_in_range 3 7 100
theorem concrete_encoding_and_find :
    encode 42 = 43 ∧
    encode 42 - 1 = 42 ∧
    indexFind 0 9 = -1 ∧
    indexFind 1 (encode 42) = 42 := by
  decide

end BpftimeFormal.BpfIndexOpenAddr
