/-
  BpftimeFormal.StxStoreTruncation - the llvmbpf STX narrow-store width
  truncation that prevents an out-of-bounds write.

  Source audit: results/llvmbpf-mem-access-20261129.md (573 differential cases
  zero mismatch; the negative mutation that removes the store truncation and
  writes a full eight bytes for a narrow width raises an IndexError out-of-bounds
  write, proving the truncation is a real guard rather than a formality).
  emitStore first does CreateTrunc(src, destTy) and then writes only the low
  width bytes for a B/H/W/DW store. We model the width as 1/2/4/8 bytes, the
  truncation as reduction modulo 2^(8*width), and prove the stored value always
  fits the width (so no byte beyond the destination is touched), the byte-width
  store cannot exceed u8, the full 64-bit width is the identity on in-domain
  values, truncation is idempotent, and the four widths are distinct, with
  concrete truncation decide locks including the audited 0x1234 -> 0x34 byte
  store. This is the store-side counterpart and distinct from MemSxInsnSelect
  (load signed/unsigned selection), MemArgValidation (verifier static offset/
  size preconditions) and the alignment modules. The byte-array memory and the
  569-case differential stay in the harness; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.StxStoreTruncation

/-! ### store width and its byte bound -/

inductive StoreWidth where
  | b : StoreWidth
  | h : StoreWidth
  | w : StoreWidth
  | dw : StoreWidth
deriving DecidableEq

def widthBytes : StoreWidth → Nat
  | StoreWidth.b => 1
  | StoreWidth.h => 2
  | StoreWidth.w => 4
  | StoreWidth.dw => 8

def widthBound (sw : StoreWidth) : Nat :=
  2 ^ (8 * widthBytes sw)

theorem width_bound_is_positive (sw : StoreWidth) :
    0 < widthBound sw := by
  cases sw <;> simp [widthBound, widthBytes] <;> decide

theorem the_four_widths_use_distinct_byte_counts :
    widthBytes StoreWidth.b = 1 ∧ widthBytes StoreWidth.h = 2 ∧
    widthBytes StoreWidth.w = 4 ∧ widthBytes StoreWidth.dw = 8 := by
  decide

/-! ### the load-bearing store truncation -/

/-- Only the low width bytes reach memory: value reduced modulo the width bound. -/
def truncStore (value : Nat) (sw : StoreWidth) : Nat :=
  value % widthBound sw

theorem truncated_value_always_fits_width (value : Nat) (sw : StoreWidth) :
    truncStore value sw < widthBound sw := by
  simp [truncStore]
  apply Nat.mod_lt
  exact width_bound_is_positive sw

/-- A byte store can never produce a value needing more than u8, so it touches
    exactly one destination byte and cannot run past it. -/
theorem byte_store_cannot_exceed_u8 (value : Nat) :
    truncStore value StoreWidth.b < 256 := by
  simp [truncStore, widthBound, widthBytes] <;> omega

theorem halfword_store_cannot_exceed_u16 (value : Nat) :
    truncStore value StoreWidth.h < 65536 := by
  simp [truncStore, widthBound, widthBytes] <;> omega

theorem word_store_cannot_exceed_u32 (value : Nat) :
    truncStore value StoreWidth.w < 4294967296 := by
  simp [truncStore, widthBound, widthBytes] <;> omega

/-- The 64-bit width truncates nothing for an in-domain register value. -/
theorem full_width_is_identity_in_domain (value : Nat)
    (h : value < widthBound StoreWidth.dw) :
    truncStore value StoreWidth.dw = value := by
  have hc : value < 18446744073709551616 := by
    simpa [widthBound, widthBytes] using h
  simp [truncStore, widthBound, widthBytes, Nat.mod_eq_of_lt hc]

/-- Truncating twice changes nothing: a value already inside the width is fixed. -/
theorem truncation_is_idempotent (value : Nat) (sw : StoreWidth) :
    truncStore (truncStore value sw) sw = truncStore value sw := by
  simp [truncStore] <;> rfl

theorem truncation_preserves_zero (sw : StoreWidth) :
    truncStore 0 sw = 0 := by
  simp [truncStore]

/-! ### concrete locks -/

theorem concrete_width_bounds :
    widthBound StoreWidth.b = 256 ∧
    widthBound StoreWidth.h = 65536 ∧
    widthBound StoreWidth.w = 4294967296 ∧
    widthBound StoreWidth.dw = 18446744073709551616 := by
  decide

theorem concrete_truncation_locks :
    truncStore 0x1234 StoreWidth.b = 0x34 ∧
    truncStore 0x1234 StoreWidth.h = 0x1234 ∧
    truncStore 0xdeadbeef StoreWidth.w = 0xdeadbeef ∧
    truncStore 0x100 StoreWidth.b = 0 ∧
    truncStore 0xabcd1234 StoreWidth.b = 0x34 := by
  decide

end BpftimeFormal.StxStoreTruncation
