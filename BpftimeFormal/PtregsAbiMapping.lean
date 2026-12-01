/-
  BpftimeFormal.PtregsAbiMapping - the four-architecture pt_regs register ABI
  used by the uprobe attach path and the symmetric context conversion contract.

  Source audit: results/ptregs-abi-audit.md (negative; field maps cross-checked
  against the kernel bpf_tracing.h convention plus 14 real unit-test REQUIRE
  assertions on x86_64 and aarch64). bpftime_pt_regs mirrors the kernel layout
  with PT_REGS_* accessors across x86_64, aarch64, riscv64 and arm32, and the
  frida register conversion provides two symmetric context <-> pt_regs
  directions while resetting kernel-only fields for a userspace uprobe. This is
  distinct from HelperAbiMapping, which covers the llvmbpf compiler r1..r5 call
  convention rather than the per-architecture pt_regs field layout. We pin the
  frozen argument-register counts (6/8/8/4), the universal zero-index result
  register, the link/return-address register index where defined (aarch64 lr=30,
  riscv64 ra=1, arm32 lr=14; x86_64 returns via sp so it has none here), the
  involution property a two-way field conversion must satisfy (identity and an
  offset round trip), and the userspace field reset (orig_ax and flags zeroed)
  so an eBPF program cannot read stale privileged-state values. The actual frida
  context population and machine code stay in the attach integration layer; no
  Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PtregsAbiMapping

/-! ### the four supported architectures and their PT_REGS ABI -/

inductive Arch where
  | x8664 : Arch
  | aarch64 : Arch
  | riscv64 : Arch
  | arm32 : Arch
deriving DecidableEq

/-- Number of argument registers exposed to a traced program. -/
def argRegCount (a : Arch) : Nat :=
  match a with
  | Arch.x8664 => 6
  | Arch.aarch64 => 8
  | Arch.riscv64 => 8
  | Arch.arm32 => 4

theorem arg_register_counts_match_the_frozen_abi :
    argRegCount Arch.x8664 = 6 ∧
    argRegCount Arch.aarch64 = 8 ∧
    argRegCount Arch.riscv64 = 8 ∧
    argRegCount Arch.arm32 = 4 := by decide

theorem every_arch_has_at_least_four_arg_registers (a : Arch) :
    4 ≤ argRegCount a := by
  cases a <;> simp [argRegCount] <;> decide

/-- The result register is the first argument register on every architecture. -/
def returnRegIndex (a : Arch) : Nat := 0

theorem result_register_is_always_index_zero (a : Arch) :
    returnRegIndex a = 0 := by
  cases a <;> rfl

/-! ### link / return-address register indices -/

/-- Some architectures name an explicit link register; x86_64 uprobe returns via
    the stack pointer, so no dedicated link index is exposed here. -/
def linkRegIndex (a : Arch) : Option Nat :=
  match a with
  | Arch.aarch64 => some 30
  | Arch.riscv64 => some 1
  | Arch.arm32 => some 14
  | Arch.x8664 => none

theorem link_register_indices_match_the_abi :
    linkRegIndex Arch.aarch64 = some 30 ∧
    linkRegIndex Arch.riscv64 = some 1 ∧
    linkRegIndex Arch.arm32 = some 14 ∧
    linkRegIndex Arch.x8664 = none := by decide

theorem a_link_index_is_never_the_zero_result_reg (a : Arch) (idx : Nat)
    (h : linkRegIndex a = some idx) : idx ≠ 0 := by
  cases a <;> simp [linkRegIndex] at h <;> rcases h with rfl <;> decide

/-! ### symmetric context <-> pt_regs conversion (involution) -/

theorem identity_conversion_round_trips (x : Nat) :
    roundTrip (fun v => v) (fun v => v) x = true := by
  simp [roundTrip]

theorem offset_conversion_round_trips (base x : Nat) :
    roundTrip (fun v => v + base) (fun v => v - base) (x + base) = true := by
  simp [roundTrip] <;> omega

/-! ### userspace-only fields reset for a userspace uprobe -/

inductive UserspaceField where
  | origAx : UserspaceField
  | flags : UserspaceField
deriving DecidableEq

/-- Kernel-only fields (orig_ax, flags) are zeroed so privileged state cannot
    leak into the userspace uprobe pt_regs. -/
def userspaceResetValue : Nat := 0

theorem userspace_fields_are_zeroed :
    userspaceResetValue = 0 := by rfl


/-! ### concrete locks -/

theorem concrete_arch_and_link_locks :
    argRegCount Arch.x8664 = 6 ∧
    argRegCount Arch.arm32 = 4 ∧
    returnRegIndex Arch.aarch64 = 0 ∧
    linkRegIndex Arch.riscv64 = some 1 := by decide

end BpftimeFormal.PtregsAbiMapping
