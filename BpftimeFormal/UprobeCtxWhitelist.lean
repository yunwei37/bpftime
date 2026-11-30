/-
  BpftimeFormal.UprobeCtxWhitelist — UNBOUNDED prefix-containment theorems for
  the uprobe BPF pt_regs write whitelist (bpf-next fcd1857c35eb, fix
  ca44731a7009 for the privilege-escalation issue introduced by 7384893d970e;
  audited in results/linux-kernel-findings/uprobe-ctx-write-whitelist-audit.md,
  fix-correctness confirmed).

  Each architecture defines arch_uprobe_regs_writable(off, size) as a PREFIX
  test: the write byte interval [off, off+size) must end at or before the offset
  of the first privileged control field (x86 orig_rax, arm64 pstate, riscv
  status). User general-purpose registers occupy exactly that prefix; the
  privileged fields start at the boundary and are never writable. Architectures
  without an opt-in fall back to the __weak fail-safe that denies every write.

  The exact per-architecture byte offsets are pinned by the executable layout
  gate (kernel-slices/uprobe_ctx); this module proves, for an abstract boundary,
  the structural invariants W1 (only the GPR prefix is allowed), W2 (privileged
  fields are denied) and W3 (a write cannot straddle the boundary), plus the
  fail-safe default and the no-wrap consequence of the bounded end.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.UprobeCtxWhitelist

/--
  A write of `size` bytes starting at `off` is accepted on an architecture
  whose first privileged field sits at byte offset `boundary` exactly when the
  whole byte interval is contained in the general-purpose prefix.
-/
def writable (boundary off size : Nat) : Prop := off + size ≤ boundary

/-! ### W3: the prefix boundary cannot be straddled -/

/-- A writable access ends at or before the privileged-field boundary. -/
theorem writable_ends_before_boundary (boundary off size : Nat)
    (h : writable boundary off size) : off + size ≤ boundary := h

/-- A write whose end crosses the boundary is rejected even if it starts inside
    the GPR prefix (the cross-field / partial-privileged write case). -/
theorem crossing_write_denied (boundary off size : Nat)
    (hcross : boundary < off + size) : ¬ writable boundary off size := by
  unfold writable
  omega

/-- An access ending exactly on the boundary is the last legal prefix write. -/
theorem boundary_exact_end_allowed (boundary off size : Nat)
    (h : off + size = boundary) : writable boundary off size := by
  unfold writable
  exact Nat.le_of_eq h

/-- One byte past the boundary end is rejected. -/
theorem one_past_boundary_denied (boundary off size : Nat)
    (h : off + size = boundary + 1) : ¬ writable boundary off size := by
  unfold writable
  omega

/-! ### W2: privileged fields (at/after the boundary) are never writable -/

/-- A write starting at or after the privileged boundary is always denied. -/
theorem privileged_start_denied (boundary off size : Nat)
    (hstart : boundary ≤ off) (hpos : 0 < size) :
    ¬ writable boundary off size := by
  unfold writable
  omega

/-- The first privileged field itself (offset = boundary) cannot be written. -/
theorem first_privileged_field_denied (boundary size : Nat) (hpos : 0 < size) :
    ¬ writable boundary boundary size :=
  privileged_start_denied boundary boundary size (Nat.le_refl _) hpos

/-- Whatever the size, a privileged offset is never accepted. -/
theorem no_size_makes_privileged_writable (boundary off size : Nat)
    (hstart : boundary ≤ off) (hpos : 0 < size) :
    ¬ writable boundary off size :=
  privileged_start_denied boundary off size hstart hpos

/-! ### W1: writable accesses stay inside the general-purpose prefix -/

/-- A writable access never starts past the boundary. -/
theorem writable_start_within_prefix (boundary off size : Nat)
    (h : writable boundary off size) : off ≤ boundary := by
  unfold writable at h
  omega

/-- A writable access has a size no larger than the whole prefix region. -/
theorem writable_size_within_prefix (boundary off size : Nat)
    (h : writable boundary off size) : size ≤ boundary := by
  unfold writable at h
  omega

/-- The bounded end cannot wrap: both operands stay at or below the boundary. -/
theorem writable_no_wrap (boundary off size : Nat)
    (h : writable boundary off size) :
    off ≤ boundary ∧ size ≤ boundary ∧ off + size ≤ boundary := by
  unfold writable at h
  omega

/-- Shrinking an accepted write (same start, fewer bytes) stays accepted. -/
theorem shrink_keeps_writable (boundary off size1 size2 : Nat)
    (h : writable boundary off size1) (h2 : size2 ≤ size1) :
    writable boundary off size2 := by
  show off + size2 ≤ boundary
  have h3 : off + size1 ≤ boundary := h
  omega

/-- Moving the start earlier while keeping the same end stays accepted. -/
theorem earlier_start_keeps_writable (boundary off1 off2 size : Nat)
    (h : writable boundary off2 size) (hle : off1 ≤ off2) :
    writable boundary off1 size := by
  show off1 + size ≤ boundary
  have h3 : off2 + size ≤ boundary := h
  omega

/-! ### boundary monotonicity and the GPR/privileged partition -/

/-- A larger privileged boundary allows a superset of writes. -/
theorem larger_boundary_permits_more (b1 b2 off size : Nat)
    (h : b1 ≤ b2) (hw : writable b1 off size) : writable b2 off size := by
  show off + size ≤ b2
  have h3 : off + size ≤ b1 := hw
  omega

/-- The allowed byte set is the prefix interval [0, boundary); every offset is
    either inside it or at/above the privileged boundary. -/
theorem prefix_partition (boundary i : Nat) :
    (i < boundary) ∨ (boundary ≤ i) := by omega

/-- An offset inside the prefix is a general-purpose byte, below the boundary. -/
theorem inside_prefix_is_gpr_region (boundary i : Nat) (h : i < boundary) :
    i ≤ boundary := Nat.le_of_lt h

/-! ### fail-safe default for architectures without an opt-in -/

/-- The __weak fallback policy denies every write on an unported architecture. -/
def failSafeWritable (off size : Nat) : Prop := False

/-- The fail-safe policy denies every write regardless of offset or size. -/
theorem failsafe_denies_all (off size : Nat) : ¬ failSafeWritable off size := by
  unfold failSafeWritable
  intro h
  exact h

/-- Even a zero-offset, in-prefix write is denied under the fail-safe default. -/
theorem failsafe_denies_first_gpr_write (size : Nat) :
    ¬ failSafeWritable 0 size := failsafe_denies_all 0 size

/-- The fail-safe policy is stricter than every concrete prefix policy: nothing
    it accepts is required, and any fail-safe acceptance (none exists) would be
    accepted by the prefix policy. -/
theorem failsafe_stricter_than_any_prefix (boundary off size : Nat) :
    failSafeWritable off size → writable boundary off size := by
  unfold failSafeWritable
  intro h
  exact False.elim h

end BpftimeFormal.UprobeCtxWhitelist
