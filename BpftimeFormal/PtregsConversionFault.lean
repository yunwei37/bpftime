/-
  BpftimeFormal.PtregsConversionFault - the x86_64 pt_regs materialization ABI
  with explicit faulty-conversion witnesses for a BPF helper's user context.

  PtregsAbiMapping owns the frozen ABI register-index and offset conversion
  (argument/return/link register slots); it does not model the runtime
  conversion that materializes a well-formed pt_regs from a user context. The
  parallel PtRegsAbi.lean modelled that with three variants in BitVec but never
  reached the branch. This is the pure Nat rebuild: the general-purpose
  registers are a slot function Nat -> Nat (no BitVec/Fin dependency), so the GP
  round-trip identity is definitional and closes by rfl for every slot with no
  finite bound.

  Production (convertFixed) copies all GP slots verbatim and sanitizes the four
  privileged fields (orig_ax = 0, flags = 0, cs = user CS 0x33, ss = user SS
  0x2b) regardless of any garbage pre-fill. Two faults are supplied as
  compilable definitions and refuted by witnesses:

    * convertBuggy copies every GP slot except rcx (index 15), which retains the
      pre-fill garbage, breaking the context->pt_regs->context round trip only
      at that slot while the sanitizers still hold;
    * convertAblated keeps the GP copy intact but drops every sanitizer, so the
      privileged fields retain garbage.

  The two faults land on distinct parts of the contract (GP identity vs field
  sanitization). No Mathlib import, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PtregsConversionFault

/-- Number of x86_64 general-purpose registers modeled in pt_regs. -/
def nGP : Nat := 17

/-- The rcx slot that the buggy variant fails to overwrite. -/
def cxIndex : Nat := 15

/-- x86_64 user code/segment selectors that a well-formed pt_regs must carry. -/
def userCS : Nat := 0x33
def userSS : Nat := 0x2b

/-- Pre-fill garbage a careless conversion could leave in place. -/
structure Garbage where
  origAx : Nat
  flags : Nat
  cs : Nat
  ss : Nat
  cx : Nat

/-- A materialized pt_regs: GP slot function plus the four privileged fields. -/
structure PtRegs where
  gp : Nat → Nat
  origAx : Nat
  flags : Nat
  cs : Nat
  ss : Nat

/-- Production: GP copied verbatim, privileged fields sanitized. -/
def convertFixed (src : Nat → Nat) (_g : Garbage) : PtRegs :=
  { gp := src, origAx := 0, flags := 0, cs := userCS, ss := userSS }

/-- Fault: every GP slot copied except rcx, which retains garbage. -/
def convertBuggy (src : Nat → Nat) (g : Garbage) : PtRegs :=
  { gp := fun i => if i == cxIndex then g.cx else src i
  , origAx := 0, flags := 0, cs := userCS, ss := userSS }

/-- Fault: GP copy intact but no clear and no selector synthesis. -/
def convertAblated (src : Nat → Nat) (g : Garbage) : PtRegs :=
  { gp := src, origAx := g.origAx, flags := g.flags, cs := g.cs, ss := g.ss }

/-! ### production contract: GP identity and full sanitization -/

/-- Every GP slot of the fixed conversion equals its source slot (definitional
    round trip, unbounded over slot index and register value). -/
theorem fixed_gp_identity (src : Nat → Nat) (g : Garbage) (i : Nat) :
    (convertFixed src g).gp i = src i := by rfl

/-- The fixed conversion sanitizes all four privileged fields. -/
theorem fixed_sanitizes (src : Nat → Nat) (g : Garbage) :
    (convertFixed src g).origAx = 0 ∧
    (convertFixed src g).flags = 0 ∧
    (convertFixed src g).cs = userCS ∧
    (convertFixed src g).ss = userSS := by
  simp [convertFixed] <;> rfl

/-- rcx is one of the modeled GP slots. -/
theorem cx_index_in_range : cxIndex < nGP := by decide

/-! ### buggy variant: GP round trip broken only at rcx -/

/-- Full definitional characterization of the buggy GP map. -/
theorem buggy_gp_characterization (src : Nat → Nat) (g : Garbage) (i : Nat) :
    (convertBuggy src g).gp i = (if i == cxIndex then g.cx else src i) := by rfl

/-- Slots other than rcx are still copied faithfully. -/
theorem buggy_preserves_other_slots (src : Nat → Nat) (g : Garbage) (i : Nat)
    (h : i ≠ cxIndex) : (convertBuggy src g).gp i = src i := by
  simp [convertBuggy, h]

def srcConst : Nat := 0x1122334455667788
def garbageCx : Nat := 0xDEADBEEF

theorem garbage_differs_source : garbageCx ≠ srcConst := by decide

/-- At rcx the buggy result is the garbage value, genuinely not the source
    register, so the round trip is violated at exactly that slot. -/
theorem buggy_cx_keeps_garbage (g : Garbage) (hg : g.cx = garbageCx)
    (src : Nat → Nat) (hs : src cxIndex = srcConst) :
    (convertBuggy src g).gp cxIndex = garbageCx ∧
    (convertBuggy src g).gp cxIndex ≠ src cxIndex := by
  simp [convertBuggy, hg, hs, garbage_differs_source] <;> decide

/-- The buggy variant still sanitizes the privileged fields (its defect is
    confined to the GP copy). -/
theorem buggy_still_sanitizes (src : Nat → Nat) (g : Garbage) :
    (convertBuggy src g).origAx = 0 ∧ (convertBuggy src g).cs = userCS := by
  simp [convertBuggy] <;> rfl

/-! ### ablated variant: sanitization dropped while GP stays intact -/

/-- The ablated GP copy is still the identity. -/
theorem ablated_gp_intact (src : Nat → Nat) (g : Garbage) (i : Nat) :
    (convertAblated src g).gp i = src i := by rfl

/-- The ablated conversion keeps the privileged-field garbage verbatim. -/
theorem ablated_keeps_privileged_garbage (src : Nat → Nat) (g : Garbage) :
    (convertAblated src g).origAx = g.origAx ∧
    (convertAblated src g).flags = g.flags ∧
    (convertAblated src g).cs = g.cs ∧
    (convertAblated src g).ss = g.ss := by
  simp [convertAblated] <;> rfl

/-- A concrete pre-fill with a nonzero orig_ax survives the ablated conversion,
    so the required sanitization visibly fails. -/
theorem ablated_fails_sanitize_witness :
    let g : Garbage := ⟨7, 7, 7, 7, 7⟩
    (convertAblated (fun _ => 0) g).origAx ≠ 0 := by decide

end BpftimeFormal.PtregsConversionFault
