/-
  BpftimeFormal.CallGraphMarkPropagation - the cfg.c call-graph mask
  propagation (bpf_call_graph_mark_callees / mark_callers) as a reflexive-
  transitive closure.

  Source audit: results/call-graph-mark-20261129.md (84 node checks,
  CALL_GRAPH_MARK_PARITY_HOLD; disabling the forward OR write or dropping the
  skip filter both fail the negative gate). mark_callees forwards a mask bit
  from any node in an SCC to every callee it can reach, and mark_callers
  aggregates reachable bits back to the callers while a node carrying the skip
  bit contributes nothing. Both only OR bits in and never clear them. We
  formalise the propagation over an abstract reflexive-transitive reachability
  relation (the same shape SccGraph uses): the forward result at v holds exactly
  when some node reaching v initially had the bit, which is monotone in the
  initial marks and is a fixed point under transitivity; the backward result is
  a node's own bit or a reachable non-skip node's bit, and a skip node that is
  the only marked reachable node cannot propagate back. A finite chain graph
  supplies executable decide locks. Distinct from SccGraph (SCC equivalence),
  BpfIndexOpenAddr (hashing) and SortInsnUniq (sorting). No mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CallGraphMarkPropagation

/-! ### reflexive-transitive reachability -/

def IsReachability (r : Nat → Nat → Prop) : Prop :=
  (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c)

/-! ### forward (callee) propagation -/

/-- v ends marked iff some node u that reaches v initially held the bit. -/
def forwardMark (r : Nat → Nat → Prop) (init : Nat → Bool) (v : Nat) : Prop :=
  ∃ u, r u v ∧ init u = true

theorem self_mark_is_kept (r : Nat → Nat → Prop) (hr : IsReachability r)
    (init : Nat → Bool) (v : Nat) (h : init v = true) :
    forwardMark r init v :=
  ⟨v, hr.1 v, h⟩

theorem forward_propagation_is_monotone (r : Nat → Nat → Prop)
    (init init' : Nat → Bool) (v : Nat)
    (hmono : ∀ x, init x = true → init' x = true) :
    forwardMark r init v → forwardMark r init' v := by
  intro h
  rcases h with ⟨u, hru, hi⟩
  exact ⟨u, hru, hmono u hi⟩

/-- Re-propagating from the closed marks adds no node: a node reached from an
    already-closed node is itself closed (transitivity). -/
theorem forward_closure_is_a_fixed_point (r : Nat → Nat → Prop)
    (hr : IsReachability r) (init : Nat → Bool) (v : Nat)
    (h : ∃ u, r u v ∧ forwardMark r init u) :
    forwardMark r init v := by
  rcases h with ⟨u, hru, hmu⟩
  rcases hmu with ⟨w, hrw, hi⟩
  exact ⟨w, hr.2 w u v hrw hru, hi⟩

/-! ### backward (caller) propagation with a skip bit -/

/-- u ends marked with its own bit, or a reachable node's bit whose skip flag is
    clear. -/
def backwardMark (r : Nat → Nat → Prop) (init : Nat → Bool)
    (skip : Nat → Bool) (u : Nat) : Prop :=
  init u = true ∨ ∃ v, r u v ∧ init v = true ∧ skip v = false

theorem backward_keeps_own_bit (r : Nat → Nat → Prop)
    (init : Nat → Bool) (skip : Nat → Bool) (u : Nat)
    (h : init u = true) :
    backwardMark r init skip u :=
  Or.inl h

/-- A skip node that is the only marked reachable node cannot send its bit back
    to the caller. -/
theorem skip_node_does_not_propagate_back (r : Nat → Nat → Prop)
    (init : Nat → Bool) (skip : Nat → Bool) (u v : Nat)
    (hself : init u = false) (_hr : r u v) (_hi : init v = true)
    (hskip : skip v = true)
    (honly : ∀ w, r u w → init w = true → w = v) :
    ¬ backwardMark r init skip u := by
  intro hb
  rcases hb with (hs | ⟨w, _, _, hns⟩)
  · simp [hself] at hs
  · have hw : w = v := honly w ‹r u w› ‹init w = true›
    rw [hw] at hns
    simp [hskip] at hns

/-! ### concrete finite chain graph (executable decide locks) -/

/-- A three-node chain 0 -> 1 -> 2. A node marks itself and every downstream
    node, so output v is the OR of the initial marks 0..v. -/
def forwardChain (init : List Bool) : List Bool :=
  match init with
  | [a, b, c] =>
      [a, a || b, a || b || c]
  | _ => init

/-- Backward on the chain with a skip flag: node u keeps its own bit or takes a
    reachable non-skip bit. -/
def backwardChain (init skip : List Bool) : List Bool :=
  match init, skip with
  | [a, b, c], [sa, sb, sc] =>
      [a || (b && !sb) || (c && !sc),
       b || (c && !sc),
       c]
  | _, _ => init

theorem concrete_forward_chain_locks :
    forwardChain [true, false, false] = [true, true, true] ∧
    forwardChain [false, true, false] = [false, true, true] ∧
    forwardChain [false, false, true] = [false, false, true] := by
  decide

theorem concrete_backward_skip_lock :
    backwardChain [false, false, true] [false, false, true] =
      [false, false, true] ∧
    backwardChain [false, false, true] [false, false, false] =
      [true, true, true] := by
  decide

theorem concrete_or_only_never_clears :
    forwardChain [true, true, false] = [true, true, true] ∧
    forwardChain [false, false, false] = [false, false, false] := by
  decide

end BpftimeFormal.CallGraphMarkPropagation
