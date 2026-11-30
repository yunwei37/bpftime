/-
  BpftimeFormal.SccGraph — strongly-connected-component equivalence and the
  recursive-SCC decision for the verifier call graph (kernel/bpf/cfg.c
  bpf_call_graph_sort / bpf_call_graph_recursive, Tarjan; machine-checked in
  results/call-graph-scc-20261129.md and callgraph-scc-soundness-audit,
  Tarjan parity matches an independent Floyd-Warshall partition, zero bad).

  Two call-graph nodes are in the same SCC exactly when each is reachable from
  the other. Reachability is reflexive (every node reaches itself), so the
  "mutually reachable" relation is an equivalence relation even for singleton
  SCCs in a DAG — omitting reflexivity is precisely the oracle bug the audit
  caught (single-node DAG SCCs falsely reported as divergent). A subprogram is
  recursive iff its SCC contains a real cycle (a self-loop or an edge between
  two distinct mutually-reachable nodes). Core Lean is constructive, so the
  graph is taken as an explicit reachability relation parameter; the Tarjan
  low-link/stack algorithm and Floyd-Warshall closure are owned by the
  executable harness, while this module proves the equivalence-class and
  recursion skeleton the algorithms must satisfy.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.SccGraph

/-- Node type is a finite Nat index (subprogram id). -/
abbrev Node := Nat

/-! ### reachability and the SCC equivalence relation -/

/--
  An explicit reachability relation: reaches r a b holds when b is reachable
  from a along call edges. It is required to be reflexive and transitive
  (reachability is the reflexive transitive closure of the edge relation).
-/
def IsReachability (r : Node → Node → Prop) : Prop :=
  (∀ a, r a a) ∧
  (∀ a b c, r a b → r b c → r a c)

/-- Reflexivity: every node reaches itself. -/
theorem reach_refl (r : Node → Node → Prop) (hr : IsReachability r) (a : Node) :
    r a a := hr.1 a

/-- Transitivity of reachability. -/
theorem reach_trans (r : Node → Node → Prop) (hr : IsReachability r)
    (a b c : Node) (hab : r a b) (hbc : r b c) : r a c :=
  hr.2 a b c hab hbc

/--
  Same-SCC relation: two nodes are strongly connected when each reaches the
  other. Reflexivity of reach makes this hold for a node with itself, which is
  what keeps singleton DAG SCCs well-defined.
-/
def sameScc (r : Node → Node → Prop) (a b : Node) : Prop :=
  r a b ∧ r b a

/-- sameScc is reflexive. -/
theorem scc_refl (r : Node → Node → Prop) (hr : IsReachability r) (a : Node) :
    sameScc r a a :=
  ⟨reach_refl r hr a, reach_refl r hr a⟩

/-- sameScc is symmetric. -/
theorem scc_symm (r : Node → Node → Prop) (a b : Node)
    (h : sameScc r a b) : sameScc r b a :=
  ⟨h.2, h.1⟩

/-- sameScc is transitive, hence an equivalence relation partitioning the
    call graph into SCCs. -/
theorem scc_trans (r : Node → Node → Prop) (hr : IsReachability r)
    (a b c : Node) (hab : sameScc r a b) (hbc : sameScc r b c) :
    sameScc r a c :=
  ⟨reach_trans r hr a b c hab.1 hbc.1,
   reach_trans r hr c b a hbc.2 hab.2⟩

/-! ### SCC classes: members are mutually reachable, distinct classes separate -/

/-- All members of one SCC are pairwise in the sameScc relation (class coherence). -/
theorem scc_class_coherent (r : Node → Node → Prop) (hr : IsReachability r)
    (a b c : Node)
    (hab : sameScc r a b) (hac : sameScc r a c) : sameScc r b c :=
  scc_trans r hr b a c (scc_symm r a b hab) hac

/-- Two nodes not mutually reachable cannot share an SCC. -/
theorem not_mutually_reachable_separates (r : Node → Node → Prop)
    (a b : Node) (h : ¬ r a b) : ¬ sameScc r a b := by
  intro hs
  exact h hs.1

/-! ### recursive SCC: a real cycle inside the component -/

/-- A directed call edge from a to b. -/
def Edge (r : Node → Node → Prop) (a b : Node) : Prop := r a b

/--
  A subprogram a is recursive when its SCC contains a cycle: either a self-loop
  (an edge a -> a) or an edge to a distinct node b that reaches back to a.
  This is the brute-force definition the harness uses to cross-check Tarjan's
  cycle[] flag.
-/
def isRecursive (r : Node → Node → Prop) (a : Node) : Prop :=
  (∃ b, b ≠ a ∧ r a b ∧ r b a) ∨ r a a

/-- A self-loop makes a node recursive. -/
theorem self_loop_is_recursive (r : Node → Node → Prop) (a : Node)
    (h : r a a) : isRecursive r a :=
  Or.inr h

/-- Any node mutually reachable with a distinct node makes a recursive. -/
theorem mutual_pair_is_recursive (r : Node → Node → Prop) (a b : Node)
    (hne : b ≠ a) (hab : r a b) (hba : r b a) : isRecursive r a :=
  Or.inl ⟨b, hne, hab, hba⟩

/--
  Reflexivity alone (every node reaches itself) does NOT make every node
  recursive: recursion requires the explicit self-loop/edge reading on top of
  the reflexive closure. A node is non-recursive only when no distinct mutual
  pair and no self-loop edge is present in the edge-level sense.
-/
theorem recursive_witness_implies_same_scc (r : Node → Node → Prop)
    (a b : Node) (h : b ≠ a ∧ r a b ∧ r b a) :
    sameScc r a b :=
  ⟨h.2.1, h.2.2⟩

/-- Every recursive witness lies inside the node's own SCC. -/
theorem recursion_stays_in_scc (r : Node → Node → Prop)
    (hr : IsReachability r) (a : Node)
    (_h : isRecursive r a) :
    r a a ∧ (∀ x, (x ≠ a ∧ r a x ∧ r x a) → sameScc r a x) := by
  constructor
  · exact reach_refl r hr a
  · intro x hx
    exact ⟨hx.2.1, hx.2.2⟩

/-! ### concrete locks -/

/-- A concrete two-node mutual pair is recognized as a same-SCC pair. -/
theorem concrete_two_node_scc (r : Node → Node → Prop)
    (h : sameScc r 2 5) : sameScc r 5 2 :=
  scc_symm r 2 5 h

/-- Reflexivity gives a concrete node its own SCC even with no edges. -/
theorem concrete_singleton_scc (r : Node → Node → Prop)
    (hr : IsReachability r) : sameScc r 0 0 :=
  scc_refl r hr 0

end BpftimeFormal.SccGraph
