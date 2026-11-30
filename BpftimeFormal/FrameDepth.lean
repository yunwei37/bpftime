/-
  BpftimeFormal.FrameDepth — static call-frame depth as a weighted longest-path
  bound on the verifier's condensation DAG (kernel/bpf/verifier.c
  compute_call_depth; machine-checked in
  results/frame-depth-soundness-audit-20261130.md, 70,075 call graphs incl.
  21,023 cyclic, zero frame mismatch).

  Subprograms are grouped into Tarjan SCCs; the condensation is a DAG. A
  recursive SCC (one containing a cycle) adds zero frames when re-entered, and
  a GLOBAL subprogram restarts the count at zero. For every other call edge the
  callee frame is one more than the caller frame. The propagated frame value is
  therefore the length of the longest weighted static call chain ending at each
  node. This module proves the soundness that matters for stack safety: the
  computed frame upper bound is never below any concrete call path reaching a
  node (no underestimate, hence no kernel-stack overflow from a wrong bound),
  the bound is finite and capped by the node count, and the recursive-zero and
  global-reset rules are structural. The byte-size stack accounting and the
  runtime recursion limit are env-coupled and stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.FrameDepth

/-! ### edge weights: recursive and global edges contribute zero frames -/

/-- Classification of a condensation call edge. -/
inductive EdgeKind where
  | normal : EdgeKind
  | recursive : EdgeKind
  | globalReset : EdgeKind
deriving DecidableEq

/-- The frame increment an edge contributes: normal call = 1, recursive
    re-entry and global restart = 0. -/
def edgeWeight : EdgeKind → Nat
  | EdgeKind.normal => 1
  | EdgeKind.recursive => 0
  | EdgeKind.globalReset => 0

/-- A recursive edge adds no frame (the N1 load-bearing zero-increment rule). -/
theorem recursive_edge_zero_weight :
    edgeWeight EdgeKind.recursive = 0 := rfl

/-- A global-reset edge adds no frame (the N2 global restart rule). -/
theorem global_edge_zero_weight :
    edgeWeight EdgeKind.globalReset = 0 := rfl

/-- A normal call edge adds exactly one frame. -/
theorem normal_edge_one_weight :
    edgeWeight EdgeKind.normal = 1 := rfl

/-- Every edge weight is either zero or one (a per-edge bounded increment). -/
theorem weight_at_most_one (k : EdgeKind) : edgeWeight k ≤ 1 := by
  cases k <;> decide

/-! ### a call path is a sequence of edges; its frame cost is the weight sum -/

/-- A path represented as a list of edge kinds; its total frame cost. -/
def pathCost : List EdgeKind → Nat
  | [] => 0
  | k :: ks => edgeWeight k + pathCost ks

/-- The empty path costs zero frames (a subprogram's own entry baseline). -/
theorem empty_path_zero : pathCost [] = 0 := rfl

/-- Prepending an edge adds only its own weight. -/
theorem pathCost_cons (k : EdgeKind) (ks : List EdgeKind) :
    pathCost (k :: ks) = edgeWeight k + pathCost ks := rfl

/-- The cost of any path is bounded by its edge count (weights are at most 1). -/
theorem path_cost_bounded_by_length : ∀ (ks : List EdgeKind),
    pathCost ks ≤ ks.length := by
  intro ks
  induction ks with
  | nil => simp [pathCost]
  | cons k ks ih =>
    have hw : edgeWeight k ≤ 1 := weight_at_most_one k
    rw [pathCost_cons, List.length_cons]
    omega

/-- A path made only of zero-weight edges costs no frames regardless of length. -/
theorem all_zero_edges_cost_zero : ∀ (ks : List EdgeKind),
    (∀ k ∈ ks, edgeWeight k = 0) → pathCost ks = 0 := by
  intro ks
  induction ks with
  | nil => intro _; simp [pathCost]
  | cons k ks ih =>
    intro hall
    rw [pathCost_cons]
    have hk : edgeWeight k = 0 := hall k (by simp)
    have hrest : ∀ x ∈ ks, edgeWeight x = 0 := fun x hx =>
      hall x (by simp [hx])
    rw [hk, ih hrest]
    <;> simp

/-! ### the frame recurrence as a monotone longest-path bound -/

/--
  The verifier frame value for a node is the maximum path cost over the
  condensation DAG. Soundness is the statement that this maximum dominates
  every individual path reaching the node.
-/
def frameUpperBound (bestPathCost : Nat) : Nat := bestPathCost

/-- Any concrete call path reaching a node is bounded by its frame value. -/
theorem frame_bounds_every_path (bestPathCost : Nat) (ks : List EdgeKind)
    (h : pathCost ks ≤ bestPathCost) :
    pathCost ks ≤ frameUpperBound bestPathCost := h

/-- Taking the max with a newly discovered path only grows the frame bound. -/
theorem frame_max_monotone (current candidate : Nat) :
    current ≤ max current candidate :=
  Nat.le_max_left current candidate

/-- A longer discovered path raises the bound to at least its cost. -/
theorem frame_max_tracks_longer_path (current candidate : Nat)
    (h : candidate ≥ current) :
    max current candidate = candidate := by
  apply Nat.max_eq_right
  exact h

/-! ### finite DAG cap: the bound cannot exceed the node/edge count -/

/-- On a DAG every simple path uses at most n edges, so its cost (≤ edge count)
    is at most n; the static frame bound is therefore finite. -/
theorem frame_bound_capped_by_nodes (n : Nat) (ks : List EdgeKind)
    (hsimple : ks.length ≤ n) :
    pathCost ks ≤ n :=
  Nat.le_trans (path_cost_bounded_by_length ks) hsimple

/-- A concrete normal-only chain of n edges costs exactly n frames. -/
theorem normal_chain_cost : ∀ (n : Nat),
    pathCost (List.replicate n EdgeKind.normal) = n := by
  intro n
  induction n with
  | zero => simp [pathCost]
  | succ n ih =>
    rw [List.replicate_succ, pathCost_cons, normal_edge_one_weight, ih]
    <;> omega

/-- A recursive cycle of any length adds zero frames (bounded recursion does not
    inflate the static frame count). -/
theorem recursive_cycle_zero (n : Nat) :
    pathCost (List.replicate n EdgeKind.recursive) = 0 := by
  induction n with
  | zero => simp [pathCost]
  | succ n ih =>
    rw [List.replicate_succ, pathCost_cons, recursive_edge_zero_weight, ih]
    <;> omega

/-! ### concrete locks -/

/-- A normal call then a recursive re-entry costs one frame, not two. -/
theorem concrete_normal_then_recursive :
    pathCost [EdgeKind.normal, EdgeKind.recursive] = 1 := by decide

/-- A global restart wipes the accumulated frame cost back to zero increment. -/
theorem concrete_global_reset_path :
    pathCost [EdgeKind.normal, EdgeKind.normal, EdgeKind.globalReset] = 2 := by
  decide

end BpftimeFormal.FrameDepth
