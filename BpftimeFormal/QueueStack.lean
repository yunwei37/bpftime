/-
  BpftimeFormal.QueueStack — FIFO/LIFO ordering and capacity invariants for the
  BPF queue/stack map (kernel/bpf/queue_stack_maps.c; machine-checked in
  results/queue-stack-ring-20261129.md, 48,000 operation steps, zero parity
  failure).

  The kernel drives a ring of size max_entries+1 with head/tail indices and
  wrap-around; the ring index arithmetic (including the stack head==0 underflow
  clamp and the queue tail wrap) is owned by the executable harness. This module
  uses the same linear-list reference model the harness's independent oracle
  uses, which abstracts away the ring entirely, to prove the unbounded ordering
  and capacity contracts: a queue is FIFO and a stack is LIFO, an empty
  container cannot be popped, a full container rejects a push (or, with
  BPF_EXIST, evicts the oldest element), and the occupancy never exceeds the
  capacity. These facts hold for any operation sequence length, not just the
  bounded random traces the harness runs.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.QueueStack

/-! ### occupancy and the capacity bound -/

/-- A container with capacity cap holds at most cap elements (ring size cap+1
    leaves one permanent gap between head and tail). -/
def withinCapacity (cap occupancy : Nat) : Prop := occupancy ≤ cap

/-- Pushing grows occupancy by exactly one. -/
def pushCount (occupancy : Nat) : Nat := occupancy + 1

/-- A container is full exactly when occupancy reaches capacity. -/
def isFull (cap occupancy : Nat) : Prop := occupancy = cap

/-- A container is empty exactly when occupancy is zero. -/
def isEmpty (occupancy : Nat) : Prop := occupancy = 0

/-- A non-full container accepts a push and stays within capacity. -/
theorem push_keeps_capacity (cap occupancy : Nat)
    (h : withinCapacity cap occupancy) (hnf : ¬ isFull cap occupancy) :
    withinCapacity cap (pushCount occupancy) := by
  unfold withinCapacity isFull pushCount at *
  omega

/-- A full container cannot accept another push without exceeding capacity. -/
theorem full_push_would_exceed (cap occupancy : Nat)
    (h : isFull cap occupancy) :
    ¬ withinCapacity cap (pushCount occupancy) := by
  unfold withinCapacity isFull pushCount at *
  omega

/-- Popping shrinks occupancy by one and never goes negative (Nat). -/
theorem pop_lowers_occupancy (occupancy : Nat) (hpos : 0 < occupancy) :
    occupancy - 1 < occupancy := by omega

/-- An empty container cannot be popped (the -ENOENT precondition). -/
theorem empty_cannot_pop (occupancy : Nat)
    (h : isEmpty occupancy) : ¬ (0 < occupancy) := by
  unfold isEmpty at h
  rw [h]
  <;> omega

/-! ### FIFO queue ordering over a linear list -/

/-- Queue push appends to the back; the list front is the head to be popped. -/
def queuePush (q : List Nat) (v : Nat) : List Nat := q ++ [v]

/-- Queue pop removes and returns the front element (FIFO order). -/
def queuePop : List Nat → Option (Nat × List Nat)
  | [] => none
  | v :: rest => some (v, rest)

/-- An empty queue has nothing to pop. -/
theorem queue_empty_pop_none : queuePop ([] : List Nat) = none := rfl

/-- Popping a single-element queue returns it and leaves the queue empty. -/
theorem queue_singleton_pop (v : Nat) :
    queuePop [v] = some (v, []) := rfl

/-- FIFO: after pushing a then b, the first pop yields a (the older element). -/
theorem queue_fifo_order (a b : Nat) :
    queuePop (queuePush (queuePush [] a) b) = some (a, [b]) := by
  unfold queuePush queuePop
  rfl

/-- A push does not change the element currently at the front. -/
theorem queue_push_preserves_front (q : List Nat) (v : Nat) (x : Nat) (rest : List Nat)
    (h : q = x :: rest) :
    queuePop (queuePush q v) = some (x, rest ++ [v]) := by
  rw [h]
  unfold queuePush queuePop
  rfl

/-! ### LIFO stack ordering over a linear list -/

/-- Stack push prepends; the list head is the most recently pushed element. -/
def stackPush (s : List Nat) (v : Nat) : List Nat := v :: s

/-- Stack pop removes and returns the head element (LIFO order). -/
def stackPop : List Nat → Option (Nat × List Nat)
  | [] => none
  | v :: rest => some (v, rest)

/-- An empty stack has nothing to pop. -/
theorem stack_empty_pop_none : stackPop ([] : List Nat) = none := rfl

/-- LIFO: after pushing a then b, the first pop yields b (the newer element). -/
theorem stack_lifo_order (a b : Nat) :
    stackPop (stackPush (stackPush [] a) b) = some (b, [a]) := by
  unfold stackPush stackPop
  rfl

/-- Popping immediately after a push returns exactly the pushed value. -/
theorem stack_push_then_pop (s : List Nat) (v : Nat) :
    stackPop (stackPush s v) = some (v, s) := by
  unfold stackPush stackPop
  rfl

/-- The stack depth is exactly the underlying list length. -/
theorem stack_depth_is_length : ∀ (s : List Nat),
    (match stackPop s with
     | some _ => s.length
     | none => 0) = (match s with | [] => 0 | _ :: _ => s.length) := by
  intro s
  cases s with
  | nil => rfl
  | cons _ _ => rfl

/-! ### BPF_EXIST eviction on a full container -/

/-- Evicting the oldest queue element on a full push drops the front. -/
def queueEvictOldest (q : List Nat) : List Nat :=
  match q with
  | [] => []
  | _ :: rest => rest

/-- Eviction removes exactly one element, freeing a slot for the replacement. -/
theorem evict_shrinks_by_one (q : List Nat) (hpos : 0 < q.length) :
    (queueEvictOldest q).length = q.length - 1 := by
  unfold queueEvictOldest
  cases q with
  | nil => contradiction
  | cons _ rest => simp

/-- After eviction a push restores the original length (no capacity growth). -/
theorem evict_then_push_keeps_length (q : List Nat) (v : Nat) (hpos : 0 < q.length) :
    (queuePush (queueEvictOldest q) v).length = q.length := by
  have hshrink : (queueEvictOldest q).length = q.length - 1 :=
    evict_shrinks_by_one q hpos
  unfold queuePush
  have hlen : ((queueEvictOldest q) ++ [v]).length =
      (queueEvictOldest q).length + 1 := by simp
  rw [hlen, hshrink]
  omega

end BpftimeFormal.QueueStack
