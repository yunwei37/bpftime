/-
  BpftimeFormal.LruStrongWeakLifetime - strong/weak reference lifetime for the
  lru_var_hash_map doubly-linked list.

  Source audit: results/lru-var-hash-eviction-audit.md (negative; section 2 and
  section 4). Each LRU node reaches the next entry through a managed_shared_ptr
  (strong, kept alive by the head chain) while its previous pointer is a
  managed_weak_ptr (weak, does not keep alive): this breaks what would otherwise
  be a reference cycle and so prevents a leak. A node is destroyed once every
  strong reference is gone, after which locking a weak pointer returns empty
  instead of a dangling pointer. evict_entry / move_to_head take the entry
  shared_ptr by value, holding one extra strong reference for the whole rewiring
  so the node cannot be freed even after its map entry is erased (no use-after-
  free). This is distinct from LruEviction, which models only the abstract LRU
  order and explicitly defers lifetime, and from MapInMapRefcount, the kernel
  map-in-map get/put meta gate. Reference counts are natural numbers; no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LruStrongWeakLifetime

/-! ### a node carries separate strong and weak reference counts -/

structure Node where
  strongCnt : Nat
  weakCnt : Nat
deriving DecidableEq

/-- A node is alive exactly while it still has a strong reference. -/
def alive (n : Node) : Bool :=
  n.strongCnt > 0

/-- Locking a weak pointer yields a handle only for a live node; an expired
    node yields none instead of a dangling reference. -/
def weakLock (n : Node) : Option Unit :=
  if alive n then some () else none

/-! ### strong references keep a node alive, weak references do not -/

theorem strong_reference_keeps_alive (n : Node)
    (h : n.strongCnt > 0) :
    alive n = true := by
  simp [alive, h]

theorem weak_reference_does_not_keep_alive (n : Node)
    (h : n.strongCnt = 0) :
    alive n = false := by
  simp [alive, h]

theorem weak_lock_empty_when_destroyed (n : Node)
    (h : n.strongCnt = 0) :
    weakLock n = none := by
  simp [weakLock, alive, h]

theorem weak_lock_some_when_alive (n : Node)
    (h : n.strongCnt > 0) :
    weakLock n = some () := by
  simp [weakLock, alive, h]

/-! ### reference-count operations -/

def incStrong (n : Node) : Node :=
  { n with strongCnt := n.strongCnt + 1 }

def decStrong (n : Node) : Node :=
  if n.strongCnt > 0 then { n with strongCnt := n.strongCnt - 1 } else n

def addWeak (n : Node) : Node :=
  { n with weakCnt := n.weakCnt + 1 }

theorem adding_a_weak_ref_adds_no_strong (n : Node) :
    (addWeak n).strongCnt = n.strongCnt := by
  simp [addWeak]

theorem strong_ops_leave_weak_count_untouched (n : Node) :
    (incStrong n).weakCnt = n.weakCnt ∧
    (decStrong n).weakCnt = n.weakCnt := by
  simp [incStrong, decStrong] <;> split <;> simp

/-- A back edge stored as a weak reference cannot keep a node alive: once its
    strong count reaches zero it is dead no matter how many weak refs remain. -/
theorem weak_back_edge_cannot_prevent_destruction (n : Node)
    (h : n.strongCnt = 0) :
    alive (addWeak n) = false := by
  simp [alive, addWeak, h]

theorem dropping_last_strong_destroys (n : Node)
    (h : n.strongCnt = 1) :
    alive (decStrong n) = false := by
  simp [decStrong, alive, h]

theorem inc_then_dec_is_balanced (n : Node) :
    decStrong (incStrong n) = n := by
  simp [incStrong, decStrong] <;> omega

/-! ### a by-value shared_ptr keeps the node alive across an operation -/

/-- Total strong ownership split between the map entry and a local by-value
    parameter. -/
def totalStrong (mapRefs localRefs : Nat) : Nat :=
  mapRefs + localRefs

theorem local_hold_keeps_node_alive (mapRefs localRefs : Nat)
    (hl : localRefs > 0) :
    0 < totalStrong mapRefs localRefs := by
  simp [totalStrong] <;> omega

/-- Even after the map drops its last reference, a held by-value strong
    reference keeps the node alive (no use-after-free during rewiring). -/
theorem node_survives_map_drop_while_held (localRefs : Nat)
    (hl : localRefs > 0) :
    0 < totalStrong 0 localRefs := by
  simp [totalStrong] <;> omega

/-- Once the by-value handle is released too, the node can be destroyed. -/
theorem node_dead_after_all_strong_released :
    totalStrong 0 0 = 0 := by
  simp [totalStrong]

/-! ### concrete locks -/

theorem concrete_lifetime_locks :
    alive ⟨2, 5⟩ = true ∧
    alive ⟨0, 9⟩ = false ∧
    weakLock ⟨0, 9⟩ = none ∧
    weakLock ⟨1, 0⟩ = some () ∧
    alive (decStrong ⟨1, 4⟩) = false ∧
    (addWeak ⟨0, 3⟩).strongCnt = 0 := by
  decide

theorem concrete_balanced_lock :
    decStrong (incStrong ⟨3, 2⟩) = ⟨3, 2⟩ := by
  decide

end BpftimeFormal.LruStrongWeakLifetime
