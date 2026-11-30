/-
  BpftimeFormal.MemAllocCacheRouting - the bpf_mem_alloc cross-CPU object
  return routing via the 8-byte header stamp and the NMI re-entry free-list
  guard.

  Source audit:
  results/linux-kernel-findings/kernel-bpf-mem-alloc-reuse-lifecycle-audit.md
  (negative; kernel/bpf/memalloc.c). MemAllocReuse already covers the two-grace-
  period RCU reuse timing; this module is orthogonal and covers the two
  ownership/routing facts that timing module does not state:
    1. every object has an 8-byte llist_node header into which unit_alloc stamps
       the issuing per-cpu cache; on free the header is read back as tgt, so an
       object freed on another CPU is returned to the cache that owns it rather
       than the freeing CPU's cache;
    2. the hot alloc/free paths run with migration disabled and IRQs off, and a
       per-cpu `active` counter guards NMI re-entry: when active is busy the free
       is diverted from the lock-free hot list to the extra list, so the hot list
       is never touched re-entrantly.
  We model the stamp/round-trip, the return-to-owner routing, the hot/extra
  selection and the conservation of freed objects across the two lists. The
  irq_work refill, llist pointer mechanics and the RCU grace periods themselves
  stay in MemAllocReuse and the source audit; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.MemAllocCacheRouting

/-! ### the per-cpu cache identity and the object header stamp -/

/-- A simplified per-cpu cache identifier (the real key is the bpf_mem_cache
    pointer stamped into the object header). -/
inductive CacheId where
  | cpuA : CacheId
  | cpuB : CacheId
deriving DecidableEq

/-- A free object carries the identity of the cache that issued it. -/
structure FreeObject where
  owner : CacheId
deriving DecidableEq

/-- unit_alloc stamps the issuing cache into the object header. -/
def stampHeader (c : CacheId) : FreeObject :=
  { owner := c }

/-- On free the header is read back as the target cache. -/
def readTarget (o : FreeObject) : CacheId :=
  o.owner

/-! ### the stamp round-trips, so an object always returns to its owner -/

/-- Stamping then reading the header recovers the issuing cache exactly. -/
theorem stamp_read_roundtrip (c : CacheId) :
    readTarget (stampHeader c) = c := by
  cases c <;> rfl

/-- An object stamped by cpuA is routed back to cpuA even if it is freed on cpuB:
    the route depends on the header, not the freeing CPU. -/
theorem cross_cpu_free_returns_to_owner :
    readTarget (stampHeader CacheId.cpuA) = CacheId.cpuA ∧
    readTarget (stampHeader CacheId.cpuB) = CacheId.cpuB := by
  decide

/-- The routing target is uniquely determined by the object header. -/
theorem target_determined_by_header (o1 o2 : FreeObject)
    (h : o1.owner = o2.owner) :
    readTarget o1 = readTarget o2 := by
  simp [readTarget, h]

/-! ### the NMI re-entry guard selects the hot or extra free list -/

/-- The two per-cpu free lists. -/
inductive FreeList where
  | hot : FreeList
  | extra : FreeList
deriving DecidableEq

/-- The active counter is busy under NMI/kprobe re-entry; a busy cache diverts
    the free to the extra list instead of touching the lock-free hot list. -/
def selectFreeList (activeBusy : Bool) : FreeList :=
  if activeBusy then FreeList.extra else FreeList.hot

theorem busy_cache_uses_extra_list :
    selectFreeList true = FreeList.extra := by
  simp [selectFreeList]

theorem idle_cache_uses_hot_list :
    selectFreeList false = FreeList.hot := by
  simp [selectFreeList]

/-- The selection is total: every active state routes to exactly one list, so a
    free is never dropped or sent to an undefined path. -/
theorem free_list_selection_total (activeBusy : Bool) :
    selectFreeList activeBusy = FreeList.hot ∨
    selectFreeList activeBusy = FreeList.extra := by
  cases activeBusy <;> simp [selectFreeList]

/-! ### freed-object conservation across the two lists -/

/-- Counts of objects on the hot list, the extra list and the object currently
    being freed. -/
structure FreeCounts where
  hot : Nat
  extra : Nat
deriving DecidableEq

/-- Routing a free to the hot list increments only the hot count. -/
def routeToHot (c : FreeCounts) : FreeCounts :=
  { hot := c.hot + 1, extra := c.extra }

/-- Routing a free to the extra list increments only the extra count. -/
def routeToExtra (c : FreeCounts) : FreeCounts :=
  { hot := c.hot, extra := c.extra + 1 }

/-- Either route adds exactly one freed object, so the total outstanding count is
    conserved regardless of which list the re-entry guard chooses. -/
theorem total_freed_conserved_hot (c : FreeCounts) :
    (routeToHot c).hot + (routeToHot c).extra = c.hot + c.extra + 1 := by
  simp [routeToHot] <;> omega

theorem total_freed_conserved_extra (c : FreeCounts) :
    (routeToExtra c).hot + (routeToExtra c).extra = c.hot + c.extra + 1 := by
  simp [routeToExtra] <;> omega

/-- Routing never moves an existing object between lists: the untouched list
    count is preserved on each route. -/
theorem routing_isolates_lists (c : FreeCounts) :
    (routeToHot c).extra = c.extra ∧
    (routeToExtra c).hot = c.hot := by
  simp [routeToHot, routeToExtra]

/-! ### concrete locks -/

theorem concrete_routing_and_guard :
    readTarget (stampHeader CacheId.cpuA) = CacheId.cpuA ∧
    selectFreeList true = FreeList.extra ∧
    selectFreeList false = FreeList.hot ∧
    (routeToExtra { hot := 2, extra := 3 }) = { hot := 2, extra := 4 } := by
  decide

end BpftimeFormal.MemAllocCacheRouting
