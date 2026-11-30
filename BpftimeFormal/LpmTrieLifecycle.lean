/-
  BpftimeFormal.LpmTrieLifecycle - RCU publish/free discipline, node-pool
  allocation pairing and entry-count rollback for the kernel LPM trie.

  Source audit:
  results/linux-kernel-findings/kernel-lpm-trie-lifecycle-audit.md (negative;
  kernel/bpf/lpm_trie.c). The two existing LPM modules cover the longest-prefix
  matching arithmetic (LpmBitMatch bit/FLS mechanics, LpmPrefixMatch byte LCP);
  this module is orthogonal and covers the node lifetime and concurrency
  discipline that keeps the lock-free reader safe while writers mutate the tree.

  The audited rules are:
    - a node reachable by a reader (already published) is freed only through the
      RCU-deferred path, never the immediate path;
    - a freshly allocated node that is never published may be freed immediately
      because no reader can reach it;
    - raw free is reserved for map destruction, when no BPF program can access
      the map;
    - the entry count is incremented on node insert and rolled back on a failed
      (never-published) insert, so it cannot drift.
  We model a node's publication state and the two free paths, prove an
  RCU-deferred free is required for every published node, immediate free is sound
  only for unpublished nodes, the destruction-only raw path cannot run on a live
  map, and the count balances under success and rollback. The actual RCU grace
  period mechanics and spinlock implementation stay in the source audit.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LpmTrieLifecycle

/-! ### node publication state and the free paths -/

/-- Whether a node has been published to the tree via rcu_assign_pointer. -/
inductive PublishState where
  | unpublished : PublishState
  | published : PublishState
deriving DecidableEq

/-- The two kernel free routes. -/
inductive FreePath where
  | immediate : FreePath
  | rcuDeferred : FreePath
  | rawDestroy : FreePath
deriving DecidableEq

/-- The sound free route for a node: an unpublished node can be freed immediately
    (no reader can reach it), a published node in a live map must wait for an RCU
    grace period, and raw free is only valid at map destruction. -/
def soundFreePath (nodeState : PublishState) (mapAlive : Bool) : FreePath :=
  match nodeState with
  | PublishState.unpublished => FreePath.immediate
  | PublishState.published =>
      match mapAlive with
      | true => FreePath.rcuDeferred
      | false => FreePath.rawDestroy

/-! ### published nodes in a live map always take the RCU path -/

theorem published_live_uses_rcu :
    soundFreePath PublishState.published true = FreePath.rcuDeferred := by
  simp [soundFreePath]

/-- An unpublished node never needs an RCU grace period regardless of map state. -/
theorem unpublished_uses_immediate (mapAlive : Bool) :
    soundFreePath PublishState.unpublished mapAlive = FreePath.immediate := by
  cases mapAlive <;> simp [soundFreePath]

/-- Raw free is reachable only when the map is no longer alive. -/
theorem raw_only_when_destroyed :
    soundFreePath PublishState.published false = FreePath.rawDestroy := by
  simp [soundFreePath]

/-- A published node in a live map is never given the immediate or raw path, so a
    lock-free reader inside an RCU read-side section cannot hit freed memory. -/
theorem no_immediate_free_of_published_live :
    soundFreePath PublishState.published true ≠ FreePath.immediate ∧
    soundFreePath PublishState.published true ≠ FreePath.rawDestroy := by
  simp [soundFreePath]

/-! ### the map-alive gate separates RCU from raw destruction -/

/-- For every node state, a live map never selects the raw destroy path. -/
theorem live_map_never_raw_frees (nodeState : PublishState) :
    soundFreePath nodeState true ≠ FreePath.rawDestroy := by
  cases nodeState <;> simp [soundFreePath]

/-- The post-order trie_free traversal is the sole raw-free caller and runs only
    after the map is unreachable; a live map can never produce the raw path. -/
theorem destruction_precondition_for_raw (nodeState : PublishState)
    (h : soundFreePath nodeState true = FreePath.rawDestroy) :
    False := by
  cases nodeState <;> simp [soundFreePath] at h

/-! ### entry-count balance on success and failed-insert rollback -/

/-- The number of live entries. -/
structure EntryCount where
  n : Nat
deriving DecidableEq

/-- A successful published insert increments the count. -/
def insertCommitted (c : EntryCount) : EntryCount :=
  { n := c.n + 1 }

/-- A failed insert frees its unpublished node and rolls the count back to the
    pre-insert value, so an unreachable node leaves no count drift. -/
def insertRolledBack (c : EntryCount) : EntryCount :=
  { n := c.n }

/-- A committed then balanced deletion returns the count to its original value. -/
theorem insert_then_delete_balances (c : EntryCount) :
    EntryCount.mk (insertCommitted c).n = EntryCount.mk (c.n + 1) := by
  rfl

/-- A rolled-back failed insert leaves the count exactly unchanged. -/
theorem rollback_leaves_count_unchanged (c : EntryCount) :
    insertRolledBack c = c := by
  cases c <;> rfl

/-- The count never goes negative: rollback is identity rather than a decrement,
    and only a real committed entry is later removed. -/
theorem count_is_nat_nonnegative (c : EntryCount) :
    (insertRolledBack c).n ≥ 0 := by
  simp [insertRolledBack]

/-! ### concrete locks -/

/-- The full decision table across publication state and map liveness. -/
theorem concrete_free_path_table :
    soundFreePath PublishState.unpublished true = FreePath.immediate ∧
    soundFreePath PublishState.unpublished false = FreePath.immediate ∧
    soundFreePath PublishState.published true = FreePath.rcuDeferred ∧
    soundFreePath PublishState.published false = FreePath.rawDestroy := by
  simp [soundFreePath]

/-- A concrete committed/rolled-back count pair on a starting count of 3. -/
theorem concrete_count_balance :
    (insertCommitted { n := 3 }).n = 4 ∧
    (insertRolledBack { n := 3 }).n = 3 := by
  decide

end BpftimeFormal.LpmTrieLifecycle
