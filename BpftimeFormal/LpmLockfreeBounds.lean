/-
  BpftimeFormal.LpmLockfreeBounds - the bounded lock-free lookup and recycle
  ring capacity invariants of the userspace LPM trie.

  Source audit: results/lpm-trie-lockfree-audit.md (negative; static state-machine
  and memory-ordering review, no mock). The userspace lpm_trie_map lock-free
  reader bounds every traversal by idx < pool_size and depth <= max_prefix_len so
  a dirty recycled pointer cannot run off the pool, sizes the node pool at
  2 * max_entries while a binary trie holds at most 2L-1 tree nodes (so the
  recycle ring can at most fill, never overwrite a live slot), and caps lock-free
  retries at LOOKUP_ATTEMPTS=8 before a trylock-style skip instead of spinning.
  This is distinct from the three kernel-side LPM modules LpmTrieLifecycle (RCU
  publish/free), LpmPrefixMatch and LpmBitMatch (kernel match mechanics): it
  covers the userspace lock-free capacity/retry arithmetic. We prove the pool
  strictly holds the 2L-1 peak tree count for any positive L, the retry
  predicate gives up exactly at eight attempts and continues below it, the
  lock-free walk requires both the index and depth bounds together, and lock the
  representative pool capacity (L=4 -> 7 nodes < 8 slots) and retry boundary by
  decide. The release/acquire fences and actual ring memory ordering stay in the
  runtime concurrency layer; no Mathlib tactic, no mock.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.LpmLockfreeBounds

/-! ### node-pool capacity versus the binary-trie peak -/

/-- A binary trie with L leaves holds at most 2L-1 nodes at one instant. -/
def maxTreeNodes (leaves : Nat) : Nat :=
  2 * leaves - 1

/-- The pool (and recycle ring) size is 2 * max_entries. -/
def poolSize (maxEntries : Nat) : Nat :=
  2 * maxEntries

theorem pool_strictly_holds_peak_tree_nodes (maxEntries : Nat)
    (h : 0 < maxEntries) :
    maxTreeNodes maxEntries < poolSize maxEntries := by
  simp [maxTreeNodes, poolSize] <;> omega

theorem peak_growth_is_linear_in_entries (a b : Nat)
    (h : a ≤ b) :
    maxTreeNodes a ≤ maxTreeNodes b := by
  simp [maxTreeNodes] <;> omega

/-! ### bounded lock-free retries -/

def lookupAttempts : Nat := 8

/-- After eight contaminated retries the lookup gives up with a trylock skip
    rather than blocking. -/
def retryExhausted (attempts : Nat) : Bool :=
  attempts ≥ lookupAttempts

theorem below_the_limit_keeps_retrying (attempts : Nat)
    (h : attempts < lookupAttempts) :
    retryExhausted attempts = false := by
  simp [retryExhausted, h] <;> omega

theorem reaching_the_limit_gives_up :
    retryExhausted lookupAttempts = true := by
  simp [retryExhausted, lookupAttempts]

/-! ### the two hard bounds that contain a dirty recycled pointer -/

def indexInPool (idx poolSz : Nat) : Bool := idx < poolSz
def depthInBound (depth maxPrefix : Nat) : Bool := depth ≤ maxPrefix

theorem traversal_requires_both_bounds (idx depth poolSz maxPrefix : Nat) :
    (indexInPool idx poolSz && depthInBound depth maxPrefix) = true ↔
    idx < poolSz ∧ depth ≤ maxPrefix := by
  simp [indexInPool, depthInBound]

theorem an_out_of_pool_index_fails_the_walk (idx poolSz : Nat)
    (h : ¬ idx < poolSz) :
    indexInPool idx poolSz = false := by
  simp [indexInPool, h]

/-! ### concrete decide locks -/

theorem concrete_pool_capacity_lock :
    poolSize 4 = 8 ∧
    maxTreeNodes 4 = 7 ∧
    maxTreeNodes 4 < poolSize 4 := by decide

theorem concrete_retry_boundary_locks :
    retryExhausted 8 = true ∧
    retryExhausted 7 = false ∧
    lookupAttempts = 8 := by decide

end BpftimeFormal.LpmLockfreeBounds
