/-
  BpftimeFormal.PercpuFreelist - the bpf-next percpu_freelist node-distribution
  arithmetic (kernel/bpf/percpu_freelist.c pcpu_freelist_populate).

  Source audit + executable gate:
  results/percpu-freelist-distribution-20261129.md (160 CPU/element combinations,
  4384 checks, sum_bad=balance_bad=order_bad=0, plus two mutation controls).
  The verbatim arithmetic is:
    n = nr_elems / num_cpus;  m = nr_elems % num_cpus;
    cpu c receives n + (c < m ? 1 : 0).
  Every CPU gets the base quotient n, the first m CPUs get one extra, so the
  total is conserved, any two CPUs differ by at most one, and the extras are
  handed out in a strict prefix order. The per-cpu rotation, rqspinlock, IRQ
  masking and extralist fallback are concurrency machinery that needs a full
  kernel environment and stay outside this pure-arithmetic gate.

  We model the per-CPU extra bit, the share and the summed distribution, then
  prove the per-CPU bound, the prefix order, total conservation (lifting the
  executable checks to an unbounded theorem via Nat.div_add_mod'), the max-min
  balance, and discriminate the two mutation controls (dropping the remainder
  loses elements; sending extras to the last m CPUs breaks prefix order).
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PercpuFreelist

/-! ### extra bit, per-CPU share and the summed distribution -/

/-- One extra node when the CPU is inside the remainder prefix, else none. -/
def extraBit (m c : Nat) : Nat := if c < m then 1 else 0

/-- Inside the prefix the extra bit is one. -/
theorem extra_bit_one (m c : Nat) (h : c < m) : extraBit m c = 1 := by
  unfold extraBit
  split <;> omega

/-- At or past the prefix the extra bit is zero. -/
theorem extra_bit_zero (m c : Nat) (h : m ≤ c) : extraBit m c = 0 := by
  unfold extraBit
  split <;> omega

/-- The nodes assigned to CPU c: base quotient n plus its extra bit. -/
def share (n m c : Nat) : Nat := n + extraBit m c

/-- Count the extra nodes handed to the first `cpus` CPUs. -/
def countExtra : Nat → Nat → Nat
  | _m, 0 => 0
  | m, c + 1 => countExtra m c + extraBit m c

/-- Sum of the shares of the first `cpus` CPUs. -/
def sumShares : Nat → Nat → Nat → Nat
  | _n, _m, 0 => 0
  | n, m, c + 1 => sumShares n m c + share n m c

/-! ### per-CPU bound: every share is either n or n+1 -/

/-- A CPU never gets more than the base plus one remainder node. -/
theorem share_at_most_n_plus_one (n m c : Nat) : share n m c ≤ n + 1 := by
  unfold share
  have hb : extraBit m c ≤ 1 := by
    unfold extraBit
    split <;> omega
  omega

/-- Every CPU receives at least the base quotient. -/
theorem share_at_least_n (n m c : Nat) : n ≤ share n m c := by
  unfold share
  omega

/-! ### prefix order: exactly the first m CPUs receive the extra node -/

/-- A CPU strictly before m gets n+1. -/
theorem early_cpu_gets_extra (n m c : Nat) (h : c < m) :
    share n m c = n + 1 := by
  unfold share
  rw [extra_bit_one m c h] <;> omega

/-- A CPU at or after m gets exactly n. -/
theorem late_cpu_gets_base (n m c : Nat) (h : m ≤ c) :
    share n m c = n := by
  unfold share
  rw [extra_bit_zero m c h] <;> omega

/-- The extra node is received if and only if the CPU is in the first m. -/
theorem extra_iff_in_prefix (n m c : Nat) :
    share n m c = n + 1 ↔ c < m := by
  constructor
  · intro h
    by_cases he : c < m
    · exact he
    · rw [late_cpu_gets_base n m c (by omega)] at h <;> omega
  · exact early_cpu_gets_extra n m c

/-! ### the extra count over a prefix -/

/-- When at least `cpus` CPUs are in the remainder prefix, all of them count. -/
theorem count_extra_all_when_le (m cpus : Nat) (h : cpus ≤ m) :
    countExtra m cpus = cpus := by
  induction cpus with
  | zero => rfl
  | succ cpus ih =>
    unfold countExtra
    rw [ih (by omega), extra_bit_one m cpus (by omega)] <;> omega

/-- When the remainder prefix is exhausted (m ≤ cpus), only m extras remain. -/
theorem count_extra_settles_at_m (m cpus : Nat) (h : m ≤ cpus) :
    countExtra m cpus = m := by
  induction cpus with
  | zero =>
    have hm : m = 0 := by omega
    unfold countExtra
    omega
  | succ cpus ih =>
    unfold countExtra
    by_cases hle : m ≤ cpus
    · rw [ih hle, extra_bit_zero m cpus (by omega)] <;> omega
    · have hlt : cpus < m := by omega
      rw [count_extra_all_when_le m cpus (by omega),
          extra_bit_one m cpus hlt] <;> omega

/-! ### conservation: the distribution sums to the original element count -/

/-- The summed shares equal base times CPU count plus the counted extras. -/
theorem sum_shares_decompose (n m cpus : Nat) :
    sumShares n m cpus = cpus * n + countExtra m cpus := by
  induction cpus with
  | zero =>
    unfold sumShares countExtra
    simp
  | succ cpus ih =>
    unfold sumShares countExtra share
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.succ_mul]

/-- For the real distribution the remainder m is below the CPU count, so the
    total nodes assigned equal nr_elems = num_cpus * n + m exactly. -/
theorem distribution_conserves (nrElems numCpus : Nat) (hpos : 0 < numCpus) :
    sumShares (nrElems / numCpus) (nrElems % numCpus) numCpus = nrElems := by
  have _hmlt : nrElems % numCpus < numCpus := Nat.mod_lt nrElems hpos
  rw [sum_shares_decompose (nrElems / numCpus) (nrElems % numCpus) numCpus,
      count_extra_settles_at_m (nrElems % numCpus) numCpus (by omega)]
  exact Nat.div_add_mod nrElems numCpus

/-! ### balance: any two CPUs differ by at most one node -/

/-- Since every share is n or n+1, the difference between two CPU shares is at
    most one. -/
theorem shares_balanced_within_one (n m c1 c2 : Nat) :
    share n m c1 ≤ share n m c2 + 1 := by
  have h1 := share_at_most_n_plus_one n m c1
  have h2 := share_at_least_n n m c2
  omega

/-! ### mutation control 1: dropping the remainder loses elements -/

/-- A base-only distribution sums to num_cpus * n, strictly below nr_elems when
    the remainder is nonzero. -/
theorem drop_remainder_loses_elements (nrElems numCpus : Nat)
    (_hpos : 0 < numCpus) (hrem : 0 < nrElems % numCpus) :
    numCpus * (nrElems / numCpus) < nrElems := by
  have hlt : numCpus * (nrElems / numCpus) <
      numCpus * (nrElems / numCpus) + (nrElems % numCpus) :=
    Nat.lt_add_of_pos_right hrem
  have id : numCpus * (nrElems / numCpus) + (nrElems % numCpus) = nrElems :=
    Nat.div_add_mod nrElems numCpus
  rw [id] at hlt
  exact hlt

/-! ### mutation control 2: extras to the last m CPUs break prefix order -/

/-- The mutated rule gives the extra node to the last m CPUs instead. -/
def shareLast (n m numCpus c : Nat) : Nat :=
  n + if numCpus ≤ m + c then 1 else 0

/-- On a concrete two-CPU case the prefix rule and the last-m rule disagree at
    CPU 0, so the order mutation is detectable. -/
theorem last_m_rule_disagrees_on_prefix :
    share 0 1 0 = 1 ∧ shareLast 0 1 2 0 = 0 := by decide

/-! ### concrete decide locks -/

/-- 7 elements over 2 CPUs: shares [4, 3], conserving 7 and balanced by one. -/
theorem concrete_seven_over_two :
    share 3 1 0 = 4 ∧ share 3 1 1 = 3 ∧
    sumShares 3 1 2 = 7 := by decide

/-- 8 elements over 2 CPUs split evenly with no remainder. -/
theorem concrete_eight_even :
    share 4 0 0 = 4 ∧ share 4 0 1 = 4 ∧
    sumShares 4 0 2 = 8 := by decide

/-- A nonzero remainder makes the base-only sum strictly too small. -/
theorem concrete_drop_remainder_short :
    2 * (7 / 2) = 6 ∧ 6 < 7 := by decide

end BpftimeFormal.PercpuFreelist
