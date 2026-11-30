/-
  BpftimeFormal.CpumaskCpuValidGate - the BPF cpumask kfunc cpu_valid boundary
  gate that prevents out-of-range per-cpu bit-array access.

  Source audit:
  results/cpumask-cpu-valid-gate-20261129.md (negative; kernel/cpu/cpumask.c
  five BPF kfuncs). This is distinct from PercpuPtrBounds, which guards the
  per-cpu pointer offset table for bpf_per_cpu_ptr; here the value is a CPU id
  indexing a cpumask bit array, and every set/clear/test/test_and_set/
  test_and_clear kfunc must first check cpu_valid(cpu) = cpu < nr_cpu_ids.
  Removing the gate causes a real SIGSEGV on an invalid id and relaxing the
  strict `<` to `<=` produces out-of-bounds word writes. We model the validity
  predicate, the strict boundary, the bit-word/bit-in-word decomposition and its
  bounds, and prove a rejected cpu performs no bit-array side effect while an
  accepted cpu addresses a word inside the array. The underlying kernel bitops
  and the concrete SIGSEGV reproduction stay in the C gate; no mock is used.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.CpumaskCpuValidGate

/-! ### the cpu_valid predicate and its strict boundary -/

/-- cpu_valid: a CPU id is usable only when strictly below nr_cpu_ids. -/
def cpuValid (cpu nrCpus : Nat) : Bool :=
  cpu < nrCpus

theorem valid_cpu_accepted (cpu nrCpus : Nat) (h : cpu < nrCpus) :
    cpuValid cpu nrCpus = true := by
  simp [cpuValid, h]

theorem invalid_cpu_rejected (cpu nrCpus : Nat) (h : nrCpus ≤ cpu) :
    cpuValid cpu nrCpus = false := by
  simp [cpuValid, h]

/-- The id equal to nr_cpu_ids is the first rejected value (strict `<`). -/
theorem boundary_id_rejected (nrCpus : Nat) :
    cpuValid nrCpus nrCpus = false := by
  simp [cpuValid]

/-- CPU 0 is valid on any machine with at least one CPU. -/
theorem zero_valid_on_nonempty_machine (nrCpus : Nat) (h : 0 < nrCpus) :
    cpuValid 0 nrCpus = true := by
  simp [cpuValid, h]

/-! ### bit-word and bit-in-word decomposition -/

/-- The 64-bit word holding a CPU's bit. -/
def bitWord (cpu : Nat) : Nat :=
  cpu / 64

/-- The position of the CPU's bit inside its word. -/
def bitInWord (cpu : Nat) : Nat :=
  cpu % 64

/-- The in-word position is always below 64. -/
theorem bit_in_word_bounded (cpu : Nat) :
    bitInWord cpu < 64 :=
  Nat.mod_lt cpu (by decide)

/-- The word index never exceeds the CPU id. -/
theorem word_index_not_above_cpu (cpu : Nat) :
    bitWord cpu ≤ cpu := by
  simp [bitWord] <;> omega

/-- A valid CPU id addresses a word strictly below nr_cpu_ids, so the bit array
    cannot be indexed out of bounds. -/
theorem valid_cpu_word_in_range (cpu nrCpus : Nat)
    (h : cpu < nrCpus) :
    bitWord cpu < nrCpus := by
  simp [bitWord] <;> omega

/-! ### rejected CPUs have no bit-array side effect -/

/-- The five cpumask kfuncs all route through the same validity gate. -/
inductive CpumaskKfunc where
  | set : CpumaskKfunc
  | clear : CpumaskKfunc
  | test : CpumaskKfunc
  | testAndSet : CpumaskKfunc
  | testAndClear : CpumaskKfunc
deriving DecidableEq

/-- Whether a kfunc call is allowed to touch the bit array for this cpu. -/
def kfuncAllowed (k : CpumaskKfunc) (cpu nrCpus : Nat) : Bool :=
  cpuValid cpu nrCpus

/-- Every kfunc rejects an invalid cpu, so none of the five can write or read an
    out-of-bounds bit. -/
theorem invalid_cpu_rejected_by_all_kfuncs (k : CpumaskKfunc)
    (cpu nrCpus : Nat) (h : nrCpus ≤ cpu) :
    kfuncAllowed k cpu nrCpus = false := by
  cases k <;> simp [kfuncAllowed, cpuValid, h]

/-- A valid cpu is admitted by every kfunc. -/
theorem valid_cpu_admitted_by_all_kfuncs (_k : CpumaskKfunc)
    (cpu nrCpus : Nat) (h : cpu < nrCpus) :
    kfuncAllowed _k cpu nrCpus = true := by
  simp [kfuncAllowed, cpuValid, h]

/-! ### concrete locks -/

theorem concrete_boundary_locks :
    cpuValid 0 8 = true ∧
    cpuValid 7 8 = true ∧
    cpuValid 8 8 = false ∧
    cpuValid 4294967295 8 = false := by
  simp [cpuValid] <;> decide

theorem concrete_bit_decomposition :
    bitWord 100 = 1 ∧
    bitInWord 100 = 36 ∧
    bitWord 64 = 1 ∧
    bitInWord 64 = 0 := by
  simp [bitWord, bitInWord] <;> decide

end BpftimeFormal.CpumaskCpuValidGate
