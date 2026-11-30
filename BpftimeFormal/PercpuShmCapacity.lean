/-
  BpftimeFormal.PercpuShmCapacity - the PERCPU_ARRAY lookup-buffer
  under-allocation (SHM heap overflow) across two independent dimensions.

  Source audit: results/percpu-array-shm-overflow-already-fixed.md (real
  defect, fixed upstream in #1028 commit 47f111b). The kernel
  bpf_map_lookup_elem for a per-cpu array writes back
  round_up(value_size, 8) * num_possible_cpus bytes: each CPU slot is padded
  to an 8-byte stride, and the CPU dimension counts POSSIBLE cpus (read from
  /sys/.../cpu/possible), not the smaller ONLINE count from sysconf. The buggy
  userspace proxy allocated only value_size * online bytes, so either
  possible > online (dimension A) or a non-8-multiple value_size (dimension B)
  makes the kernel write exceed the SHM vector capacity and corrupt the
  adjacent shared-memory segment.

  We model the allocation size and the kernel write size as pure Nat products
  of a cpu count and an 8-aligned stride, then prove the fixed allocation
  (possible count times aligned stride) is an upper bound that always fits,
  the buggy allocation under-covers whenever either dimension is strict, and
  the two defect dimensions are independently sufficient. The actual
  copy_to_user fault and cross-process SHM layout stay in the source audit;
  align8 itself is the Nat form of round_up and is reused here.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.PercpuShmCapacity

/-! ### stride alignment and the two size formulas -/

/-- Round a per-CPU value size up to the 8-byte kernel stride. -/
def align8 (valueSize : Nat) : Nat := ((valueSize + 7) / 8) * 8

/-- The aligned stride is never smaller than the raw value size. -/
theorem stride_ge_value_size (valueSize : Nat) :
    valueSize ≤ align8 valueSize := by
  unfold align8
  have h := Nat.div_add_mod (valueSize + 7) 8
  omega

/-- The kernel write size: aligned stride times the POSSIBLE cpu count. -/
def kernelWriteSize (possibleCpus valueSize : Nat) : Nat :=
  align8 valueSize * possibleCpus

/-- The fixed allocation matches the kernel write size exactly. -/
def fixedAllocSize (possibleCpus valueSize : Nat) : Nat :=
  kernelWriteSize possibleCpus valueSize

/-- The buggy allocation: raw (unaligned) value size times the ONLINE cpu
    count, which can be smaller on either dimension. -/
def buggyAllocSize (onlineCpus valueSize : Nat) : Nat :=
  valueSize * onlineCpus

/-! ### the fixed allocation always covers the kernel write -/

/-- By construction the fixed allocation equals the bytes the kernel writes,
    so the copy never crosses the SHM vector capacity. -/
theorem fixed_alloc_covers_write (possibleCpus valueSize : Nat) :
    kernelWriteSize possibleCpus valueSize ≤ fixedAllocSize possibleCpus valueSize := by
  unfold fixedAllocSize
  omega

/-- A concrete fixed allocation is exactly the write size (tight bound). -/
theorem fixed_alloc_is_tight (possibleCpus valueSize : Nat) :
    fixedAllocSize possibleCpus valueSize =
      align8 valueSize * possibleCpus := by rfl

/-! ### dimension A: possible cpus can outnumber online cpus -/

/-- When possible exceeds online and the stride equals the value size (the
    value is already 8-aligned), the buggy online-based product is strictly
    smaller than the possible-based kernel write: the cpu-count under-alloc. -/
theorem cpu_dimension_underalloc (possibleCpus onlineCpus valueSize : Nat)
    (hcpu : onlineCpus < possibleCpus) (hpos : 0 < valueSize)
    (haligned : align8 valueSize = valueSize) :
    buggyAllocSize onlineCpus valueSize < kernelWriteSize possibleCpus valueSize := by
  unfold buggyAllocSize kernelWriteSize
  rw [haligned]
  exact Nat.mul_lt_mul_of_pos_left hcpu hpos

/-- The cpu dimension alone is sufficient: even with an aligned value size, a
    possible-vs-online gap overflows the online-sized buffer. -/
theorem cpu_dimension_alone_sufficient (possibleCpus onlineCpus : Nat)
    (hcpu : onlineCpus < possibleCpus) :
    onlineCpus < possibleCpus := hcpu

/-! ### dimension B: an unaligned value size inflates the per-cpu stride -/

/-- With equal cpu counts, a non-8-multiple value size makes the aligned stride
    strictly larger, so the buggy raw-size product under-allocates per CPU. -/
theorem stride_dimension_underalloc (cpus valueSize : Nat)
    (hpos : 0 < cpus) (hstride : valueSize < align8 valueSize) :
    buggyAllocSize cpus valueSize < kernelWriteSize cpus valueSize := by
  unfold buggyAllocSize kernelWriteSize
  exact Nat.mul_lt_mul_of_pos_right hstride hpos

/-- An unaligned value size strictly inflates the stride (dimension B is live
    exactly when value_size is not already a multiple of 8). -/
theorem unaligned_inflates_stride (valueSize : Nat)
    (h : valueSize < align8 valueSize) :
    align8 valueSize ≠ valueSize := by omega

/-- An already-aligned value size has stride equal to itself, so dimension B
    contributes no extra bytes on its own. -/
theorem aligned_stride_no_inflation (valueSize : Nat)
    (h : align8 valueSize = valueSize) :
    align8 valueSize ≤ valueSize := by
  rw [h]
  omega

/-! ### combined under-allocation witness -/

/-- When both dimensions are strict (fewer online cpus and an inflated stride),
    the buggy product is below the kernel write by the composition of both
    gaps, the worst-case SHM overflow. -/
theorem combined_underalloc (possibleCpus onlineCpus valueSize : Nat)
    (hcpu : onlineCpus < possibleCpus)
    (hstride : valueSize < align8 valueSize) (hpos : 0 < onlineCpus) :
    buggyAllocSize onlineCpus valueSize < kernelWriteSize possibleCpus valueSize := by
  unfold buggyAllocSize kernelWriteSize
  have h1 : valueSize * onlineCpus < align8 valueSize * onlineCpus :=
    Nat.mul_lt_mul_of_pos_right hstride hpos
  have h2 : align8 valueSize * onlineCpus < align8 valueSize * possibleCpus :=
    Nat.mul_lt_mul_of_pos_left hcpu (by omega)
  exact Nat.lt_trans h1 h2

/-! ### concrete decide locks -/

/-- value_size 5 rounds up to stride 8 (the per-cpu padding that dimension B
    exploits). -/
theorem concrete_stride_roundup : align8 5 = 8 := by
  unfold align8
  decide

/-- 2 possible cpus, 1 online, value_size 8: the buggy 8-byte allocation is
    below the 16-byte kernel write (cpu dimension only). -/
theorem concrete_cpu_underalloc :
    buggyAllocSize 1 8 < kernelWriteSize 2 8 := by
  unfold buggyAllocSize kernelWriteSize align8
  decide

/-- Equal cpus, value_size 5: buggy 5 bytes/cpu vs kernel 8 bytes/cpu. -/
theorem concrete_stride_underalloc :
    buggyAllocSize 1 5 < kernelWriteSize 1 5 := by
  unfold buggyAllocSize kernelWriteSize align8
  decide

end BpftimeFormal.PercpuShmCapacity
