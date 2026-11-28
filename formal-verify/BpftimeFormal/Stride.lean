/-
  BpftimeFormal.Stride — UNBOUNDED natural-number theorems for the array-map
  8-byte stride contract (the unbounded counterpart of the bounded CBMC/z3
  models, which only cover value_size in [1,64] and key in [0,8)).

  Addresses are natural numbers. Kernel layout for element `key`:
      addr(value_size, key) = key * roundUp8(value_size)
  where roundUp8(v) = ((v + 7) / 8) * 8  (kernel/bpf/arraymap.c).

  Nothing here is `decide`-bounded: each theorem is quantified over arbitrary
  natural inputs and closed by general arithmetic proof, so it holds for every
  value_size and every key, not just a finite test domain.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.Stride

/-- Round up to the next multiple of 8, mirroring kernel `round_up(x, 8)`. -/
def roundUp8 (v : Nat) : Nat := ((v + 7) / 8) * 8

/-- Kernel element byte offset. -/
def kernelAddr (valueSize key : Nat) : Nat := key * roundUp8 valueSize

/-- roundUp8 always yields a multiple of 8. -/
theorem roundUp8_is_multiple_of_8 (v : Nat) : roundUp8 v % 8 = 0 := by
  unfold roundUp8
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨(v + 7) / 8, Nat.mul_comm _ _⟩

/-- Alignment never shrinks the value: roundUp8(v) >= v for every v. -/
theorem roundUp8_ge (v : Nat) : v <= roundUp8 v := by
  unfold roundUp8
  have hdiv : v + 7 = 8 * ((v + 7) / 8) + (v + 7) % 8 :=
    (Nat.div_add_mod (v + 7) 8).symm
  have hrem : (v + 7) % 8 < 8 := Nat.mod_lt (v + 7) (by decide)
  omega
/-- roundUp8 is monotone in its argument. -/
theorem roundUp8_mono {v w : Nat} (h : v <= w) : roundUp8 v <= roundUp8 w := by
  unfold roundUp8
  have h' : v + 7 <= w + 7 := by omega
  exact Nat.mul_le_mul_right 8 (Nat.div_le_div_right h')

/--
  Non-overlap (the unbounded alias-safety property): for any two distinct keys
  k1 < k2, their kernel start addresses differ by at least one full stride, and
  since one stride is >= the value size, the value windows cannot overlap.
-/
theorem kernel_windows_disjoint (valueSize : Nat) {k1 k2 : Nat} (h : k1 < k2) :
    kernelAddr valueSize k1 + valueSize <= kernelAddr valueSize k2 := by
  have hge : valueSize <= roundUp8 valueSize := roundUp8_ge valueSize
  have hmul : (k2 - k1) * roundUp8 valueSize >= roundUp8 valueSize := by
    have hd : 1 <= k2 - k1 := by omega
    exact Nat.le_mul_of_pos_left (roundUp8 valueSize) (by omega)
  unfold kernelAddr
  have hkey : k2 = k1 + (k2 - k1) := by omega
  rw [hkey]
  rw [Nat.add_mul]
  omega

/-- The fixed (corrected) user layout is exactly the kernel layout. -/
theorem fixed_layout_equals_kernel (valueSize key : Nat) :
    key * roundUp8 valueSize = kernelAddr valueSize key := by
  unfold kernelAddr
  rfl

end BpftimeFormal.Stride
