/-
  BpftimeFormal.FmodRetRetval - the BPF_MODIFY_RETURN pointer-return value
  contract and the interpreter-truncation IS_ERR escape.

  Source audit:
  results/linux-kernel-findings/fmodret-pointer-return-contract-audit.md
  (negative; verifier fixes 1e49fa18 / 89f84c0e / 48d09d74). An fmod_ret program
  rewrites a hooked kernel function's return value; when that function returns a
  pointer the caller dereferences the rewritten value, so the verifier must admit
  only NULL (0, meaning "call the original") or a canonical ERR_PTR, i.e. a
  negative errno in [-MAX_ERRNO, -1] encoded as the two's-complement Nat
  2^64 - e. Three real defect shapes are pinned:
    F1 a pointer target narrowed to s32 admitted the forged 0xffffffea (zero
       extended to a positive, neither NULL nor ERR_PTR);
    F2 the retval range was unconstrained, admitting positives and values more
       negative than -MAX_ERRNO (which fall in the kernel direct-map range);
    F3 the interpreter returns R0 as unsigned int, so an 8-byte ERR_PTR is cut to
       32 bits and, after zero extension, falls below the IS_ERR_VALUE threshold;
       the fix forces jit_required for 64-bit fmod_ret returns (the JIT keeps the
       full 64-bit R0).
  BTF pointer classification and the tag-string source are trusted builtins per
  the audit's documented gap; the s390x trampoline behavior stays in the audit.
  No Lean module previously covered this family.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.FmodRetRetval

/-! ### two's-complement encoding and the IS_ERR threshold -/

/-- 2^64 and 2^32, the unsigned word sizes. -/
def twoPow64 : Nat := 18446744073709551616
def twoPow32 : Nat := 4294967296

/-- The kernel's MAX_ERRNO: error pointers encode errno values 1..MAX_ERRNO. -/
def maxErrno : Nat := 4095

/-- ERR_PTR(-e): the 64-bit two's-complement Nat for negative errno e. -/
def encodeErrno (e : Nat) : Nat := twoPow64 - e

/-- include/linux/err.h IS_ERR_VALUE: an unsigned long is an error pointer exactly
    when it is at or above (unsigned long)-MAX_ERRNO. -/
def isErrValue (x : Nat) : Bool :=
  twoPow64 - maxErrno ≤ x

/-- The verifier admits an fmod_ret pointer return only when it is NULL or a
    canonical error pointer. -/
def allowedRetval (x : Nat) : Bool :=
  x = 0 || isErrValue x

/-! ### F2: the admitted range is exactly NULL or [-MAX_ERRNO, -1] -/

/-- Every canonical error pointer for errno 1..MAX_ERRNO is recognized. -/
theorem errno_in_range_is_err (e : Nat) (_h1 : 1 ≤ e) (h2 : e ≤ maxErrno) :
    isErrValue (encodeErrno e) = true := by
  simp [isErrValue, encodeErrno]
  omega

/-- A canonical error pointer is an allowed return value. -/
theorem errno_retval_allowed (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ maxErrno) :
    allowedRetval (encodeErrno e) = true := by
  simp [allowedRetval, errno_in_range_is_err e h1 h2]

/-- NULL (0) is admitted as the "call the original function" sentinel but is not
    itself an error pointer. -/
theorem null_admitted_but_not_err :
    allowedRetval 0 = true ∧ isErrValue 0 = false := by
  simp [allowedRetval, isErrValue, twoPow64, maxErrno]
  <;> decide

/-- A positive pointer-sized value (e.g. 0x1000) is rejected: it is neither NULL
    nor an error pointer. -/
theorem positive_value_rejected :
    allowedRetval 4096 = false := by
  simp [allowedRetval, isErrValue, twoPow64, maxErrno]
  <;> decide

/-- A value more negative than -MAX_ERRNO (encoded 2^64 - 4096) is rejected: it
    lands in the kernel direct-map range and is not a valid error pointer. -/
theorem too_negative_rejected :
    allowedRetval (twoPow64 - 4096) = false := by
  simp [allowedRetval, isErrValue, twoPow64, maxErrno]
  <;> decide

/-! ### F1: the s32-narrowed forged pointer is not a canonical error -/

/-- The forged value: low 32 bits are -EINVAL (-22) but the full 64-bit value is
    the zero-extended positive 0x00000000ffffffea. -/
def forgedPointer : Nat := 4294967274

/-- The forged pointer is below the IS_ERR threshold, so a 64-bit (non-narrowed)
    check correctly rejects it. -/
theorem forged_pointer_not_err :
    isErrValue forgedPointer = false := by
  simp [isErrValue, forgedPointer, twoPow64, maxErrno]
  <;> decide

/-- A genuinely sign-extended -EINVAL (2^64 - 22) is a canonical error pointer
    and is admitted: narrowing is the only thing that confused the two. -/
theorem real_sign_extended_einval_allowed :
    isErrValue (encodeErrno 22) = true ∧
    allowedRetval (encodeErrno 22) = true := by
  have h : isErrValue (encodeErrno 22) = true :=
    errno_in_range_is_err 22 (by decide) (by decide)
  simp [allowedRetval, h]

/-! ### F3: interpreter 32-bit truncation evades IS_ERR -/

/-- The interpreter materializes R0 as an unsigned int: x reduced mod 2^32. -/
def truncate32 (x : Nat) : Nat := x % twoPow32

/-- Generic modulus identity: for 1 ≤ e ≤ b, (a*b - e) % b = b - e. -/
theorem modulus_sub_identity (a b e : Nat)
    (ha : 1 ≤ a) (he1 : 1 ≤ e) (he2 : e ≤ b) :
    (a * b - e) % b = b - e := by
  have hk : a * b = (a - 1) * b + b := by
    cases a with
    | zero => omega
    | succ k => exact Nat.succ_mul k b
  rw [hk]
  have hs : (a - 1) * b + b - e = (a - 1) * b + (b - e) := by
    rw [Nat.add_sub_assoc he2]
  rw [hs]
  simp
  exact Nat.mod_eq_of_lt (show b - e < b from by omega)

/-- MAX_ERRNO fits in 32 bits, so the identity applies with the word sizes. -/
theorem errno_fits_u32 : maxErrno ≤ twoPow32 := by
  unfold twoPow32 maxErrno <;> decide

/-- 2^64 = 2^32 * 2^32, the relationship that makes ERR_PTR truncation exact. -/
theorem word_size_relation : twoPow64 = twoPow32 * twoPow32 := by rfl

/-- Truncating a canonical ERR_PTR(-e) to 32 bits yields 2^32 - e. -/
theorem truncate_errno_value (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ maxErrno) :
    truncate32 (encodeErrno e) = twoPow32 - e := by
  have hle : e ≤ twoPow32 := Nat.le_trans h2 errno_fits_u32
  rw [truncate32, encodeErrno, word_size_relation]
  exact modulus_sub_identity twoPow32 twoPow32 e (by decide) h1 hle

/-- The truncated value is a small positive number, below the 64-bit IS_ERR
    threshold: the interpreter's IS_ERR() misses it (the F3 escape). -/
theorem truncated_errno_evades_is_err (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ maxErrno) :
    isErrValue (truncate32 (encodeErrno e)) = false := by
  rw [truncate_errno_value e h1 h2]
  have hstrict : twoPow32 - e < twoPow64 - maxErrno := by
    have hlt : twoPow32 - e < twoPow32 := by unfold twoPow32 <;> omega
    have hgap : twoPow32 ≤ twoPow64 - maxErrno := by
      unfold twoPow64 twoPow32 maxErrno <;> decide
    omega
  unfold isErrValue
  simp
  omega

/-! ### the fix: force the JIT for 64-bit fmod_ret returns -/

/-- Whether the program must be JITed: an fmod_ret program with an 8-byte
    (pointer/long) return cannot use the truncating interpreter path. -/
def jitRequired (isFmodRet : Bool) (retSize : Nat) : Bool :=
  isFmodRet && retSize = 8

/-- An 8-byte fmod_ret return forces the JIT, which preserves the full R0. -/
theorem eight_byte_fmod_ret_requires_jit :
    jitRequired true 8 = true := by simp [jitRequired]

/-- A 32-bit return does not force the JIT (the truncation is harmless there). -/
theorem thirty_two_bit_does_not_require_jit :
    jitRequired true 4 = false := by simp [jitRequired]

/-- A non-fmod_ret program is never forced by this rule. -/
theorem non_fmod_ret_never_forced :
    jitRequired false 8 = false := by simp [jitRequired]

/-- The end-to-end contrast: the JIT path keeps the canonical error recognizable,
    while the interpreter path truncates it and evades IS_ERR. -/
theorem jit_vs_interpreter_contrast (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ maxErrno) :
    isErrValue (encodeErrno e) = true ∧
    isErrValue (truncate32 (encodeErrno e)) = false :=
  And.intro
    (errno_in_range_is_err e h1 h2)
    (truncated_errno_evades_is_err e h1 h2)

/-! ### concrete locks -/

/-- The exact -EINVAL numbers: full 64-bit ERR_PTR is recognized, its 32-bit
    truncation is the forged positive and is not, matching the F1/F3 ground truth. -/
theorem concrete_einval_numbers :
    encodeErrno 22 = 18446744073709551594 ∧
    truncate32 (encodeErrno 22) = forgedPointer ∧
    isErrValue (encodeErrno 22) = true ∧
    isErrValue forgedPointer = false := by
  simp [encodeErrno, truncate32, forgedPointer, twoPow64, twoPow32,
        isErrValue, maxErrno]
  <;> decide

end BpftimeFormal.FmodRetRetval
