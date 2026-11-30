/-
  BpftimeFormal.DynPtrReadonly - the dynptr read-only bitfield and the write
  helper permission matrix.

  Source audit:
  results/linux-kernel-findings/dynptr-readonly-enforcement-audit.md (negative;
  a complete-enumeration regression sentinel over the five write helpers in
  kernel/bpf/helpers.c). This is orthogonal to DynPtrTypeGuard, whose `writable`
  is a per-TYPE static property (FILE is not a writable type): here the axis is
  the runtime RDONLY bit packed into the u32 size word and the uniform entry
  gate every write helper applies.

  The kernel packs struct bpf_dynptr_kern metadata into one u32: bits 0..23 hold
  the size (SIZE_MASK 0xFFFFFF), bits 28..30 the type, bit 31 the RDONLY flag.
  FILE dynptrs are born read-only. Each of the five write helpers rejects at entry
  when data is null or the RDONLY bit is set, while the read side (bpf_dynptr_slice)
  does not consult the flag. We model the bitfield accessors and pin the
  round-trip/idempotence on representative packed words (the audit's own
  enumeration approach), then prove the Boolean permission gate universally:
  writes need non-null data and a clear RDONLY bit, reads are flag-independent,
  and the FILE born-read-only state is readable but unwritable. The post-gate
  offset/length arithmetic lives in DynPtrLinearBound/DynPtrSlice and is not
  repeated here.
-/

import BpftimeFormal.EbpfSpec

namespace BpftimeFormal.DynPtrReadonly

/-! ### the packed u32 bitfield and its accessors -/

/-- Bit 31: the read-only flag. -/
def rdonlyBit : Nat := 2147483648

/-- Bits 0..23: the available-size mask (DYNPTR_MAX_SIZE = 2^24 - 1). -/
def sizeMask : Nat := 16777215

/-- The type field starts at bit 28 and is three bits wide. -/
def typeShift : Nat := 28

/-- Pack a size and type into the metadata word (RDONLY initially clear). -/
def packDynptr (size ty : Nat) : Nat :=
  Nat.lor (Nat.land size sizeMask) (Nat.shiftLeft ty typeShift)

/-- Set the read-only bit. -/
def setRdonly (word : Nat) : Nat :=
  Nat.lor word rdonlyBit

/-- Test the read-only bit. -/
def isRdonly (word : Nat) : Bool :=
  Nat.land word rdonlyBit ≠ 0

/-- Extract the size field. -/
def getSize (word : Nat) : Nat :=
  Nat.land word sizeMask

/-- Extract the type field. -/
def getType (word : Nat) : Nat :=
  Nat.land (Nat.shiftRight word typeShift) 7

/-! ### P1: bitfield round-trip, non-contamination and idempotence -/

/-- Setting RDONLY is idempotent and leaves size and type fields untouched on the
    representative minimum and maximum packed words. -/
theorem rdonly_set_idempotent_and_preserves_fields :
    setRdonly (setRdonly (packDynptr 100 3)) = setRdonly (packDynptr 100 3) ∧
    getSize (setRdonly (packDynptr 0 0)) = 0 ∧
    getType (setRdonly (packDynptr 0 0)) = 0 ∧
    getSize (setRdonly (packDynptr sizeMask 5)) = sizeMask ∧
    getType (setRdonly (packDynptr sizeMask 5)) = 5 := by
  decide

/-- A freshly packed word is writable; after setRdonly it reads as read-only, so
    the flag toggles without disturbing the other bits. -/
theorem rdonly_bit_toggles_cleanly :
    isRdonly (packDynptr 100 3) = false ∧
    isRdonly (setRdonly (packDynptr 100 3)) = true := by
  decide

/-! ### P2: the uniform write-helper permission gate -/

/-- The entry condition shared by all five write helpers: the data pointer is
    non-null and the RDONLY bit is clear. -/
def writeAllowed (dataNonNull isReadOnly : Bool) : Bool :=
  dataNonNull && !isReadOnly

/-- A write is permitted exactly when data is present and the word is writable. -/
theorem write_gate_iff (dataNonNull isReadOnly : Bool) :
    writeAllowed dataNonNull isReadOnly = true ↔
      dataNonNull = true ∧ isReadOnly = false := by
  cases dataNonNull <;> cases isReadOnly <;> simp [writeAllowed]

/-- A read-only dynptr is rejected even when its data pointer is valid. -/
theorem read_only_blocks_write_with_data :
    writeAllowed true true = false := by
  simp [writeAllowed]

/-- A null data pointer is rejected regardless of the read-only flag. -/
theorem null_data_blocks_write (isReadOnly : Bool) :
    writeAllowed false isReadOnly = false := by
  cases isReadOnly <;> simp [writeAllowed]

/-- A writable, non-null dynptr is admitted (no false rejection). -/
theorem writable_non_null_admitted :
    writeAllowed true false = true := by
  simp [writeAllowed]

/-! ### P3: the read side does not consult the read-only flag -/

/-- A read succeeds as long as data is present, independent of RDONLY: a read-only
    dynptr stays readable and the flag cannot break the read path. -/
def readAllowed (dataNonNull : Bool) : Bool := dataNonNull

theorem read_independent_of_rdonly :
    readAllowed true = true := by
  simp [readAllowed]

theorem null_unreadable_either_way :
    readAllowed false = false := by
  simp [readAllowed]

/-! ### P4: a FILE dynptr is born read-only: readable but unwritable -/

/-- make_file_dynptr finishes by setRdonly, so the word handed to users has the
    bit set from birth. -/
def makeFileDynptr (size ty : Nat) : Nat :=
  setRdonly (packDynptr size ty)

/-- make_file_dynptr always sets the bit; representative packed words confirm it. -/
theorem file_dynptr_born_readonly :
    isRdonly (makeFileDynptr 256 1) = true ∧
    isRdonly (makeFileDynptr 0 0) = true := by
  simp [makeFileDynptr, isRdonly, setRdonly, rdonlyBit]
  <;> decide
/-- The FILE dynptr can be read (data present) but every write helper rejects it. -/
theorem file_dynptr_readable_but_unwritable :
    readAllowed true = true ∧
    writeAllowed true (isRdonly (makeFileDynptr 256 1)) = false := by
  have hro : isRdonly (makeFileDynptr 256 1) = true :=
    file_dynptr_born_readonly.left
  simp [readAllowed, writeAllowed, hro]

/-! ### concrete matrix lock -/

/-- The four data/flag combinations through both gates, matching the audit's
    enumerated write/read matrix. -/
theorem concrete_permission_matrix :
    writeAllowed true false = true ∧
    writeAllowed true true = false ∧
    writeAllowed false false = false ∧
    writeAllowed false true = false ∧
    readAllowed true = true ∧
    readAllowed false = false := by
  decide

end BpftimeFormal.DynPtrReadonly
