/-
  BpftimeFormal.Mem — page-boundary safety for `probe_read`-style accesses.

  Plan §6.2 backlog item 2. A kernel `probe_read` of `len` bytes starting at
  `addr` must not cross a page boundary: the first and last byte must live in
  the same 4 KiB page and the address arithmetic must not wrap the 64-bit
  address space. Everything is BitVec so the properties are closed by the
  built-in `bv_decide` bit-blaster, fully offline (no external solver).

  A separate negative file (negative/MemPageNegative.lean) removes the
  overflow/lower-bound clamp and is expected to be REJECTED by `bv_decide`,
  demonstrating the guard is load-bearing rather than decorative.
-/

import Std.Tactic.BVDecide

namespace BpftimeFormal.Mem

/-- Page size 4 KiB = 2^12. -/
def pageSize : BitVec 64 := 4096

/-- Low 12 bits: byte offset inside the current page. -/
def pageOffset (addr : BitVec 64) : BitVec 64 := addr &&& 4095

/-- Page number (address with the low 12 bits shifted out). -/
def pageNumber (addr : BitVec 64) : BitVec 64 := addr >>> 12

/--
  Unsigned no-overflow test: `a + b` does not wrap 64 bits iff `a <= ~~~b`.
  This is the lower-bound/overflow clamp that the negative build omits.
-/
def noWrap (a b : BitVec 64) : Bool := a ≤ ~~~b

/--
  Full page-boundary guard for a `len`-byte read at `addr`:
    * length is in [1, 4096];
    * computing the last-byte address `addr + (len-1)` cannot wrap;
    * the in-page offset plus the length does not pass the page end.
-/
def pageSafe (addr len : BitVec 64) : Bool :=
  (0 < len) && (len ≤ pageSize) &&
  noWrap addr (len - 1) &&
  (pageOffset addr + len ≤ pageSize)

/--
  Core property: whenever the guard holds, the first byte (`addr`) and the last
  byte (`addr + len - 1`) are on the same page, i.e. the access cannot straddle
  a page boundary. Quantified over every 64-bit addr/len; closed by bv_decide.
-/
theorem probe_read_stays_in_page (addr len : BitVec 64)
    (h : pageSafe addr len = true) :
    pageNumber (addr + (len - 1)) = pageNumber addr := by
  unfold pageSafe noWrap pageOffset pageNumber pageSize at *
  bv_decide

/-- The guard also guarantees the address arithmetic never overflows. -/
theorem probe_read_no_overflow (addr len : BitVec 64)
    (h : pageSafe addr len = true) :
    noWrap addr (len - 1) = true := by
  unfold pageSafe at h
  bv_decide

/-- A length-zero access is rejected by the guard (lower-bound clamp). -/
theorem zero_length_rejected (addr : BitVec 64) :
    pageSafe addr 0 = false := by
  unfold pageSafe
  bv_decide

end BpftimeFormal.Mem
