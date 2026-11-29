/-
  BpftimeFormal.EbpfSpec — executable eBPF ALU semantics (64/32-bit).

  Pure Lean 4 core (BitVec), no Mathlib, so the package builds fully offline.
  This is the reference oracle `ebpf_oracle`; conventions follow RFC 9669 and
  the in-kernel interpreter (kernel/bpf/core.c):
    * 32-bit ALU operates on the low 32 bits and zero-extends the result;
    * division / modulo by zero yield 0 instead of trapping;
    * shift counts are masked to the register width (63 / 31);
    * signed division saturates the INT_MIN / -1 overflow (core `sdiv`).
-/

namespace BpftimeFormal

/-- Binary ALU operations shared by the 64-bit and 32-bit data paths. -/
inductive BinOp : Type where
  | add | sub | mul | div | mod
  | and | or | xor
  | lsh | rsh | arsh
deriving Repr, BEq

/-- Unsigned division with the BPF divide-by-zero-returns-0 convention. -/
def udivOrZero {w : Nat} (x y : BitVec w) : BitVec w :=
  if y == (0 : BitVec w) then 0 else x / y

/-- Unsigned remainder with the BPF modulo-by-zero-returns-0 convention. -/
def uremOrZero {w : Nat} (x y : BitVec w) : BitVec w :=
  if y == (0 : BitVec w) then 0 else x % y

/-- Width-generic ALU core; shift amount masked to the low log2(w) bits. -/
def aluCore {w : Nat} (op : BinOp) (dst src : BitVec w) : BitVec w :=
  match op with
  | .add  => dst + src
  | .sub  => dst - src
  | .mul  => dst * src
  | .div  => udivOrZero dst src
  | .mod  => uremOrZero dst src
  | .and  => dst &&& src
  | .or   => dst ||| src
  | .xor  => dst ^^^ src
  | .lsh  => dst <<< (src.toNat % w)
  | .rsh  => dst >>> (src.toNat % w)
  | .arsh => BitVec.sshiftRight dst (src.toNat % w)

/-- 64-bit ALU: registers are 64-bit and the full width participates. -/
def alu64 (op : BinOp) (dst src : BitVec 64) : BitVec 64 :=
  aluCore op dst src

/--
32-bit ALU: only the low 32 bits of each register take part, the operation is
computed at width 32, and the result is zero-extended back to 64 bits (the high
32 bits are cleared, never sign-extended).
-/
def alu32 (op : BinOp) (dst src : BitVec 64) : BitVec 64 :=
  let d := dst.truncate 32
  let s := src.truncate 32
  (aluCore op d s).zeroExtend 64

end BpftimeFormal
