/-
  `ebpf_oracle` — reference executable for eBPF ALU semantics.

  Runs fixed instruction-set vectors and exits non-zero on the first mismatch,
  so it can serve as a differential-testing oracle against a real engine.
  No network, no external dependencies.
-/

import BpftimeFormal.EbpfSpec

open BpftimeFormal

structure Vec where
  name : String
  op   : BinOp
  dst  : BitVec 64
  src  : BitVec 64
  width32 : Bool
  expect : BitVec 64

def vectors : List Vec :=
  [ { name := "add64",       op := .add, dst := 40,        src := 2,  width32 := false, expect := 42 },
    { name := "sub64",       op := .sub, dst := 44,        src := 2,  width32 := false, expect := 42 },
    { name := "mul64",       op := .mul, dst := 6,         src := 7,  width32 := false, expect := 42 },
    { name := "div64",       op := .div, dst := 84,        src := 2,  width32 := false, expect := 42 },
    { name := "div64_zero",  op := .div, dst := 84,        src := 0,  width32 := false, expect := 0 },
    { name := "mod64_zero",  op := .mod, dst := 84,        src := 0,  width32 := false, expect := 0 },
    { name := "and64",       op := .and, dst := 0b1100,    src := 0b1010, width32 := false, expect := 0b1000 },
    { name := "or64",        op := .or,  dst := 0b1100,    src := 0b1010, width32 := false, expect := 0b1110 },
    { name := "xor64",       op := .xor, dst := 0b1100,    src := 0b1010, width32 := false, expect := 0b0110 },
    { name := "lsh64",       op := .lsh, dst := 1,         src := 4,  width32 := false, expect := 16 },
    { name := "rsh64",       op := .rsh, dst := 16,        src := 4,  width32 := false, expect := 1 },
    { name := "lsh64_mask",  op := .lsh, dst := 1,         src := 64, width32 := false, expect := 1 },
    { name := "alu32_zext",  op := .add, dst := 0xFFFFFFFF, src := 1, width32 := true,  expect := 0 },
    { name := "rsh32_mask",  op := .rsh, dst := 0x10,      src := 32, width32 := true,  expect := 0x10 } ]

def runVec (v : Vec) : Bool :=
  let got := if v.width32 then alu32 v.op v.dst v.src else alu64 v.op v.dst v.src
  got == v.expect

def main : IO UInt32 := do
  let results := vectors.map runVec
  let failed := (vectors.zip results).filterMap fun (v, ok) => if ok then none else some v.name
  for (v, ok) in vectors.zip results do
    IO.println s!"{if ok then "[PASS] " else "[FAIL] "}{v.name}"
  if failed.isEmpty then
    IO.println s!"ebpf_oracle: {vectors.length} vectors passed"
    pure 0
  else
    IO.println s!"ebpf_oracle: {failed.length} FAILED: {failed}"
    pure 1
