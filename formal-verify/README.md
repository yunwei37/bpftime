# ebpf-verify

Executable, machine-checked formal verification assets for the
[bpftime](https://github.com/eunomia-bpf/bpftime) userspace eBPF runtime and
the Linux kernel eBPF subsystem it interoperates with. The project is designed
to build fully offline: the Lean core has no Mathlib dependency and no network
access is required once the toolchains are present.

## What is inside

| Path | Role |
| --- | --- |
| `BpftimeFormal/EbpfSpec.lean` | Executable 64/32-bit ALU reference oracle (BitVec), RFC 9669 / kernel conventions |
| `BpftimeFormal/Properties.lean` | `decide`-closed edge-case theorems (zero-extension, div-by-zero, shift masking, arsh vs rsh) |
| `BpftimeFormal/AluUniv.lean` | Universal ALU contracts via `bv_decide` over every register value |
| `BpftimeFormal/Stride.lean` | Unbounded Nat theorems for the 8-byte array-map stride contract |
| `BpftimeFormal/HashSlot.lean` | Unbounded theorems for the rotating per-thread hash lookup slot pool |
| `BpftimeFormal/Mem.lean` | `bv_decide` page-boundary safety for probe_read-style accesses |
| `BpftimeFormal/RingBuf.lean` | Unbounded ringbuf reserve admission theorems, including an unsoundness witness |
| `BpftimeFormal/Fd.lean` | Unbounded syscall-server fd lifecycle: namespace disjointness, refcount conservation, dup3 guard |
| `BpftimeFormal/ShmRecover.lean` | Robust SHM mutex crash-recovery state machine |
| `BpftimeFormal/ShmLease.lean` | Model of the `try_lease_shm_slot` lease protocol (rotation + linear probe) |
| `BpftimeFormal/Cmpxchg.lean` | Unbounded CMPXCHG atomic return-value contract |
| `BpftimeFormal/AxiomAudit.lean` | `#print axioms` proof that only `propext`, `Classical.choice`, `Quot.sound` are used, never `sorryAx` |
| `negative/MemPageNegative.lean` | Negative control: removing the in-page end-bound yields a concrete cross-page counterexample |
| `cbmc/` | Bounded CBMC models (stride, hash slot, ringbuf, helper errno/reentrancy contracts) with BUGGY/FIXED/ABLATED triads and verdict gates |
| `litmus/` | herd7 (c11_partialSC/RC11) weak-memory message-passing litmus gate |
| `tools/` | Offline gate runners, axiom/coverage audits and toolchain resolution |
| `docs/` | Linux kernel map/ringbuf and userspace helper contract/errno/reentrancy audits and verification methodology notes |

## Quickstart

Toolchains are resolved through `tools/env.sh`. Either install them under
`.toolchains/` inside this repository, or point the environment variables at an
existing installation:

```sh
export EBPF_VERIFY_LEAN_HOME=/path/to/lean-4.36.0-linux   # bin/lake, lib/
export EBPF_VERIFY_CBMC_HOME=/path/to/cbmc-cbmc-6.5.0     # build/bin/cbmc
export EBPF_VERIFY_HERD7_HOME=/path/to/toolchains         # opam/ + opam-root/
bash tools/bootstrap_toolchains.sh   # optional, fetches public upstream builds
bash tools/verify_all.sh             # 13-stage gate, non-zero exit on any failure
```

The 13 stages cover the Lean library build, differential oracle vectors,
source-level `sorry`/`admit` audit, theorem coverage completeness, axiom
basis whitelist, the positive/negative memory gate, the four CBMC triads, and
the herd7 weak-memory gate. Every theorem is unbounded (quantified over all
naturals or all register values) unless explicitly marked as a `decide`
point-level check.

## Contribution policy

Verification assets only: proofs, bounded models, litmus tests, audits and
their gates. No mock tests, no skipped assertions. A change that weakens a
gate must include a mutation demonstrating the gate now catches the introduced
defect.
