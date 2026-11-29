# Patch applicability verification report

Verifies that every delivered `.patch` actually applies to its clean
upstream base, not merely that it is a well-formed mailbox file. Run in
temporary git worktrees checked out at the exact base SHA, then removed.

## Bases

- bpftime: `4daf85e` (origin/master at verification time)
- llvmbpf: `026883d` (origin/main at verification time)

## Per-patch result on a clean base (each applied independently)

| Patch | Repo | Clean-base `git apply --check` |
|-------|------|--------------------------------|
| CMPXCHG atomic old value | llvmbpf | PASS |
| FETCH/XCHG full-barrier ordering | llvmbpf | PASS (alone) |
| array kernel mmapable stride | bpftime | PASS |
| hash kernel-user lookup slots | bpftime | PASS (alone) |
| dup3 equal-fd guard | bpftime | PASS |
| ringbuf protocol conformance | bpftime | PASS |
| forked-child SIGSEGV disposition | bpftime | PASS |
| per-cpu cpuset affinity | bpftime | PASS |
| striped hash map concurrency | bpftime | PASS (alone) |

**9/9 patches apply cleanly to their base when applied one at a time.**
No patch is corrupt or has drifted from its base.

## Expected sequential-application conflicts (not defects)

Two classes of textual conflict appear only when stacking patches on one
branch; both are normal merge mechanics for adjacent-line edits and are
already recorded in `pr-readiness-matrix.md`:

1. llvmbpf CMPXCHG vs RMW: both edit `test/unit-test/bpf_prog_test.cpp`.
   Land CMPXCHG first, then rebase RMW (production files
   compiler.cpp vs compiler_utils.cpp never overlap).
2. bpftime tests that each add one line to
   `runtime/unit-test/CMakeLists.txt` (hash slots, dup3, ringbuf,
   concurrent, array stride): applying them in sequence shifts the
   surrounding line context. Each applies alone; when combined, the
   CMake list needs a trivial manual resolution.

The combined, conflict-resolved result already exists as the
`integration/all-bpftime-fixes` branch (7 bpftime patches stacked), which
was built and run successfully: 7,668,899/7,668,902 assertions passing
with only the three pre-existing environment-only failures, and all
three Four-Zeros gates plus the 6-model SMT suite green. That branch is
the build-validated proof that the textual conflicts resolve to a
correct, compilable tree.

## Conclusion

Every patch is independently applicable to its base; the only landing
friction is adjacent-line test-registration churn that is standard in a
multi-PR series and is fully resolved in the integration branch.
