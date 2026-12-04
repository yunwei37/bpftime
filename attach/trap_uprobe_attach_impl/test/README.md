# Native exact-return prototype

This experimental x86-64 Linux fixture compiles the real trap engine with an
adapter accepting only the one-byte `C3` return instruction. It exercises native
callbacks, without enabling a production backend or admitting BPF helpers.
It is a manual target and is not registered in the default test suite.

From the repository root, use the existing configured build and initialized
submodules. A C++20 compiler and the spdlog static library are required:

```sh
cmake --build build --target spdlog
g++ -std=c++20 -O2 -mno-red-zone -fno-omit-frame-pointer \
  -DSPDLOG_COMPILED_LIB -DSPDLOG_ACTIVE_LEVEL=SPDLOG_LEVEL_OFF \
  -Iattach/trap_uprobe_attach_impl/include \
  -Iattach/trap_uprobe_attach_impl/src \
  -Iattach/base_attach_impl -Ithird_party/spdlog/include \
  attach/trap_uprobe_attach_impl/test/test_exact_ret_prototype.cpp \
  attach/trap_uprobe_attach_impl/test/exact_ret_prototype_arch.cpp \
  attach/trap_uprobe_attach_impl/src/trap_uprobe_attach_impl.cpp \
  attach/trap_uprobe_attach_impl/src/trap_attach_private_data.cpp \
  attach/trap_uprobe_attach_impl/src/trap_attach_utils.cpp \
  build/third_party/spdlog/libspdlog.a \
  -pthread -ldl -Wl,-z,now -Wl,--wrap=mprotect \
  -o build/ecapture-gotls-ret-site-diagnostic
```

Run each case as an ordinary, unprivileged user. The host must permit unprivileged
user namespaces. Each command below starts a separate process; retain its exit
status and JSON output:

```sh
unshare -Ur build/ecapture-gotls-ret-site-diagnostic 1
unshare -Ur build/ecapture-gotls-ret-site-diagnostic 4
unshare -Ur build/ecapture-gotls-ret-site-diagnostic 4 late
unshare -Ur build/ecapture-gotls-ret-site-diagnostic fault arm-write
unshare -Ur build/ecapture-gotls-ret-site-diagnostic fault arm-rx
unshare -Ur build/ecapture-gotls-ret-site-diagnostic fault arm-rollback
unshare -Ur build/ecapture-gotls-ret-site-diagnostic fault detach-write
unshare -Ur build/ecapture-gotls-ret-site-diagnostic fault detach-rx
unshare -Ur build/ecapture-gotls-ret-site-diagnostic race
unshare -Ur build/ecapture-gotls-ret-site-diagnostic cet
```

Exit 0 with `accepted: true` is a pass. The initial cases require exactly 2,000
callbacks per worker while checking return values, carry flags, errno, callback
registers, unrelated SIGTRAP forwarding and original bytes after detach. `late`
starts the workers before engine construction. The five permission cases use
`--wrap=mprotect` to exercise real arm, rollback and detach recovery; each checks
its expected API error, successful recovery and final original bytes/RX mapping.

`race` keeps four callers running through 200 arm/disarm cycles. Every armed
interval must observe callbacks; every detached interval must observe at least
100 further positive calls with no additional callbacks. The final instruction
bytes, permissions, return values, flags and errno must match the native target.

`cet` enables per-thread shadow stack, checks both `ARCH_SHSTK_STATUS` and procfs,
runs 1,000 return callbacks and signal forwarding, then disables shadow stack
before returning through older call frames. Exit 77 reports unavailable shadow
stack, separately from a pass. Any other nonzero exit or signal is a failure.
These native cases do not establish GoTLS BPF-helper safety, response capture,
other attach modes or late shared-library injection support.

## Callback cost

Using the same executable, run `bench 1` on CPU 2 and `bench 4` on CPUs 2–5,
again as an unprivileged user inside `unshare -Ur`. Each process interleaves
seven native/attached pairs of rounds, with 100 warmup pairs and 100,000 timed
pairs per worker. Each pair calls the positive and negative target branches;
only the positive return has a probe. JSON retains every worker timing in
nanoseconds per pair, validates exact callback counts, and checks host/context
errors and byte restoration. Thread setup, warmup, attach and detach are outside
the timed interval. The attached callback validates registers and increments a
shared atomic counter; multiworker results include that fixture contention.
This compares an uninstrumented native baseline with a native trap callback.
It does not compare two production backends or measure an eCapture BPF program.
