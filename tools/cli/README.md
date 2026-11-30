# Command-line launcher

On Linux x86-64, `bpftime load COMMAND ...` selects library injection for an ELF
executable without `PT_INTERP`. Dynamic executables keep the preload launcher.
The injected syscall-server must provide `bpftime_syscall_server_main` (the
deferred-start entry); a mismatched library leaves the application on its
ordinary startup path.

The static launcher uses the existing Frida injector on its own stopped-spawn
child. It preserves the bootstrap's injected-libc thread pointer and initializes
that libc's environment before calling the server entry on the original startup
thread. The server creates its existing notification workers before installing
the main thread's filter. Later application threads inherit the filter. Ptrace
detaches before the original executable entry; syscall handling stays inside
the injected server.

The static child receives `BPFTIME_GO_SECCOMP=1` and no `LD_PRELOAD` request.
The server removes preload requests during initialization; compacting the
original environment table before a static libc reads the following auxiliary
vector would corrupt its startup. The launcher prepares this environment
before `execve`.
The injected server uses a silent sink unless a log destination was selected.

## Host process contract

- Injection is limited to the child created by this launch operation. It does
  not attach to an existing PID.
- ELF inspection uses libelf. Remote symbol addresses must match the inspected
  device/inode and lie in mapped regions with the required permissions. Initial
  stack and executable entry extents are checked before startup state is changed.
- The launcher saves general registers and the complete kernel-reported x86
  extended register set. Its return trap, scratch word and register state are
  restored before detaching. Startup errors take the same restoration path;
  the launcher forwards the application's actual exit status.
- The forked child only requests tracing and calls `execve`; argument and
  environment storage is prepared in the parent. A tracing denial leaves the
  child running ordinary startup.

Static workload callbacks have a separate TLS and signal-preservation contract.
This launcher changes `load`; it does not enable static workload callbacks in
`start`. Collector requirements such as the inherited memlock hard limit still
apply.
# Software-clock sampling

On Linux x86-64, the CLI can drive userspace `PERF_EVENT` programs from native
software-clock records while acting as the workload parent:

```sh
BPFTIME_GO_SECCOMP=1 LD_PRELOAD=/path/libbpftime-syscall-server.so collector
# After the collector has created its clock links, in a second terminal:
bpftime start --sample application arguments
```

Both commands use the same `BPFTIME_GLOBAL_SHM_NAME`. The CLI preloads the
agent in the application and preserves its exit status. An unavailable sampler
prints a CLI diagnostic and releases the application to continue. Sampling
uses the caller's ordinary native-perf and process-memory permissions. On
systems allowing per-task software perf, this works for an unprivileged parent
and its descendants. The collector, CLI and agent use matching runtime builds
and a fresh shared-memory session.

The CLI snapshots initial `CPU_CLOCK` / `TASK_CLOCK` links and program-free
`DUMMY` mapping readers. Mapping readers retain `mmap` / `mmap2` options and
receive complete native `MMAP` / `MMAP2` records through their existing shared
perf rings, including their requested TID/time/CPU trailer fields. This feeds
the collector's mapping-discovery path; agent-side late uprobe activation
remains a separate capability. Clock sampling and mapping events share the
same workload-parent scope and enable/close lifetime handling. Each CPU-wide event
is scoped to the launched workload and inherited by its future threads and
children. Its requested CPU and frequency/period configure the native event.
The shared event's enable state gates BPF dispatch; an enable timestamp filters
records queued before a re-enable. A weak reference ties the native ring to
the loader's event lifetime. Native fds and mappings belong to the CLI.

Native user registers, stack bytes and callchains supply the BPF context.
Target helpers supply sampled identity, comm, time, NUMA node and user reads.
Reads within the captured stack use that snapshot; other user reads use
`process_vm_readv` with a bounded read-ahead window. `libthread_db` resolves
thread pointers through the target's pthread list with bounded read attempts,
using matching local/target libc device and inode. Exec records replace the
memory descriptor and TLS cache; fork/exit records track thread lifetimes.
This initial TLS path covers glibc targets sharing the CLI's libc build.

The external backend admits its supported map, output, identity, clock,
task, read and stack helpers before execution. User build-ID stack requests
return `EOPNOTSUPP`. Kernel-memory helpers retain the runtime's synthetic task
contract. The backend's heap reads happen after the native sample: interpreter
heap traversal has asynchronous consistency. Dynamic clock-link additions,
process-free BPF tracepoint delivery and late uprobe activation remain separate
capabilities. The agent's existing event sources continue to own uprobes.

The controller performs its waiting and native resource operations in the CLI.
The sampled application uses its existing agent entrypoints. The integration
test loads actual BPF instructions through the syscall-server preload and
checks BPF-to-BPF local calls, frequency/period, a new thread's CPU migration, captured reads,
disable/resume, event closure and the application's exit status:

```sh
cmake --build build --target bpftime-cli-cpp bpftime-software-perf-test-helper \
  bpftime-syscall-server bpftime-agent
ctest --test-dir build -R '^software_perf_sampler(_llvm)?$' --output-on-failure
```

The uBPF path requires the local-call relocation correction in #1039 for
programs using BPF-to-BPF calls. The regression's relative call offset also
matches a helper ID, exercising that distinction. Builds enabling both VM
backends run this fixture with each backend explicitly selected. The LLVM
CLI factory retention correction in #1075 enables that configuration.
