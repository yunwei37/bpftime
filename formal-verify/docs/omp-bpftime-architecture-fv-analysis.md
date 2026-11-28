# bpftime / eBPF Runtime 形式化验证硬核拆解（基于真实源码）

> 只读分析产出。所有 bpftime 论断均锚定本机真实文件；行号为读取时快照。
> 主审计仓 `repo/bpftime-audit-20261126/`（基线提交 `420c6f78`）的 git submodule 未签出，
> llvmbpf / ubpf / PREVAIL 源码从同 SHA 的工作副本读取，下文每个跨仓引用都标注实际副本。

---

## 0. 证据基线与工具链事实（先于结论）

### 0.1 源码可得性与 SHA 锚定

- 审计仓 `.gitmodules` 锁定 8 个 submodule；`git submodule status` 全部前缀 `-`（未初始化）。
- llvmbpf（`vm/llvm-jit`，upstream `eunomia-bpf/llvmbpf`）锁定 SHA `550cf471081ae9ad3e71188bfee8caa743c58767`。
  该 SHA 已在 `repo/bpftime-fix-mpk-ringbuf/vm/llvm-jit/`、`bpftime-pick-runner-999/`、`bpftime-pr-drafts/`、
  `bpftime-read-ahead-20261116/`、`bpftime-fix-map-hotpath-trylock/` 等 5 个副本签出，`git rev-parse HEAD` 全部等于 `550cf471081a`，
  与审计仓 pin 完全一致 → 下文 llvmbpf 行号可直接映射回审计仓依赖版本。
- uBPF（`third_party/ubpf`，pin `2a447f7e…`）在 `repo/bpftime-fix-hotpath-trylock/third_party/ubpf/` 等副本签出（23 个顶层条目）。
- PREVAIL（`bpftime-verifier/ebpf-verifier`，upstream `vbpf/ebpf-verifier`，pin `fd85b8a6…`）本地只在
  `bpftime-fix-mpk-ringbuf/third_party/ubpf/external/ebpf-verifier/` 找到完整源码（ubpf 的外部依赖副本，非 bpftime pin 的同一 commit，
  引用时只用于引擎结构说明，不把它的行号当作 bpftime pin 版本行为证据）。
- 近期演进形态从专项副本读取并显式标注：`bpftime-pr1001-1003-merge`（#990/#1001 合流）、
  `bpftime-shm-type-safety`（#959/#987）、`bpftime-probe-read-window`（#984）、`bpftime-fix-hotpath-trylock`（#990 trylock）、
  `bpftime-pr-macos-darwin-host`（#1001 落地后 HEAD `e5f127fe`）。

### 0.2 本机 Lean 4 与既有形式化工程经验

- `~/.elan/bin/lean --version`：**Lean 4.36.0，arm64-apple-darwin24.6.0**；`elan/lake/leanc/leanchecker` 齐全。
- `repo/rl-sched-formal-poc/`：130 个 `.lean`，`lean/lean-toolchain` 同为 `leanprover/lean4:v4.36.0`。
- 已验证可复用的工程模式（不是模板想象，是仓内现存事实）：
  - **core-only 依赖**：`lean/lakefile.lean` 明确无 mathlib/Std，`native_decide`/`bv_decide` 反射不需要额外库，构建轻量。
  - **零 `sorry` 纪律可机器审计**：`lean/MidoDispatch/Proofs.lean` 头注释声明 “No sorry/admit/axiom and no compiler-backed reflection”；
    `tools/lean_axiom_gate.py` + `MidoDispatch/AxiomAudit.lean` 用 `Lean.Util.CollectAxioms` 把每条定理的公理依赖序列化成 JSON 做门禁。
  - **可执行 `def step` Oracle**：`MidoDispatch/Step.lean` 的 `step` 是全函数（失败守卫返回 `Except.error` 且状态不变），
    与 Python 真值源通过 L2 oracle 对比（`l2/oracle_compare.py` 44KB、`l2_source_ctx.py` fail-closed 源码解析器）。
  - **TLA+ 真跑门禁**：`tools/live_tlc_gate.py` 拒绝信任缓存 `metrics.json`，用真实 JVM 驱动 pin 版 `tla2tools.jar`，
    按退出码 0/12/13 区分安全/不变量/时序违规。
- 本机暂无 docker、z3（python 包）、alive-tv、herd7；TLC 工具链脚本存在但需 JDK+jar 就位。路线图按“需新增安装”如实标注。

### 0.3 约束基线（来自仓库治理文件，形式化定理必须复刻这些自然语言不变量）

- `CLAUDE.md` Host-process safety invariants 9 条 + `LD_PRELOAD` Redlines 8 条（Four Zeros 在第 2 条）。
- `DECISIONS.md`（审计仓 8.8KB，最新 2026-11-26）：Four Zeros 豁免仅 4 类——robust futex 竞争/恢复、
  `process_vm_readv/writev`、一次性 TLS 身份缓存、vDSO `clock_gettime`；#906 ringbuf eventfd 被逐字回退。
- Trap 后端约束（CLAUDE.md:296-309）：SIGTRAP 内只允许审计过的 async-signal-safe helper，JIT 必须在 arm 前完成。

---

## 1. 五大子系统全栈代码盘点与可验证性分层

### 1.1 `vm/`：三套 eBPF 执行引擎，语义三角必须两两等价

| 组件 | 真实路径（读取副本） | 规模 | 角色 |
| --- | --- | --- | --- |
| vm-core 抽象 | `vm/vm-core/include/ebpf-vm.h`（250 行）+ `vm/vm-core/src/ebpf-vm.cpp`（106） | 小 | C ABI：`ebpf_create/load/exec/compile/register/toggle_bounds_check`；常量 `EBPF_MAX_INSTS=65536`、`MAX_EXT_FUNCS=8192`、`EBPF_STACK_SIZE=512` |
| LLVM JIT/AOT | `vm/llvm-jit/src/compiler.cpp`（1758）、`llvm_jit_context.cpp`（1069）、`compiler_utils.cpp`（403）、`vm.cpp`（359）、`ebpf_inst.h`（256） | ~8.2k 行（含测试 8160 统计） | 逐 opcode 翻 LLVM IR + ORC JIT，主力高性能后端 |
| uBPF 解释器 | `third_party/ubpf/vm/ubpf_vm.c`（2577） | 大 | switch 分派解释器，带运行时边界检查与 shadow-register UB 检测 |
| uBPF JIT | `…/vm/ubpf_jit_x86_64.c`（2690）、`ubpf_jit_arm64.c`（1916）、`ubpf_jit_support.c` | 大 | 双架构原生代码生成；另有 `ubpf_instruction_valid.c`（1119）加载期校验 |
| 兼容桥 | `vm/compat/llvm-vm/compat_llvm.cpp`、`vm/compat/ubpf-vm/compat_ubpf.cpp`、`vm/compat/include/ebpf_inst.h` | 薄 | 把两后端适配到 `bpftime_vm_impl` 统一接口 |

**LLVM JIT 逐条翻译的已核实语义事实（契约 A 的直接靶点）**：

- 寄存器模型：r0–r10 全部 `CreateAlloca(i64)`（compiler.cpp:376-380）；kernel 兼容模式入口清零（381-385）；r10 指向栈末（424）。
- 栈：`STACK_SIZE=(EBPF_STACK_SIZE+7)/8=64` 个 u64（compiler.cpp:42），非 kernel 模式按 `MAX_LOCAL_FUNC_DEPTH=32` 倍分配（399-409），
  kernel 模式 `compute_kernel_stack_bytes()` 静态扫描超 512 直接编译失败（227-235）。`CALL_STACK_SIZE=64`（43）。
- **ALU32 零扩展**：`emitStoreALUResult` 对非 ALU64 结果统一 `CreateZExt(i32→i64)`（compiler_utils.cpp:45-57）；
  32 位源操作数 `CreateTrunc`（26-29）。这是 BPF v1→v3 最常见偏差点，此处实现与内核“写 32 位清高 32 位”约定一致。
- **除零/模零约定不一致风险已被代码显式区分**：
  - DIV：`src_is_zero` select 到 0（compiler.cpp:681-764）；有符号除法先 trunc→SExt 修正（698-702），
    并对 `INT64_MIN / -1`、`INT32_MIN / -1` 溢出 select 回 MIN（705-754），避免 LLVM `sdiv` UB。
  - MOD：零除数时 select 返回 **dst 原值**（854-860），与 DIV 的“归零”不同；`SRem/URem` 分流（861-874）。
  - uBPF 解释器同约定：DIV 零→0（ubpf_vm.c:920-951, 1119-1148），MOD 零→保持 dst（986-1017, 1176-1205），
    并有完全相同的 MIN/-1 特判 → 两端手写一致，但**没有任何机器证明保证未来改动不漂移**。
- **移位掩码**：LSH/RSH/ARSH 的移位量先 `URem` 64（ALU64）或 32（ALU32）（compiler.cpp:801-811, 822-832, 960-968），
  对应 C 语言移位 UB 规避；uBPF 用 `SHIFT_MASK_32_BIT` 宏（ubpf_vm.c:969-1050）。
- **MOVSX（RFC 9669）**：offset ∈ {8,16,32} 走 trunc→SExt（compiler.cpp:899-943），非法 offset 编译报错。
- **LDX 无内嵌边界检查**：`emitLoadX` 直接 `GEP + CreateLoad`（compiler_utils.cpp:285-293），
  `LDXSB/SH/SW` 用 `sign_extend` 布尔选 SExt/ZExt（273-283）。宿主内存安全完全外推给 verifier 准入；
  对比 uBPF 解释器每个 LDX/ST 都走 `BOUNDS_CHECK_LOAD/STORE` 宏（ubpf_vm.c:1270-1390），
  内含 `COMPUTE_EFFECTIVE_ADDR` 的加法溢出/下溢检测（1244-1263）和可注册 `bounds_check` 回调。
- **原子操作内存序偏弱**：`emitAtomicBinOp` 全部 `AtomicOrdering::Monotonic`（compiler_utils.cpp:388）；
  CMPXCHG 也是 Monotonic/Monotonic（compiler.cpp:1702-1714），且先做一次**独立 plain load**（1698-1701）、
  `AtomicCmpXchg` 返回的 `{exchanged, success}` 结构体未被使用，r0 存的是 plain load 的 `beforeVal`（1715-1718）。
  内核 `BPF_ATOMIC` CMPXCHG 的 r0 语义是“旧值”，当前写法在无竞争时碰巧等价，弱内存序下的精确精化需要证明。
- LDDW：双字合法性全校验（compiler.cpp:1067-1090），pseudo src 0–6 分流，kernel 模式拒绝 src 3/4/5/6（1201-1277）。
- tail call（helper 12）：kernel 模式不写 r0（compiler_utils.cpp:351-358，注释说明内核 verifier 把它建模为 RET_VOID），
  非 kernel 模式保留“调用后即 exit”历史行为（362-364）。
- 模块出口有 `verifyModule`（compiler.cpp:1751），只保证 IR 良构，不保证语义。
- 已知 JIT 缺陷被运行时黑名单拦截：`ubpf_x86_jit_unsafe_fetch_into_r0`（fetch-atomic 以 r0 为基址时 x86 JIT 损坏 RAX），
  在 `bpftime_prog.cpp:337-348`（普通加载回退解释器）与 `:495-505`（trap 准入直接拒绝）两处使用。

### 1.2 `bpftime-verifier/`：PREVAIL 薄封装，默认关闭且覆盖面窄

- 封装层仅两文件：`src/bpftime-verifier.cpp`（159）+ `src/platform-impl.cpp`（114）。
- 流程（bpftime-verifier.cpp:64-103）：raw u64 → `ebpf_inst`（`static_assert(sizeof==8)`）→ PREVAIL `unmarshal` →
  `ebpf_verify_program`（CRAB 抽象解释，选项 `allow_division_by_zero=false`、`check_termination=true`，19-30）。
- 平台约束（platform-impl.cpp）：
  - section 白名单仅 `uprobe/uretprobe/tracepoint`，其余 `throw runtime_error`（21-28）→ **kprobe 类 section 无验证路径（#699）**。
  - map 类型仅 `BPF_MAP_TYPE_HASH/ARRAY/RINGBUF`（70-79）；inner map、ELF maps section 直接 throw（50-57, 81-86）。
  - helper 准入：`usable_helpers` 是 `thread_local set`（101），不在集合内 `get_helper_prototype` 抛异常（41-44）；
    非内核 helper 可注入自定义原型（bpftime-verifier.cpp:125-144）。
- 编译门禁：`ENABLE_EBPF_VERIFIER` 默认 OFF（runtime/CMakeLists.txt:212-217；CLAUDE.md:205-208 明示 #699 gap）。
- 运行时三级模式（bpftime_config.hpp:45-70）：默认 **WARNING——验证失败仍加载**；
  严格模式在 `syscall_context.cpp:1022-1066` 才返回 `-1/EINVAL`，NO_VERIFY 全跳过。
- #705 加载期拒绝的真实位置不在 verifier 而在 runtime：`bpftime_prog.cpp:313-333` 扫描全部 `0x85` CALL，
  凡 `registered_helper_ids` 未收录的 helper id 直接 `-EINVAL`（CALLX `0x8d` 与 CUDA 豁免）；
  另有 `reject_unsupported_program_helpers`（syscall_context.cpp:160-180）目前只硬拦 `bpf_find_vma`。
- Trap 信号安全门禁：`prepare_for_signal_execution`（bpftime_prog.cpp:453-515）逐条指令审计，
  白名单真值在 `helper_is_async_signal_safe`（bpf_helper.cpp:1420-1435）：仅 173/174/58/187，
  加 trap 专属 183/184/186；MPK、AOT、CUDA、CALLX、非 llvm/ubpf 后端一律 `-ENOTSUP`，且强制先 JIT 成功才 arm。

### 1.3 `runtime/`：SHM、锁、Maps、Helpers 四件套（非测试 C/C++ 约 28k 行）

规模头部：bpf_helper.cpp 1971、syscall_context.cpp 1735、bpftime_shm_internal.cpp 1475、bpftime_epoll.h 1299、
map_handler.cpp 1166、agent.cpp 938、perf_event_handler.cpp 765、bpftime_shm.cpp 781。

- **SHM 与锁**
  - `include/robust_shm_mutex.hpp`（130 行）：`PTHREAD_PROCESS_SHARED|PTHREAD_MUTEX_ROBUST`；
    `lock()` 遇 `EOWNERDEAD` 不 consistent 直接 unlock 闩锁 `ENOTRECOVERABLE→EBUSY`（55-83），
    `lock_and_recover()` 才调 `pthread_mutex_consistent`（85-104）。热路径 trylock 演进在
    `bpftime-fix-hotpath-trylock/runtime/include/robust_shm_mutex.hpp:115-176`：`pthread_mutex_trylock` +
    进程全局 `shm_trylock_skips` 计数，拿不到即跳过事件。
  - `bpftime_shm_internal.hpp`（466）：`atomic_pid_set<Capacity>` 全原子固定容量 PID 表（83-177），
    `static_assert(is_always_lock_free)`，SIGKILL 残留靠 `kill(pid,0)` 回收；`bpftime_cpu_exec_locks` 是
    1024 项 robust 数组（65-77，#1001 已整体删除，见 1.6）；epoch seqlock（52-61）。
  - `handler/handler_manager.hpp`：SHM 中央注册表，`handler_variant` 六类（unused/map/link/prog/perf_event/epoll/memfd）。
- **用户态 Maps**（`runtime/src/bpf_map/userspace/`，16 个 .cpp）
  - `ringbuf_map.cpp`（338）：三架构手写 acquire/release 宏——x86 编译屏障（36-56）、aarch64 `stlr/ldar`（58-78）、
    RISC-V `fence`（79-96）；双页布局 consumer_pos/producer_pos + data（172-192）；
    reserve 先发布 BUSY 位头再推进 producer_pos（275-315）、wrap 时写 DISCARD 填充记录（299-309）；
    consumer 见 BUSY 即退出（214-215）；submit 用 `__atomic_exchange_n(ACQ_REL)` 清 BUSY（323-334）。
  - `bpftime_hash_map.hpp` 审计仓版（244 行）：开放寻址+线性探测+三态墓碑（EMPTY/FILLED/DELETED），
    全部裸 `memcpy`、裸状态字、无原子、无锁——跨进程并发下不安全，是 #990 重写的直接对象。
  - 同目录还有 array、per_cpu_array/hash（`ensure_on_current_cpu` 仿内核 per-cpu 寻址，map_common_def.hpp:22-40）、
    lpm_trie（606 行，trie 节点经 SHM segment_manager 构造，#959 修过创建者局部引用）、
    queue/stack、prog_array、stack_trace、bloom、lru、perf_event_array。
- **Helpers**：`bpf_helper.cpp`
  - probe_read 预读窗口：审计仓 `PROBE_READ_AHEAD_CAP=128`（:109），TLS 窗口结构（111-118），
    命中判定含 generation 与上界（193-203），miss 时按 `probe_page_remaining`（= `page_size - addr%page_size`，814-821）
    夹取，保证单次 `process_vm_readv` 不跨页（207-233）；#984 副本演进为 512B 窗口 + 64B lookbehind +
    位编码 config（低 13 位字节数、高字段 pre 字节，bpf_helper.cpp:209-260），后向窗口起始
    `start=addr-behind` 同样夹在页内（`4096-(offset-behind)`）。
  - trap/SIGTRAP 路径显式不开启窗口（注释 104-106），`bpf_probe_read` 不在信号安全白名单。
  - 时间类 helper 走 vDSO `clock_gettime`（316-336 等），属 DECISIONS 豁免。

### 1.4 内核-用户态混合 Maps 与 daemon（真实 `bpf()`/`mmap()` 交互面）

- `bpf_map/shared/` 四套：array/hash/percpu_array/perf_event_array 的 `*_kernel_user.cpp`。
- array 共享（array_map_kernel_user.cpp，236）：`bpf_map_get_fd_by_id` 拿内核 fd（46）→ `bpf_obj_get_info_by_fd` 校准
  value_size/max_entries（54-62）→ **两段 mmap**：先 `MAP_SHARED|MAP_ANONYMOUS` 占位（75-76），
  再 `MAP_FIXED` 把同一区间替换成内核 map fd 的真实映射（89-90）；之后 lookup/update 直接指针算术
  `mmap_ptr[key*value_size]`（142, 176），失败回退 `bpf_map_lookup/update_elem` 系统调用（147, 180）。
- perf event 共享（perf_event_array_kernel_user.cpp，519）：创建 `BPF_MAP_TYPE_USER_RINGBUF`（106-108）→
  建 transporter 内核 eBPF 程序把内核 perf map 搬到 user ringbuf（133）→ `perf_event_open` +
  `ioctl(PERF_EVENT_IOC_SET_BPF/ENABLE)`（129-152）；消费端 libbpf `user_ring_buffer__new`（258）。
- daemon/：内核态 `bpf_tracer.bpf.c`（735 行）挂 `tracepoint/syscalls/sys_enter_bpf`、`sys_exit_bpf`、
  open/openat 等 tracepoint，经 `bpf_ringbuf_submit` 上报；用户态 `handle_bpf_event.cpp`（460）按
  BPF_MAP_CREATE/PROG_LOAD/LINK_CREATE 等枚举分流。这是“包含 Linux 内核”联合验证里内核侧的真实观测点。

### 1.5 `syscall-server/`：虚拟 FD 状态机（fake kernel）与注入层

- 拦截面（syscall_server_main.cpp）：`bpf`（经 `syscall()` 包装 618）、`mmap/mmap64`（338-364）、`munmap`、
  `close`、`dup3`、`fcntl`、`ioctl`、`epoll_*`、`open/openat/fopen`、`memfd_create`；每个导出都先备 `call_original`。
- FD 台账唯一性：`reserve_handle_fd` 用 `/dev/null` open + `fcntl F_DUPFD` 保证 mock fd > 2（221-248）；
  CLAUDE.md 明确禁止 syscall-server 之外出现第二本 fd/mmap 台账。
- mmap 分流（handle_mmap64, 1369-1436）：ringbuf fd → consumer/producer page、array fd → 原始数据指针、
  software perf event → 原始环形缓冲，三者登记进 `mocked_mmap_values`（`unordered_set<uintptr_t>`）；
  其余全部 passthrough，注释记录了曾因重复 orig mmap 导致 ASan 嵌套 SEGV 的真实事故（1425-1434）。
  munmap 仅对登记地址做模拟回收（1599-1611）。
- dup 代数：`handle_dup3`/`handle_fcntl` 对 map fd 调 `bpftime_maps_dup` 维护别名集（1643-1683）。
- 开关：所有 mock 路径先查 `mock_active_for_current_thread()` / `mock_enabled_for_current_thread()`，关闭即直通内核。
- 分层纪律（CLAUDE.md:320-351）：syscall-server 自带独立 seccomp（`seccomp_notifier.cpp` 398 行，USER_NOTIF ABI），
  与 `attach/` 下事件源 seccomp 物理隔离，仅允许经 `get_call_hook/set_call_hook` 函数指针 seam 耦合。
- 注入层 `attach/`（约 19.7k 行）：frida_uprobe（GumInvocation 回调）、trap_uprobe（1358 行，SIGTRAP +
  三阶段写计数器、RISC-V 4 字节/2 mod 4 对齐校验）、syscall_trace、nv_attach（1992 行 CUDA）、
  text_segment_transformer（614 行，劫持 `__libc_start_main`，#761 后 exit(1) 已移除）。
- agent.cpp（938）：构造期 `getenv` 早入（127）、IPC 线程可选且异常不外逃（356-360）、static TLS 重入守卫体系。

### 1.6 近期真实 PR 的架构演进（决定验证对象必须按“新形态”建模）

- #990：哈希表从墓碑开放寻址重写为 index-chained + 带 tag 空闲链（`bpftime-pr1001-1003-merge/.../bpftime_hash_map.hpp`，430 行）：
  `_free_head` 高 32 位单调 tag（`TAG_INC=1ULL<<32`，60-62）使 ABA CAS 失败、`alloc_slot/free_slot`（134-177）、
  64 路 robust stripe 锁、`SLOT_WRITING` 两阶段发布、`bucket_hdr.del_gen` seqlock + `find_slot` 无锁重试（179-220）。
- #1001：删除 `bpftime_cpu_exec_locks` 与入口 `bpf_cpu_execution_guard`，改为每次调用惰性缓存 CPU 号
  （提交 `7dd238b7`，bpftime_prog.cpp 净减 99 行）；per-cpu map 寻址保留 `ensure_on_current_cpu`。
- #959/#987：`bpftime_shm_safe.hpp` 的 `shm_local_table`——`static_assert` 平凡析构（314-329）、
  tag 状态机 IDLE/BUSY/READY/FAILED（319-328）、fork epoch 编码进 tag（333-339），消除 SHM 内 C++ 虚表/裸指针跨进程解释。
- #906：ringbuf eventfd 唤醒被逐字回退（审计仓提交 `cc0fa543`），热路径回到纯 SHM 提交。

---

## 2. 真实缺陷 → 代码位置 → 形式化性质 → 验证技术映射表

| # | 真实缺陷/高危模式（出处） | 精确代码位置 | 需证明的形式化性质 | 最优技术（100% 确定性拦截角度） |
| --- | --- | --- | --- | --- |
| 1 | ALU32 零扩展、DIV 零→0、MOD 零→保持、移位掩码、SDIV 溢出在三引擎间漂移 | llvmbpf `compiler.cpp:671-970`、`compiler_utils.cpp:45-57`；ubpf `ubpf_vm.c:896-1205`；内核 `kernel/bpf/core.c` | 对全部 opcode × 操作数宽度，三端 `step` 函数输出寄存器/PC 观测等价 | Lean 4 `BitVec 64/32` 可执行 spec + `bv_decide` 边界枚举 + 三方差分共执行 |
| 2 | CMPXCHG 独立 plain load、结果结构体丢弃、全原子 Monotonic 弱序 | `compiler.cpp:1690-1719`、`compiler_utils.cpp:372-401` | 原子 RMW 对内核 `BPF_ATOMIC` 的精化：r0 旧值、fetch 语义、内存序不弱于要求 | Lean 原子状态机 + herd7/LKMM litmus + 真实 ARM64/x86 差分 |
| 3 | LLVM JIT 的 LDX/ST 无任何边界检查，安全全靠准入 | `compiler_utils.cpp:285-293,156-164` vs ubpf `ubpf_vm.c:1244-1390` | 准入通过 ⇒ 所有访存地址落在栈 [-512,0)、map value 区间或合法 helper 窗口内 | Verifier tnum/区间可靠性定理（Lean）+ 翻译验证 IR 内 GEP 偏移守恒 |
| 4 | #990 前墓碑表无锁并发损坏；空闲链 ABA | 审计仓 `bpftime_hash_map.hpp:52-240`；新形态同文件 430 行版 `alloc/free_slot` | 线性化、ABA 免疫（tag 单调）、无锁查找无撕裂、stripe 锁无死锁 | TLA+/GenMC/CDSChecker 模型检验 + Lean 指针模运算与 tag 不变量 |
| 5 | ringbuf 弱内存序、wrap 饿死、torn read、#906 eventfd 违规 | `ringbuf_map.cpp:36-99,194-334` | acquire/release 同步、BUSY 位协议、消费保序、wrap 后活性、无撕裂 | herd7 litmus（aarch64 stlr/ldar 实测）+ TLA+ 协议模型 + Lean 模运算 header 不变量 |
| 6 | #984 probe_read 双向窗口地址算术跨页/下溢 | `bpf_helper.cpp:207-238,814-821`；#984 副本 `:209-260` | `[start,start+fetch)` 恒在同一 4KiB 页内且包含请求区间；lookbehind 不绕过页下界 | Lean `BitVec 64` 页内算术定理（`bv_decide` 可穷举 offset 0..4095） |
| 7 | #959 SHM 跨进程虚表/裸指针/创建者局部引用 | `bpftime_shm_safe.hpp:307-363`、`lpm_trie_map.cpp:94-95` | SHM 布局平凡可复制、无进程局部指针、tag 状态机闭包、fork epoch 安全 | C++ 概念/`static_assert` 门禁 + Lean 布局代数 + 调用图禁止虚表入 SHM |
| 8 | #1001 去锁后 per-CPU 数据归属与惰性 pin | `bpftime_prog.cpp`（#1001 diff）、`map_common_def.hpp:22-40` | 同一事件内 CPU 号稳定 ⇒ per-cpu 槽寻址一致；无锁化后无新增数据竞争 | TLA+/GenMC + TSan 压力 + Lean 索引函数单射性 |
| 9 | robust mutex 死持有者恢复语义 | `robust_shm_mutex.hpp:55-104`；trylock 版 115-176 | EOWNERDEAD 恢复协议、ENOTRECOVERABLE 闩锁、trylock 非阻塞（skip 计数） | TLA+ 故障注入模型（holder crash 动作）+ Lean 锁状态机 |
| 10 | #699 verifier 默认关闭/kprobe 未验；#705 helper 注册缺口 | `syscall_context.cpp:1022-1066`、`bpftime_prog.cpp:313-333`、platform-impl.cpp:21-28 | 准入策略完备性：每条 CALL 的 helper id ∈ 注册集；section 覆盖矩阵显式化 | 字节码静态扫描门禁（CI 强拦）+ Lean 准入状态机 + 豁免策略机检 |
| 11 | trap 后端 async-signal-safe 白名单逃逸 | `bpf_helper.cpp:1420-1435`、`bpftime_prog.cpp:453-515` | 信号上下文可达调用图是白名单函数的下闭包，无 malloc/锁/异常/非异步安全 syscall | ELF/LLVM IR 静态调用图 soundness gate + Lean 白名单包含关系证明 |
| 12 | 虚拟 FD 与真实 FD 冲突、dup/mmap 别名台账 | `syscall_context.cpp:221-248,1369-1436,1643-1683` | mock fd 与 kernel fd 不相交；mmap 台账与 munmap/close 精化；passthrough 保持宿主语义 | Lean FD 抽象状态机（map/set 代数）+ 模型检验序列等价 |
| 13 | uBPF x86 JIT fetch-atomic r0 损坏（现存运行时黑名单） | `bpftime_prog.cpp:337-348,495-505`；`ubpf_jit_x86_64.c` | JIT 产物与解释器逐指令观测等价（黑名单应可由证明替代并最终删除） | Alive2 风格 IR/机器码翻译验证 + 差分共执行收敛黑名单 |
| 14 | Four Zeros：热路径未特批 syscall / 异常跨 extern C / 静态堆析构 | DECISIONS 2026-11-26；agent.cpp:356-360；CLAUDE.md:238-259 | 热路径调用图 syscall 集合 ⊆ 4 项豁免；无 `__cxa_atexit` 堆容器；边界 catch 全闭合 | 编译期 ELF/IR 调用图 + 重定位/syscall 指令扫描门禁（每 PR 机检） |
| 15 | LDDW 双字/pseudo 解析与越界 PC | `compiler.cpp:1052-1340`、`loadJmpDstBlock`（compiler_utils.cpp:197-214） | 解码器全知（任意 8 字节流要么合法要么报错）、跳转目标恒在指令边界且不落入 LDDW 半字 | Lean 解码器函数 + 模糊差分（对照内核 verifier 拒绝集） |

**共性结论**：第 1/3/6/10/12/15 项是有限域位向量与状态机问题，Lean 4 `bv_decide` 可做确定性穷尽；
第 2/4/5/8/9 项是并发/弱内存问题，Lean 单独不够，必须 TLA+/GenMC/herd7 闭环；
第 7/11/14 项是“模型与 C++ 两张皮”风险最高的项，只能靠静态调用图/类型门禁把证明对象绑定到真实构建产物。

---

## 3. 包含 Linux 内核的跨空间联合验证（Cross-Space Co-Verification）四层契约

### 3.0 总体架构：一份 Spec，四个证明义务，三条证据链

```
                    ┌─────────────────────────────────────────────┐
                    │  EbpfSpec.lean：权威可执行 eBPF 机器语义规约  │
                    │  (BitVec 64/32 step、内存模型、helper 抽象)   │
                    └───────────────┬─────────────────────────────┘
              定理绑定（手工+提取）  │  差分共执行（自动，反例回归）
        ┌──────────────────┬────────┴────────┬───────────────────┐
        ▼                  ▼                 ▼                   ▼
 Linux kernel/bpf   llvmbpf LLVM IR    uBPF 解释器/双架构JIT   PREVAIL 准入
 core.c + verifier  compiler.cpp       ubpf_vm.c/jit_*.c      ebpf-verifier
 + arch JIT         (真实 .ll 提取)                           (tnum/区间)
        └───────── 契约 A：指令级观测等价 ──────────────────────┘
              契约 B：准入 ⇒ 宿主/内核内存安全（复合定理）
              契约 C：内核-用户态 Map/Ringbuf 协议精化
              契约 D：虚拟 FD 状态机 + Four Zeros 宿主红线
```

三条证据链缺一不可：(1) Lean 定理链处理有限域确定性；(2) 模型检验/弱内存工具处理并发；
(3) 静态提取与差分共执行把模型钉死在真实 C/C++ 产物上，防止“两张皮”。

### 3.1 契约 A：eBPF ISA 与 JIT/解释器双端可观测等价

**共同基准**：一份 Lean 4 可执行参考模型 `EbpfSpec.step : State × Inst → Except Error State`，
State 含 11 个 `BitVec 64` 寄存器、512 字节栈、PC、内存抽象（区间授权表）、helper 编号表。
Spec 的每条规则按 Linux 内核 ISA 文档（BPF v1–v4）书写，并把 bpftime 已手写的特殊约定显式编码：

- `ALU32` 结果零扩展（对照 llvmbpf `compiler_utils.cpp:53-55` 的 ZExt 与 ubpf `ubpf_vm.c:1765-1767` 统一 `&= UINT32_MAX`）。
- DIV 零→0、MOD 零→dst 保持、SDIV/SMOD 的 MIN/-1 饱和（对照 `compiler.cpp:705-754, 854-860` 与 `ubpf_vm.c:920-1205`）。
- 移位量掩码 64/32（对照 `compiler.cpp:804-810` 的 URem 与 ubpf SHIFT_MASK 宏）。
- `LDX_MEMSX` 符号扩展、MOVSX 8/16/32（`compiler.cpp:899-943`、`compiler_utils.cpp:280`）。
- 原子指令 fetch/non-fetch、XCHG、CMPXCHG 的 r0 旧值约定（重点核对 `compiler.cpp:1690-1719` 的偏差）。

**四个证明义务**：

1. **Spec 自洽**：`step` 是全函数（illegal opcode/越界 PC 返回 `Except.error`，对应 llvmbpf 的 StringError 路径
   如 `compiler.cpp:625-630, 1730-1735` 与 ubpf `ubpf_instruction_valid.c`），无隐式部分函数。
2. **llvmbpf 翻译正确**：对每条 opcode，证明生成的 LLVM IR 片段在符号执行下与 `Spec.step` 等价。
   务实路径不是证明 LLVM 后端本身，而是**翻译验证（Translation Validation）**：
   从 `do_aot_compile(print_ir)` 导出真实 `.ll`（`llvm_jit_context.cpp:555-656` 已提供 AOT 导出入口），
   以单条 eBPF 指令为单位配对“前置 IR 符号状态 → 后置 IR 符号状态”，用 Alive2 风格的 SMT 判定与 Spec 对齐。
3. **uBPF 解释器/JIT 义务**：解释器 `ubpf_vm.c` switch 各 case 与 Spec 差分；JIT（x86_64 2690 行/arm64 1916 行）
   经同一差分套件覆盖，现存 `ubpf_x86_jit_unsafe_fetch_into_r0` 黑名单（`bpftime_prog.cpp:500-504`）作为已知反例回归种子，
   证明补齐后黑名单才能删除。
4. **内核侧义务**：在 Linux VM/容器内对同一批字节码用 `BPF_PROG_TEST_RUN` 取内核结果；
   内核 JIT（`arch/x86/net/bpf_jit_comp.c`、`arch/arm64/net/bpf_jit_comp.c`）与解释器 `kernel/bpf/core.c`
   作为第四方参照。内核本身不在本机 Lean 证明范围内，而是以差分+既有学术结果（Serval/Agni/CertiJIT 类，见 trae 调研）背书。

**已识别的细微偏差高发点（读码实证，不是猜测）**：

- CMPXCHG 的 plain load + 丢弃 cmpxchg 成功标志（`compiler.cpp:1698-1718`）：弱序机器上内核语义要求的 r0 旧值
  在竞争窗口内可能不是原子快照值——差分套件必须含多线程 CMPXCHG 竞争用例，单线程差分永远抓不到。
- 原子操作一律 Monotonic（`compiler_utils.cpp:388`）：内核 BPF 原子在架构上依赖自然对齐强排序保证，
  ARM64 上 Monotonic 是否足够需要 herd7  litmus 反证。
- `kernel_compatible_mode` 与默认模式的 tail call 分歧（`compiler_utils.cpp:356-364`）：Spec 必须模式参数化，
  防止差分用错模式得到假绿。
- LDDW pseudo 在 kernel 模式只接受 src 1/2（`compiler.cpp:1099-1142`），默认模式接受 0–6：Spec 同样双模式。

### 3.2 契约 B：Verifier 准入与宿主/内核内存安全复合定理

内核 verifier 保护内核地址空间；bpftime 的 JIT 代码跑在宿主业务进程里，保护对象是宿主全部地址空间，义务更重。
复合定理陈述：

> 若程序 P 通过准入检查（PREVAIL 通过或内核 verifier 通过）且其 helper 调用集 ⊆ 注册白名单，
> 则在 llvmbpf JIT 执行 P 的任意一步，所有显式访存（LDX/ST/STX）地址都属于：
> (i) 栈区间 `[r10-512, r10)`；(ii) 已授权 map value 区间；(iii) 经 `bpf_probe_read*` 故障安全后端访问的宿主窗口；
> 且不会破坏宿主 ABI（callee-saved 寄存器、栈对齐、信号掩码）。

分解证明：

1. **区间传递函数可靠性**：PREVAIL 的 CRAB 域（`ebpf-verifier/src/crab/ebpf_domain.cpp`、splitdbm、interval）
   与内核 `tnum`（type nums）本质是寄存器区间/位未知抽象。Lean 侧形式化同一抽象域 `AbsReg := Interval × TNum`，
   证明 `γ(transfer(abs)) ⊇ concrete(step)`（抽象解释 soundness）。这是整个复合定理的数学核心，
   也是 PREVAIL 学术前身的标准做法，可独立于 bpftime 先证。
2. **栈边界**：llvmbpf kernel 模式编译期已强制 `kernel_stack_bytes ≤ 512`（`compiler.cpp:229-235`），
   但默认模式栈深是 `512×32`（`:399-409`）——准入定理必须按模式分别陈述，
   并证明 r10 相对 GEP 的所有偏移 `inst.offset` 落在分配区间内（ubpf 侧已有运行时 `BOUNDS_CHECK` 可作交叉验证）。
3. **Map value 区间**：LDDW pseudo map_val 解析出的指针（`compiler.cpp:1129-1199`）携带区间标签，
   证明其后继 LDX/ST 偏移不超过 `value_size`；shared map 还要纳入 mmap 区间
   （`array_map_kernel_user.cpp:71-99` 的 mmap_sz 页对齐）。
4. **probe_read 窗口**：`bpf_probe_read` 自身是 helper 黑盒，定理义务落在窗口算术——
   即第 2 节第 6 行的页内不跨页性质（`bpf_helper.cpp:207-233, 814-821`），
   加上“故障一律 `-EFAULT` 返回、绝不解引用未检指针”的控制流性质（`:245-259`）。
5. **helper 白名单复合**：#705 扫描（`bpftime_prog.cpp:313-333`）与 trap 白名单（`:470-494`）
   抽象成 Lean 准入状态机的两条规则，证明“被拒绝的 helper 不可能出现在可执行轨迹里”。
6. **当前缺口如实标注**：verifier 默认 OFF 且 WARNING 模式失败仍加载（`syscall_context.cpp:1042-1063`）、
   kprobe section 无验证路径（platform-impl.cpp:21-28）。在这些开关下复合定理的前提不成立，
   形式化交付物应把“STRICT + 全 section 覆盖”列为定理生效的显式配置前置条件，而不是假装现状已安全。

### 3.3 契约 C：内核-用户态混合 Map 与 Ringbuf 协议精化

**C-1 ABI 布局兼容（静态可证部分）**：

- 用户态 ringbuf 复刻内核 `kernel/bpf/ringbuf.c` 的记录格式：`ringbuf_hdr{uint32 len; int32 fd}` +
  8 字节对齐 `roundup_len`（ringbuf_map.cpp:23-29, 254-257, 268-269），BUSY/DISCARD 位语义同名同义。
  Lean 定理：header 尺寸、对齐掩码、`pos & mask()` 模运算（mask = max_ent-1，要求 max_ent 为 2 的幂，
  构造期需校验）与内核 UAPI 头 `bpf_ringbuf.h` 常量逐项相等——用 `bv_decide` 对小尺寸布局穷举。
- mmap 共享 map 的区间等式：`mmap_sz = roundup(roundup(value_sz,8)*max_entries, page_sz)`
  （`array_map_kernel_user.cpp:27-35`），证明用户态指针算术 `key*value_size` 永不越过 mmap_sz。
- 两段 mmap（匿名占位 + MAP_FIXED 替换，`:75-99`）建模为一次“区间授权原子切换”，
  证明切换前后该区间不存在其他台账引用（与契约 D 的 mmap 台账联动）。

**C-2 并发协议（模型检验部分）**：把 `ringbuf::reserve/submit/fetch_data`（ringbuf_map.cpp:194-334）
抽象成 TLA+/PlusCal 三进程模型（N producer、1 consumer、1 crash 动作），不变量：

- `NoTornRead`：consumer 仅在 BUSY 位清零后读载荷（对应 `:214-215` 的 bail-out 与 acquire load `:211`）。
- `Order`：consumer 见到的记录序与 producer_pos 单调序一致。
- `NoDeadlock/WrapLiveness`：wrap 填充记录带 DISCARD 位（`:299-309`）后 consumer 必能跳过；
  reserve 在 ENOSPC 时返回空而非阻塞（`:294-297`）。
- `CrashSafety`：producer 在 reserve 中途被 SIGKILL，恢复后的 holder 见 BUSY 头仍可推进
  （注释 `:275-276` 的设计意图，模型里用 crash 动作证）。

弱内存序部分下沉到 herd7：直接抽取 `smp_store_release_ul/smp_load_acquire_ul` 三架构宏
（ringbuf_map.cpp:36-99）写成 litmus，验证 aarch64 `stlr/ldar`、RISC-V fence 下 producer 数据→header→pos
的发布顺序；x86 屏障版作为 TSO 对照。GenMC/CDSChecker 对 C++ 原子版（`__atomic_*` 与 #990 哈希表）跑无界交错。

**C-3 转运程序义务**：perf_event 共享路径的 transporter 是真实内核 eBPF（`perf_event_array_kernel_user.cpp:133`），
它本身受内核 verifier 约束；联合验证把它视为内核侧可信组件，用户态义务收窄为
“USER_RINGBUF 消费协议与内核 `bpf_ringbuf_commit` 生产者协议兼容”，靠 C-1/C-2 覆盖。

### 3.4 契约 D：虚拟 FD 状态机与 Four Zeros 宿主红线

**D-1 FD/mmap 精化（Lean 抽象状态机）**：状态 = `(mock_fds : FdSet, kernel_fds : FdSet, mmap_ledger : AddrSet)`，
初始 `mock_fds ∩ kernel_fds = ∅`。逐条证明 syscall-server 导出函数保持不变量：

- `reserve_handle_fd`：真实 `/dev/null` fd 经 `F_DUPFD` 抬到 >2（syscall_context.cpp:221-248），
  插入 mock_fds 后仍与 kernel_fds 不相交。
- `handle_mmap64`：mock 命中只登记 `mocked_mmap_values`（:1386-1414），未命中唯一 passthrough
  （:1435，注释中的重复 mmap 事故作为反例回归）；`munmap` 仅消费台账地址（:1599-1611）。
- `dup3/fcntl`：map fd 别名经 `bpftime_maps_dup` 同步（:1652-1683），证明 close 任一别名时引用计数语义不丢不漏。
- 精化陈述：对宿主程序可见的返回值/errno 序列，mock 开启时与“纯内核 + 等价 bpf() 语义”轨迹不可区分
  （fail-open 直通路径本身就是精化的兜底动作）。

**D-2 Four Zeros 静态+形式化双重证明**：这是最适合做成每 PR 100% 机检的部分。

- 静态侧（soundness gate）：对注入 `.so` 做两层扫描——ELF 重定位/未定义符号表 + LLVM IR 调用图，
  从热路径根集合（uprobe/syscall 回调、BPF helper、ringbuf reserve/submit、构造早入/exit 路径）求可达闭包，
  断言：syscall 指令/包装函数集合 ⊆ DECISIONS 四项豁免（futex-in-robust、process_vm_readv/writev、
  一次性身份缓存、vDSO clock_gettime）；无 `malloc/new/abort/exit/_exit/terminate` 可达；
  无 `static` 堆持有容器（杜绝 `__cxa_atexit` 析构竞态，DECISIONS 2026-11-26 第 4 条）。
- 形式化侧：豁免策略本身写成 Lean 数据类型 `Exemption := RobustFutex | PvmReadv | PvmWritev | ColdIdentity | VdsoClock`，
  证明静态工具产出的调用图摘要与豁免表的包含关系判定是决策过程的可信表示；
  robust trylock 的“拿不到即 skip 并计数、绝不阻塞”（trylock 版 `robust_shm_mutex.hpp:157-176`）
  用 TLA+ 证无等待（wait-free bounded）性质。
- fork 安全：`atomic_pid_set` 与 `shm_local_table` 的 fork epoch 机制（bpftime_shm_internal.hpp:83-177、
  bpftime_shm_safe.hpp:333-339）建模 fork 动作后子进程惰性、epoch 翻转使旧 tag 全部失配，
  证明子进程不会解引用父进程局部表项。

---

## 4. “用 Lean 吗？”——适用边界、模块设计与防两张皮闭环

### 4.1 结论先行

**用 Lean 4，但只让它承担有限域语义与状态机定理；并发弱内存、真实 C++ 产物符合性分别交给模型检验与静态/差分工具。**
依据是本机已验证的工程事实：Lean 4.36.0 与 rl-sched-formal-poc 的 core-only（无 mathlib）模式可零依赖构建，
`bv_decide`/`native_decide` 反射、`CollectAxioms` 公理审计、可执行 `step` Oracle 三条能力全部在仓内跑通过；
而 C++ 数据竞争（#990）、弱内存序（ringbuf 三架构宏）本质不是确定性位向量问题，Lean 建模成本高且无法绑定真实内存模型，
强行全押 Lean 会产出无法回归真实代码的纸面证明。

### 4.2 建议 Lean 工程结构（复刻 rl-sched-formal-poc 的 Basic/Step/Invariants/Proofs/AxiomAudit 分层）

```
bpftime-formal/lean/BpftimeFormal/
  Isa/Basic.lean          -- 类型：Reg(Fin 11)、BitVec 64/32、Inst 解码、State、Error
  Isa/Step.lean           -- 全函数 step：ALU/JMP/LDX/ST/ATOMIC/LDDW/CALL/EXIT，双模式参数
  Isa/Decode.lean         -- 8 字节流 ↔ Inst 全知解码器（含 LDDW 双字）
  Alu/BitVecSem.lean      -- DIV/MOD/移位/MOVSX/ALU32 零扩展逐类定理，bv_decide 穷尽
  Mem/Interval.lean       -- 区间/tnum 抽象域与传递函数 soundness
  Mem/ProbeWindow.lean    -- probe_read 页内窗口地址算术定理
  Ringbuf/Protocol.lean   -- header 位运算、模运算、布局不变量
  Hashmap/FreeList.lean   -- tag 单调 ⇒ ABA 免疫、slot 索引不变量
  Fd/StateMachine.lean    -- 虚拟 FD 台账不相交/精化（契约 D-1）
  Admission/Policies.lean -- helper 白名单、trap 信号安全准入状态机
  Proofs.lean             -- 归纳主定理（零 sorry/admit/axiom）
  AxiomAudit.lean         -- CollectAxioms JSON 门禁（直接复用 MidoDispatch 模式）
lakefile.lean             -- core-only，globs 显式枚举，WIP 文件不入默认 target
lean-toolchain            -- leanprover/lean4:v4.36.0（与本机及 POC 一致）
```

### 4.3 五个最适合 Lean 4 的高价值核心（附具体定理形态）

1. **eBPF 可执行参考模型 `Isa/Step.lean`**：寄存器用 `BitVec 64`、32 位运算先 `truncate` 再 `zeroExtend`，
   与 `compiler_utils.cpp:45-57` 的 ZExt 逐行对应。`step` 编译为可执行文件即 Golden Oracle，支持 `#eval` 单步核对。
2. **ALU 边界等价定理 `Alu/BitVecSem.lean`**：
   - `div_zero : step (DIV d 0) = {regs with d := 0}`；
   - `mod_zero_keeps_dst : step (MOD d 0) = unchanged d`（精确复刻 `compiler.cpp:854-860` 与 ubpf 的分歧约定）；
   - `shift_masked : shl r n = shl r (n % 64)`（对应 URem，`:804-810`）；
   - `sdiv_overflow_sat : sdiv INT64_MIN (-1) = INT64_MIN`。
   操作数空间有限（32/64 位边界值 + 随机切片），`bv_decide` 可对边界集合确定性穷尽，零 `sorry`。
3. **probe_read 页内窗口定理 `Mem/ProbeWindow.lean`**：对 `offset : BitVec 12`（页内偏移 0..4095）、
   `size ≤ 512`、`pre ≤ 64`，证明 #984 副本 `start=addr-behind`、`fetch ≤ 4096-(offset-behind)`
   （bpf_helper.cpp:235-243 与 #984 版 :235-243）满足 `start ≥ pageBase(addr) ∧ start+fetch ≤ pageBase+4096`。
   这是纯位向量算术，`bv_decide` 全枚举 4096 个 offset，一次性锁死 #984 类回归。
4. **准入抽象域可靠性 `Mem/Interval.lean`**：形式化 tnum（value/mask 两个 BitVec64）与区间传递函数，
   证明抽象映射单调且 over-approximate；进而陈述契约 B 的核心引理“注册区间非空 ⇒ 具体访存不越界”。
5. **Ringbuf/FreeList/Fd 不变量**：`(pos & mask) + len ≤ max_ent` 的模运算安全、
   `_free_head` tag 严格单调 ⇒ 任意 ABA 复用 CAS 失败（对照 `bpftime_hash_map.hpp:146-177`）、
   FD 两集合不相交归纳（对照 syscall_context 台账操作）。这些是有限状态归纳，Lean 归纳证明与 TLA+ 模型检验互验。

### 4.4 只靠 Lean 不够的四类闭环（防“模型与代码两张皮”）

**闭环 1：真实 LLVM IR 翻译验证（对接契约 A 义务 2）**

- 数据源：llvmbpf 已有 AOT 导出（`llvm_jit_context.cpp:555-656` `do_aot_compile(print_ir)`），
  CI 中对指令级测试程序（`vm/llvm-jit/test/unit-test/bpf_progs.h` 489 行现有用例）批量产出 `.ll`。
- 工具链：以 Alive2 的 SMT 翻译验证范式为目标（本机需安装 alive-tv/z3，当前均缺失，路线图显式列为前置）；
  过渡期先用“IR 符号解释器（Python 子集）+ Lean Spec”配对判定，每条 eBPF 指令一条 IR 片段，
  证明义务粒度与 `compiler.cpp` switch case（632-1735）一一对应，新增 opcode 时强制新增配对，CI 缺配对即红。
- CMPXCHG/原子类指令单独走内存模型通道，不进普通 ALU 配对。

**闭环 2：三方/四方差分共执行（Golden Oracle 工业化）**

- 四方同输入：Lean 编译出的参考解释器 ↔ Linux 内核 `BPF_PROG_TEST_RUN`（Linux VM/容器，本机 macOS 无法直接跑，
  用现有 Linux runner 仓与 CI x86/arm64 镜像）↔ llvmbpf JIT ↔ uBPF 解释器。
- 输入生成：边界值定向集（0、全 1、INT_MIN、-1、2^32-1、2^63、2^64-1、移位 0/31/32/63/64）+
  字节码级变异 fuzz（复用 ubpf 自带 `libfuzzer` 目录与 `ubpf_instruction_valid.c` 的合法指令空间）。
- 分歧即 bug：差分不需要“证明”，它提供反例；每个反例回灌成 Lean 定理回归用例与静态测试。
  rl-sched-formal-poc 的 `l2/oracle_compare.py`（44KB）与 fail-closed `l2_source_ctx.py` 可直接改造为差分驱动骨架。

**闭环 3：并发与弱内存（对接契约 C-2、#990、#1001）**

- TLA+/TLC：ringbuf 协议、robust mutex 恢复、FD 状态机的有限实例模型；复用 POC 的 `live_tlc_gate.py`
  真 JVM 门禁模式（拒绝缓存 verdict），小规模 N=3 producer 先跑通再扩。
- herd7 + LKMM：把 ringbuf_map.cpp:36-99 三架构宏与 #990 的 `__atomic_*` 写成 litmus，
  在 aarch64/x86 模型上检查发布-订阅、消息传递（MP）、store buffering（SB）经典弱序反例；
  重点复核 llvmbpf 原子 Monotonic（compiler_utils.cpp:388）是否满足 ringbuf 所需的 release/acquire。
- GenMC/CDSChecker：对 C++ 原子实现做无界交错检验，#990 空闲链 CAS 与 find_slot 重试是首要靶子；
- TSan/压力实测作为最后一层（形式化工具建模假设的经验校验，不替代证明）。

**闭环 4：Four Zeros 静态调用图 Soundness Gate（对接契约 D-2，ROI 最高的机检项）**

- 输入是真实构建产物：对 `bpftime-agent`/`bpftime-syscall-server` 的 `.so` 同时解析 ELF（重定位+未定义符号+
  syscall 指令扫描）与编译期导出的 LLVM IR 调用图，双表示交叉防绕过。
- 根集合与豁免表代码化（Lean `Admission/Policies.lean` 持有同一份豁免枚举，静态工具生成 JSON 摘要，
  Lean 侧证明包含关系判定函数全知）；新增 syscall 调用若不在枚举内，PR 门禁直接失败，
  必须先走 DECISIONS.md 维护者特批流程再更新枚举——把 R085/Four Zeros 从人工 review 变成机器强拦截。
- 同类扫描覆盖：`extern "C"` 边界 catch 闭合、SHM 内类型平凡可析构（#987 的 static_assert 体系扩展）、
  trap 白名单下闭包（`helper_is_async_signal_safe` 的传递闭包无黑名单函数）。

### 4.5 防两张皮的三条工程纪律（直接采自 POC 现存做法）

1. **公理/`sorry` 审计入 CI**：AxiomAudit 产出 JSON，`lean_axiom_gate.py` 风格门禁拒绝任何非 Core 公理与 admit；
   定理只允许引用同仓 Lean 模块，禁止把 C++ 行为包装成 `axiom` 充数。
2. **源码锚定 fail-closed**：所有从 bpftime 仓提取事实的脚本沿用 `l2_source_ctx.py` 模式——
   路径/SHA 不匹配即退出码 2，禁止静默回退；llvmbpf 锁定 SHA `550cf471081a` 写入配置，
   submodule 升级时强制重跑全量差分并人工审查 Spec 差异。
3. **证明对象与 switch 分支同构**：Lean opcode 模块、IR 配对、差分用例三者以同一份 opcode 枚举为索引生成，
   新增/删除指令（如 `compiler.cpp` default 分支报错的未支持 opcode）三处必须同 PR 变更，杜绝证明覆盖漂移。

---

## 5. 三阶段落地路线图（按 ROI 排序，每期都抓真 bug 或锁死真实红线）

### Phase 0 / MVP（约 4–6 周）：零新依赖、全本机可跑、先机检红线

| 交付件 | 锚定的真实代码 | 抓什么/锁什么 | CI 形态与成本 |
| --- | --- | --- | --- |
| Lean `Isa/Basic+Step+Alu/BitVecSem`：完整 ALU/JMP 可执行 spec 与 DIV/MOD/移位/零扩展定理（零 sorry） | `compiler.cpp:632-987`、`compiler_utils.cpp:5-134`、`ubpf_vm.c:896-1205` | 三引擎 ALU 语义漂移（第 2 节第 1 行） | core-only lake build，分钟级，进现有 GitHub Actions Linux/ARM runner |
| 差分骨架 v1：Lean Oracle ↔ llvmbpf ↔ uBPF，边界值指令集 | llvmbpf `vm.cpp:145-172` exec 入口、ubpf `ubpf_exec_ex` | 立即回归现存 `ubpf_x86_jit_unsafe_fetch_into_r0` 类问题 | 复用 `runtime/unit-test` 目标加一个差分二进制，<2 分钟 |
| Four Zeros 静态调用图门禁 v1（ELF+IR 双表示，豁免枚举代码化） | DECISIONS 四项豁免、agent.cpp、ringbuf_map.cpp、bpf_helper.cpp | #906 eventfd 类热路径 syscall 复发；`__cxa_atexit` 堆容器 | 独立 Python/LLVM 脚本 + Lean 豁免表，PR 必过，秒级~十秒级 |
| probe_read 页内窗口 `bv_decide` 定理（4096 offset 全枚举） | `bpf_helper.cpp:207-238,814-821` 与 #984 副本 | #984 类跨页/下溢回归 | Lean 反射编译期判定，零运行成本 |

MVP 结束标准：一条新 PR 若修改 ALU 翻译、热路径 syscall 集合或窗口算术，CI 必然红；所有门禁在 macOS 本机与 Linux CI 双绿。

### Phase 1（约 6–10 周）：并发协议与指令级翻译验证

| 交付件 | 技术 | 对应契约/缺陷 |
| --- | --- | --- |
| ringbuf TLA+ 三进程模型 + TLC 真 JVM 门禁（复用 live_tlc_gate 模式） | TLA+/PlusCal，N=3 起步 | 契约 C-2：NoTornRead/保序/wrap 活性/crash 安全（#906、饿死类） |
| herd7 litmus 套件（x86 TSO/aarch64/RISC-V） | herd7+LKMM，需新增工具安装 | ringbuf 三架构宏（ringbuf_map.cpp:36-99）与 llvmbpf Monotonic 原子（第 2 节第 2 行） |
| #990 空闲链/哈希表 GenMC 或 CDSChecker 模型 | C++ 内存模型无界交错 | ABA 免疫验证、find_slot 重试正确性 |
| IR 翻译验证 v1：ALU/跳转/LDDW 指令配对（先不接 Alive2，用自建符号解释器） | LLVM IR 提取（AOT 导出 `.ll`）+ Lean Spec | 契约 A 义务 2 的 70% 覆盖面 |
| robust mutex TLA+ 故障注入模型（holder SIGKILL 动作） | TLA+ | EOWNERDEAD/ENOTRECOVERABLE/trylock skip（robust_shm_mutex.hpp） |

前置安装：JDK+tla2tools.jar（POC 工具链脚本已就绪）、herd7、GenMC；均为开源单机工具，无需内核改动。

### Phase 2（约 10–16 周）：准入复合定理、FD 精化与内核联合 CI

| 交付件 | 技术 | 对应契约 |
| --- | --- | --- |
| tnum/区间抽象域 Lean soundness + 栈/map 区间准入引理 | Lean 归纳证明 | 契约 B 义务 1-3 |
| 四方差分常态化：接入 `BPF_PROG_TEST_RUN` Linux runner，内核成为常驻第四方 | 真实 Linux VM/容器 CI | 契约 A 义务 4，含 BPF v1-v4 全指令与原子竞争用例 |
| Alive2 正式接入替换自建符号解释器（z3/alive-tv 安装后） | SMT 翻译验证 | 契约 A 剩余指令（LDX/ST/ATOMIC） |
| FD/mmap 状态机 Lean 精化证明 + dup/close 序列模型检验 | Lean + TLA+ | 契约 D-1（syscall_context 全台账） |
| trap 信号安全下闭包扫描门禁 | 调用图扩展 | 契约 D-2、白名单（bpf_helper.cpp:1420-1435） |
| verifier 配置前置条件机检：STRICT 模式与 section 覆盖矩阵显式化 | 静态检查+Lean 策略 | 闭合 #699/#705 的“默认不安全”表述缺口 |

### 工作量与收益排序（为什么这个顺序）

1. **调用图门禁 + ALU BitVec 定理 ROI 最高**： Four Zeros 与 ALU 语义是反复出事且人工 review 无法穷尽的区域，
   机检成本极低（秒级/分钟级），Lean 位向量定理在 POC 已证可行，无研究风险。
2. **并发模型检验次之**：#990/#906/ringbuf 是真实高危并发缺陷密集区，但工具链引入与建模有一次性成本，
   放 Phase 1 可在 MVP 红线站稳后投入。
3. **准入复合定理最重、放最后**：抽象域 soundness 是学术上成熟但工程量最大的部分，
   且其价值依赖 verifier 真正默认开启——在 #699 缺口闭合前，定理前提不成立，先做会产出无法生效的证明。
4. 全程不要求修改 bpftime 生产代码即可落地 80% 交付件（只读分析+旁路 CI）；
   仅 AOT `.ll` 导出与测试钩子需要小范围构建脚本配合，符合 R081 最小 shim 改动原则。

---

## 6. 未决边界、信任假设与诚实限制

1. **Linux 内核本身不在 Lean 证明范围内**。本方案对内核的约束方式是差分共执行（`BPF_PROG_TEST_RUN`）+
   学术形式化结果背书（Serval/Agni/CertiJIT 等由 trae 侧调研覆盖）；若要求内核 `verifier.c`/JIT 的机器证明，
   是独立的多年期课题（Serval 级别），不应混入 bpftime 工程验证范围。
2. **LLVM 工具链被信任为 TCB**。翻译验证只覆盖“eBPF → LLVM IR”，LLVM IR → 本机码由 LLVM 后端保证；
   Alive2 类方法可进一步压缩该假设，但无法消除。uBPF JIT 同理，证明义务到机器码差分而非原生代码形式化。
3. **macOS 本机限制**：无 Linux 内核 bpf()、无 docker、无 herd7/alive-tv/z3/JDK 现成环境；
   Lean 与静态门禁在本机闭环，弱内存与内核差分必须在 Linux CI/runner 执行——这与 bpftime 现有
   x86/arm64 Linux CI 镜像布局一致，不引入新基础设施类别。
4. **PREVAIL pin 版本证据缺口**：本地仅有 ubpf external 下的 ebpf-verifier 副本，与 bpftime pin 的
   `fd85b8a6` 非同 commit；契约 B 引用的引擎结构（CRAB/splitdbm/interval）可信，但具体行号级结论
   需在签出 pin 版 submodule 后复核。
5. **verifier 默认 OFF/WARNING 是当前安全前提的硬缺口**。契约 B 全部定理显式以
   “STRICT + section 全覆盖 + helper 白名单生效”为前置；现状部署若不改变默认值，
   内存安全保证只能依赖 uBPF 运行时 bounds check 与 LLVM 后端的无防护事实——后者本身就是最高优先级风险，
   建议路线图之外同步推动 verifier 默认开启的工程决策。
6. **规模估算的不确定性**：Phase 0 工作量置信度高（POC 已有同构工程）；Phase 2 抽象域 soundness
   与 Alive2 接入含研究性调优，时间估计波动 ±50%，应按里程碑门禁（每个定理/门禁独立可验收）滚动修正，
   不设一次性大爆炸交付。
7. 本分析未修改 `repo/` 下任何文件，未执行任何 git 写操作；全部跨副本引用均标注了实际读取路径与 SHA 差异。
