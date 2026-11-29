# 跨空间 PERCPU_ARRAY 查找缓冲欠分配（SHM 堆溢出）——真实缺陷，已被上游 #1028 修复（回归锚点）

- 日期：2026-11-28（第一百三十九时段）
- 缺陷组件：`runtime/src/bpf_map/shared/percpu_array_map_kernel_user.cpp`（内核共享 PERCPU_ARRAY 的用户态代理）
- 本地固定 SHA：`4daf85e`（含脆弱代码）；上游修复：commit `47f111b` = PR **#1028**（在当前 drift=3 内）
- 处置：**不开新 PR**（R083/R084/R096，已修复问题严禁重复贡献）；本文作为独立复推成功的回归证据与方法论验证

## 1. 根因（两个独立的欠分配维度）

本地旧代码：
```cpp
// 构造函数
ncpu = sysconf(_SC_NPROCESSORS_ONLN);          // 在线 CPU 数
// init_map_fd()
value_data.resize(_value_size * ncpu);         // 原始 value_size，未 8 字节对齐
// elem_lookup()
bpf_map_lookup_elem(kernel_map_fd, key, value_data.data());  // 内核回填
```

内核 `bpf_map_lookup_elem` 对 PERCPU  map 向用户态回填的字节数由内核契约决定（`kernel/bpf/arraymap.c`）：
- 步长：`:93 elem_size = round_up(attr->value_size, 8)`；注释 `:453-458` 明确"用户态须提供 round_up(value_size,8) 字节"；
- CPU 维：`:469 for_each_possible_cpu`、`:764 buf_size = elem_size * num_possible_cpus()`，即按 **possible（可能）CPU 数**，不是 online（在线）数。

故内核实际写入 `round_up(value_size,8) × num_possible_cpus()` 字节，而 bpftime 只分配 `value_size × online` 字节。以下任一条件即欠分配，`copy_to_user` 越过 boost interprocess `value_data` 向量容量，破坏相邻共享内存段（跨进程影响）：

- 维度 A（CPU 数）：容器/cpuset/CPU 热插拔/虚机场景 `possible > online`（libbpf 专门区分 `libbpf_num_possible_cpus()` 读 `/sys/devices/system/cpu/possible`，与 sysconf online 不同）；
- 维度 B（步长）：`value_size` 非 8 倍数时，每 CPU 槽内核按 round_up 步长写，总量超出。

## 2. 上游修复（与本审计独立推断逐字吻合）

PR #1028 commit 47f111b 同时修两个维度：
```cpp
// init_map_fd() —— 维度 B
// The kernel writes each possible CPU's value rounded up to 8 bytes.
value_data.resize(((_value_size + 7U) & ~7U) * ncpu);
// 构造函数 —— 维度 A
// The kernel writes a value for every possible CPU, which libbpf reads
// from /sys/devices/system/cpu/possible; sysconf may count fewer.
const int n = libbpf_num_possible_cpus();
ncpu = n > 0 ? n : bpftime_possible_cpus();
```
修复原语 `libbpf_num_possible_cpus()` 在仓内 vendored libbpf 已存在（`third_party/bpftool/libbpf/src/libbpf.c` 多处使用），并带 `bpftime_possible_cpus()` 兜底。

## 3. 为何无未修复孪生项（已排除）

- `shared/` 下唯一的内核代理 percpu map 就是本文件；不存在 kernel-user per-cpu hash。纯用户态 `per_cpu_array_map_impl`/`per_cpu_hash_map` 用 `sysconf(ONLN)` 但**自有内存、按当前 online CPU 自索引**（`ensure_on_current_cpu`），不经内核 percpu uapi 回填，online 口径内部自洽，无此缺陷；现有 test_per_cpu_array/per_cpu_hash 覆盖的正是这条安全路径。
- `perf_event_array_kernel_user` 无 percpu 尺寸内核回填缓冲（仅 prog load 的 fd_array/func_info），不涉此模式。
- `map_handler.cpp:172 get_userspace_value_size()` 的 online 倍数服务于用户态自索引 map，非内核 uapi 缓冲，安全。

## 4. 价值与后续

- 本审计在**未预知 #1028 的前提下**，仅从内核 arraymap.c 契约 + 本地代理代码独立推出两个欠分配维度，与维护者修复完全一致——验证了"内核契约对照 + 跨空间代理缓冲核算"静态方法学能命中真实内存安全缺陷。
- 本地固定 SHA `4daf85e` 在 rebase 到含 47f111b 的上游前仍带此缺陷；这属于已跟踪的 drift=3，不另开工作项。
- 防回归建议（仅记录，不单独开 PR，避免与在途漂移冲突）：未来为该代理补一条 possible>online 或非 8 对齐 value_size 的查找测试，断言不越界。
