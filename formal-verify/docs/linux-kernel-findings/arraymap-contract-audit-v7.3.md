# Linux 内核 arraymap 切片契约审计（bpf-next 切片审计轮次 1，文件 1/2）

- 日期：2026-11-29
- 对象：torvalds/linux 发布标签 `v7.3`（commit `c03c1a14507dfaf8b856c2608f9ac216021fc222`）
  - `kernel/bpf/arraymap.c`（1521 行，整文件逐行覆盖）
  - 交叉引用：`kernel/bpf/syscall.c`（flag 校验与分配器路径）、`include/linux/bpf.h`（`bpf_map_check_op_flags`）
- 来源完整性：通过 kernel.org plain 接口取源后，用 v7.3 标签的浅克隆 sparse checkout 做 `git hash-object` 比对，blob SHA `0ce26b538075e115979e75859e54a333986ae882` 与标签内 `v7.3:kernel/bpf/arraymap.c` 完全一致（字节级）；`include/linux/bpf.h` blob `0ecb9418dfbd6675fb3a9117fb5295999b19b484` 同样一致。
- 方法：整数溢出/边界推演、JIT 指令序列跳转偏移手工核验、RCU/refcount 锁序核对、失败路径泄漏排查；纯静态、无 mock、未编译内核
- 范围边界：仅 arraymap.c 全文件 + 其 syscall 层入口校验；helpers.c、verifier 及其他 map 类型不在本切片。结论限 v7.3 快照。

## 1. 分配路径整数运算与溢出防护（未发现缺陷）

- `array_map_alloc_check`（:53-82）拒绝 `max_entries==0`、`value_size==0`、非法 flag，并对 `value_size > INT_MAX` 给 `-E2BIG`，保证后续 `round_up(value_size, 8)` 不溢出。
- `array_map_alloc`（:84-159）全部尺寸运算在 u64 空间：`mask64 = fls_long(max_entries - 1)` 因 max_entries≥1 无下溢；32 位架构上 `1ULL << fls_long(...)` 手工规避了 `1U << 32` UB（注释 :97-100 明确）。
- 非 speculation-bypass 路径把 max_entries 向上取整为 2 的幂，取整回绕为 0 时以 `max_entries < attr->max_entries` 检出并返回 `-E2BIG`（:112-113）。
- `array_size` 各分支均显式 `(u64)` 转型，u32×u32 乘积上界约 2^63，u64 不溢出；percpu 分配失败时 `bpf_array_alloc_percpu` 内部先 `bpf_array_free_percpu` 回滚已取 per-cpu 容器，外层再 `bpf_map_area_free(array)`（:153-156），无半初始化泄漏。

## 2. 查找边界与 JIT gen_lookup 偏移（未发现缺陷）

- C 路径 `array_map_lookup_elem`（:167-176）：先 `index >= max_entries` 拒绝，再 `index & index_mask`。bypass_spec_v1 模式下分配不向上取整，但 index 已被上界检查夹住（index ≤ max_entries-1 ≤ index_mask），掩码后等于原值，不存在越界。
- JIT 内联 `array_map_gen_lookup`（:218-248）逐条核验跳转：非 bypass 9 条指令中 JGE 偏移 +4 落到 `MOV 0`（返回 NULL），尾部 `JA +1` 跳过 MOV；bypass 路径 JGE +3 同目标。`percpu_array_map_gen_lookup`（:294-323）10 条指令同法核验，JGE +6/+5 目标正确。
- `percpu_array_map_lookup_percpu_elem`（:325-337）额外校验 `cpu >= nr_cpu_ids`；syscall 侧 `BPF_F_CPU` 的 cpu 号在 `bpf_map_check_op_flags`（include/linux/bpf.h:4251）以 `cpu >= nr_cpu_ids || !cpu_possible(cpu)` 返回 `-ERANGE`，arraymap 内不再重复检查是分层设计而非缺漏。该函数无 EXPORT_SYMBOL，全仓仅 syscall.c:275/:322 两个调用点，均过 flag 校验，不存在绕过入口。

## 3. 更新/删除/迭代语义（未发现缺陷）

- `array_map_update_elem`（:392-429）：未知 flag `-EINVAL`、越界 `-E2BIG`、BPF_NOEXIST `-EEXIST`、BPF_F_LOCK 无 spinlock 字段 `-EINVAL`，与内核 UAPI 契约一致；`bpf_percpu_array_update` 的 `(u32)map_flags > BPF_F_ALL_CPUS` 配合高位 flag 截断，仅放行 BPF_ANY 低位语义。
- delete 恒 `-EINVAL`（:482-485），get_next_key（:374-389）空 key/越界 key 返回 0、末元素 `-ENOENT`，无整数回绕（index+1 仅在 index ≤ max_entries-2 时到达）。
- 迭代器 `bpf_iter_init_array_map`（:754-779）额外 `bpf_map_inc_with_uref` 防止 uref 提前释放导致的 UAF，fini 对称 put；percpu 临时缓冲 kmalloc 失败时在 inc 之前返回 `-ENOMEM`，无泄漏。
- `bpf_for_each_array_elem`（:803-834）`cant_migrate()` 保证 `this_cpu_ptr` 安全；循环上界 `i < max_entries`，percpu 取 `pptrs[i]` 无掩码但 i 始终在分配槽位数内。

## 4. mmap/fault 边界（未发现缺陷）

- `array_map_mmap`（:609-630）以 u64 运算校验 `vm_pgoff*PAGE_SIZE + VMA 长度 ≤ PAGE_ALIGN(max_entries * elem_size)`，与分配布局（:123-125）逐字节对应。
- `array_map_mmap_fault`（:632-648）的 `vmf->pgoff` 已被 mmap 时的整 VMA 范围夹住，`vmalloc_to_page` 不可能落到分配外；失败返回 `VM_FAULT_SIGBUS`。
- 释放对称性：mmapable 分配返回页对齐基址，`array_map_vmalloc_addr` 以 `round_down(array, PAGE_SIZE)` 还原同一基址（`PAGE_ALIGN(sizeof) - offsetof(value) < PAGE_SIZE` 保证），free 路径（:531-534）与分配一一配对。

## 5. fd 数组（prog/perf/cgroup/map_in_map）refcount 与 RCU（未发现缺陷）

- 更新/删除统一 `xchg` 换槽后对 old_ptr 调 `map_fd_put_ptr`（:979-987/:1002-1010），读者在 rcu 临界区内只可能看到旧或新指针；prog 指针释放经 RCU/tasks-trace 宽限，`prog_array_member_cnt` 在 `ext_mutex` 内成对增减（:1037-1041/:1059-1061）。
- `prog_array_map_clear` 通过 `bpf_map_inc` + workqueue 延迟清空（:1225-1231），map_free 等清空空并 put 后才到 `fd_array_map_free` 的 `BUG_ON(ptrs[i] != NULL)` 不变量；PRESERVE_ELEMS 的 perf 数组在 free 前显式 clear（:1378-1379）。
- poke 路径全部在 `poke_mutex` 内，`poke_run` 带 `WARN_ON_ONCE(!mutex_is_locked)` 自检；注释 :1185-1203 明确只访问稳定 aux、规避 prog 指针 UAF。
- `perf_event_fd_array_release` 在 rcu_read_lock 内调用删除路径，但 perf ops 不实现 `map_poke_run`，走无 mutex 的 xchg 分支，不存在 RCU 读侧睡眠。
- `bpf_event_entry_gen` 失败与 `perf_event_read_local` 不支持路径均 `fput` 后返回，成功路径的 file 引用由 RCU 回调 `__bpf_event_entry_free` 释放，无引用泄漏。

## 6. 与 bpftime 用户态实现的契约对照

| 机制 | 内核 v7.3 | bpftime（本仓 worktree 快照） | 一致性 |
|---|---|---|---|
| 越界 lookup | 返回 NULL | `errno=ENOENT` + nullptr（array_map.cpp:31-34） | 语义一致 |
| 越界 update | `-E2BIG` | `-E2BIG`（array_map.cpp:49-52） | 一致 |
| BPF_NOEXIST | `-EEXIST` | `-EEXIST`（:44-47） | 一致 |
| delete | 恒 `-EINVAL` | 恒 `-EINVAL`（:58-64） | 一致 |
| get_next_key | 空 key→0，末元素 ENOENT | 同（:66-82） | 一致 |
| 索引运算 | u64 提升 + index_mask | `size_t` 提升，无掩码（无投机面） | 用户态无 Spectre-v1 旁路，等价 |
| 同槽并发 | 无锁（除 BPF_F_LOCK），允许撕裂 | `should_lock=false`，last-writer-wins | 契约一致 |
| percpu cpu 号 | syscall 层 `-ERANGE` 硬校验 | `ensure_on_current_cpu` 只取当前 cpu，无外部 cpu 入参 | 攻击面更小 |

bpftime 侧构造尺寸 `size_t(value_size) * max_entries`（array_map.cpp:22-23）在 64 位 size_t 下不回绕；共享内存分配失败由 allocator 抛异常，属宿主安全 invariant 1 的既有处置范围，与本切片无新增关系。

## 结论

v7.3 `arraymap.c` 全文件 1521 行未发现可复现缺陷：分配溢出防护、查找/JIT 边界、mmap 故障边界、fd 数组 RCU/refcount 与 poke 锁序均闭环，失败路径无泄漏。**本文件无补丁可起草**。bpftime 用户态 array/percpu-array 在 errno、边界与生命周期语义上与内核契约一致，未发现偏差。深度确认仍需全仓编译 + KASAN/lockdep 内核态运行，超出本静态切片范围。
