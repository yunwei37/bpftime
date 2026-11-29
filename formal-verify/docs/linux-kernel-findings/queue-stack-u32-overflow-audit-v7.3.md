# Linux 内核 queue/stack map u32 溢出审计（bpf-next 切片审计轮次 1，文件 2/2，含真实发现）

- 日期：2026-11-29
- 对象：torvalds/linux 发布标签 `v7.3`（commit `c03c1a14507dfaf8b856c2608f9ac216021fc222`）
  - `kernel/bpf/queue_stack_maps.c`（291 行，整文件逐行覆盖）
  - 交叉引用：`kernel/bpf/syscall.c:372-412`（`bpf_map_area_alloc` 分配语义）
- 来源完整性：v7.3 浅克隆 sparse checkout，`git hash-object` = blob `6e8b18c32a106a68ed4f9578570bc07ed1fce52d`，与 `v7.3:kernel/bpf/queue_stack_maps.c` 一致。master 副本经 kernel.org plain 接口独立拉取比对。
- 方法：环形缓冲不变量推演 + C 整数提升规则核验；纯静态、无 mock、未编译内核
- 范围边界：仅 queue/stack 两 map 类型；rqspinlock 本身已有既往轮次审计（results/linux-kernel-findings/kernel-rqspinlock-bounded-wait-audit.md），本切片只引用不重复。

## 1. 环形缓冲正常机制核验（无缺陷部分）

- 容量模型 `size = max_entries + 1`（:71），空判 `head == tail`（:33）、满判 `(head+1) % size == tail`（:36-44），保留一个空槽区分空/满，标准无符号环形实现。
- stack 出栈 `index = head - 1`（:145）依赖 u32 下绕，随即 `index >= size` 回正为 `size-1`（:146-147），head==0 路径已核验正确。
- 所有 push/pop/peek 在 `raw_res_spin_lock_irqsave` 内，争用失败直接 `-EBUSY` 且不触碰解锁（:102-105/:202-203），flag 校验 `BPF_NOEXIST` 或 `>BPF_EXIST` 一律 `-EINVAL`（:199-200）。
- 满队列 BPF_EXIST 替换先推进 tail 丢最旧元素再写 head（:205-219），环形不变量保持。

## 2. 真实发现：两处 u32 算术缺陷（v7.3 存在，master 已修）

### 2.1 `qs->size` u32 截断（max_entries == U32_MAX）

`queue_stack_map_alloc`（:65-85）：

```c
u64 size, queue_size;
size = (u64) attr->max_entries + 1;              // U32_MAX → 0x1_0000_0000
queue_size = sizeof(*qs) + size * attr->value_size;
qs = bpf_map_area_alloc(queue_size, numa_node);  // 按 ≥4GiB 真实尺寸分配
...
qs->size = size;                                  // u32 字段，截断为 0
```

`size` 在 u64 中正确，但存入 u32 `qs->size` 时截断为 0。此后：
- `is_full`：`head+1=1 ≥ size(0)` 回绕为 0，`0 == tail(0)` 恒真 → map 恒满；
- 普通 push 恒 `-E2BIG`；BPF_EXIST push 的 tail/head 自增全部立即回 0，永远只覆写 `elements[0]`；
- pop/peek 因 `head == tail` 恒 `-ENOENT`。

### 2.2 环形索引 u32 乘法回绕（max_entries × value_size 接近/超过 2^32）

三处元素寻址（:113/:149/:215）形如：

```c
ptr = &qs->elements[qs->tail * qs->map.value_size];
```

两个操作数均为 u32，按 C 规则乘积以 unsigned int（32 位）模 2^32 回绕后才作为下标。当 `tail * value_size > U32_MAX` 时，下标回绕到分配区内的错误偏移，造成**同 map 内数据错位损坏**，而非越界访问——分配尺寸本身在 u64 下正确且 ≥4GiB，回绕后的偏移仍落在该分配内。

### 2.3 触发条件与严重性（如实定级）

- 触发需 `CAP_BPF`/`CAP_SYS_ADMIN`（bpf 系统调用门禁），非无特权触发；
- `bpf_map_area_alloc` 对 >PAGE_SIZE 尺寸走 `__vmalloc_node_range` 且带 `__GFP_ZERO`（syscall.c:384-406），页即时分配，≥4GiB 申请在内存不足时返回 NULL → map 创建即 `-ENOMEM`，只有大内存主机才能实际到达缺陷状态；
- 影响限于调用者**自己的 map**：2.1 为功能永久不可用 + 大内存占用，2.2 为自有 map 内数据错位；均无跨对象破坏、无 OOB、无提权路径。
- 定级：低危健壮性/整数硬化问题，不是内存安全漏洞。

### 2.4 上游 master 已存在修复（独立再发现与上游一致）

master 相对 v7.3 对本文件仅一处实质改动，位于 `queue_stack_map_alloc_check` 末尾：

```c
+	if (attr->max_entries >= U32_MAX / attr->value_size)
+		return -E2BIG;
```

该守卫保证 `max_entries * value_size < U32_MAX`，同时关闭 2.1（U32_MAX 入参被拒）与 2.2（乘积不可能达到 32 位回绕阈值）。本审计在未参考该提交的情况下独立推出同一缺陷域，修复形态与上游一致，反向验证分析成立。修复提交的 SHA 核验受本网对 cgit/lore/GitHub API 的访问限制影响，状态与回填记录见 `lkml-drafts/README.md`（FIXED-UPSTREAM）。

## 3. bpftime 对照：同类缺陷免疫

bpftime 用户态 queue/stack（runtime/src/bpf_map/userspace/queue.cpp、stack.cpp）：

- 容量与下标全部走 `size_t`（64 位）：`data.resize(size_t(max_entries) * _value_size)`（queue.cpp:26）、寻址 `data.data() + size_t(tail) * _value_size`（:163/:188），不存在 32 位截断/回绕；
- queue 用独立 `count`（size_t）判空满（:37-45）、模 `_max_entries` 推进（:47-50），不依赖 max+1 槽位与 u32 size 字段；
- stack 直接用字节向量的 insert/erase（stack.cpp:141/:152/:177），偏移 `(get_current_size() - 1) * _value_size` 为 size_t 运算；
- 构造期拒绝 value_size/max_entries 为 0（queue.cpp:18-24、stack.cpp:17-23）。

结论：bpftime 用户态实现对本发现的两个 u32 缺陷机制结构性免疫，无需跟随修复。

## 4. 处置

- 内核侧：master 已修复，v7.3 及更早稳定版仍带缺陷。面向 stable 的回填草稿已按 R047 仅落盘于 `docs/linux-kernel-findings/lkml-drafts/0001-bpf-queue-stack-reject-u32-overflow-sizes.patch`，**未经用户当次批准严禁外发 LKML**；
- bpftime 侧：无改动需求；
- 门禁影响：本切片为文档交付，不改动 formal-verify 模型与脚本，12 阶段门禁保持全绿（证据见 claim evidence）。
