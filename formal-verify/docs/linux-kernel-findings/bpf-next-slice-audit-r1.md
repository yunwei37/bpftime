# bpf-next 内核切片审计轮次 1（索引与发现清单）

- 日期：2026-11-29
- 编队工作项：FA-010（A 侧，worker fv-tree-a4）
- 基线标签：torvalds/linux `v7.3`，commit `c03c1a14507dfaf8b856c2608f9ac216021fc222`
- 取证方式：kernel.org plain 取源 + v7.3 浅克隆 sparse checkout，`git hash-object` 与标签 blob 逐字节比对（各文件 blob SHA 见分文档）
- 方法：纯静态契约/整数/锁序推演，无 mock，未编译内核；结论限 v7.3 快照，master 差异单独标注

## 切片范围（整文件逐行覆盖）

| 文件 | 行数 | 分文档 | 结论 |
|---|---|---|---|
| `kernel/bpf/arraymap.c` | 1521 | `arraymap-contract-audit-v7.3.md` | 未发现缺陷，无补丁 |
| `kernel/bpf/queue_stack_maps.c` | 291 | `queue-stack-u32-overflow-audit-v7.3.md` | 发现 1 组 u32 算术缺陷（2 个机制），master 已修 |

交叉引用（非整文件覆盖，仅沿调用链取证）：`kernel/bpf/syscall.c`（flag 校验、`bpf_map_area_alloc`）、`include/linux/bpf.h`（`bpf_map_check_op_flags`）。

## 发现清单

| # | 位置 | 机制 | 触发权能 | 影响 | 上游状态 | bpftime |
|---|---|---|---|---|---|---|
| F1 | queue_stack_maps.c:80 `qs->size = size` | u32 截断为 0，map 恒满 | CAP_BPF + ≥4GiB vmalloc | 自有 map 功能失效 | master 已加守卫修复 | size_t/count 设计，免疫 |
| F2 | queue_stack_maps.c:113/:149/:215 元素寻址 | u32×u32 乘法模 2^32 回绕 | 同上 | 自有 map 内数据错位 | 同一守卫同时关闭 | size_t 运算，免疫 |

严重性如实定级：低危健壮性/整数硬化，无 OOB、无跨对象破坏、无提权。

## 草稿（R047：仅落盘，未外发）

- `lkml-drafts/0001-bpf-reject-queue-stack-map-sizes-overflowing-u32-ari.patch`
- 干净 v7.3 上 `git apply --check` 实测通过；外发前置条件见 `lkml-drafts/README.md`。

## 与既往轮次的边界

hashtab、ringbuf（内存序与 drain）、LPM trie、map_in_map refcount、rqspinlock、uprobe 生命周期已在既往轮次覆盖，本轮不重复；arraymap 与 queue/stack 为新增整文件切片。
