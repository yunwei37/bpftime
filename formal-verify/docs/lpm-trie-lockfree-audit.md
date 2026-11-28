# LPM trie 无锁读/节点池并发审计（核心面 1）

- 日期：2026-11-28（第一百三十时段）
- 对象：`runtime/src/bpf_map/userspace/lpm_trie_map.{hpp,cpp}`（上游 origin/master，产品文件未被现有 PR 触碰，无查重冲突）
- 方法：静态状态机分析 + 内存序核验（未引入 mock，R099）

## 1. 结论：核心无锁并发设计成立（负结论，有据）

逐项核验头注释声明的不变量，代码均落实：

| 不变量 | 代码依据 | 判定 |
| --- | --- | --- |
| 无锁读遍历有界、不跑飞 | `elem_lookup` 循环条件 `idx < _pool_size && depth <= _max_prefixlen`（lpm_trie_map.cpp:179），回收节点脏指针也被双重边界截断 | 成立 |
| 单次存储发布 | 节点完全构建后才 `store(slot, top)`（:289，release），读者 acquire 加载子指针（`load()` :31）保证 data/value 写入 happens-before | 成立 |
| 回收环容量不溢出 | 池 2*max_entries 节点，二叉 trie 同时在树节点 ≤2L-1 < pool_size；环物理槽 = pool_size，数值 diff（非取模）区分空/满，最多恰好放满不覆盖 | 成立 |
| 回收期间值指针仍有效 | lookup 先快照 `_ring_tail`（acquire），走查后 acquire fence 再查 `_ring_head > tail`；未越过则被释放节点内容未被改写，越过则丢弃重试 | 成立 |
| 重试有界、不死等 | `LOOKUP_ATTEMPTS=8`，耗尽后 `shm_trylock_skips++` 返回 nullptr（trylock 式跳过），无自旋/阻塞 | 成立 |
| 写者崩溃不毒化树 | 写串行于 `_write_lock`；每步单计数单存储，崩溃至多泄漏在链/释放的两个节点、`n_entries` 偏高，树结构保持良构（头注释 :40-43） | 成立 |
| release/acquire 内存序 | `alloc_node` head 移动后 release fence 再重写（:135），与 lookup acquire fence 配对；子指针 release 存/acquire 取 | 成立 |

未发现 use-after-free、ABA 破坏、环溢出或无界等待等可复现内存安全/活性缺陷。

## 2. 唯一观察：重试耗尽路径未设置 errno（轻微契约不一致，未开 PR）

### 现象
`elem_lookup` 有两条 nullptr 返回路径，errno 处理不一致：

- 真未命中（:199-201）：`errno = ENOENT; return nullptr;`
- 8 次重试全被回收污染（:208-211）：仅 `shm_trylock_skips++` 后 `return nullptr`，**未写 errno**，保留调用前的旧值（可能为 0=success 或其他无关错误码）。

### 影响与定级
- BPF helper 消费者（`bpf_map_lookup_elem_helper` 返回指针，程序只判空）不读 errno，不受影响；
- 用户态 syscall 路径（经 `bpf_map_handler`，`BPF_MAP_TYPE_LPM_TRIE` 可达）若检查 errno，会把"写竞争下的临时跳过"误判为 ENOENT 缺失，或在 errno 残留 0 时看到"NULL 但 errno=success"的矛盾状态；
- 非内存安全问题；正常并发下现有测试 `test_lpm_trie_lockfree.cpp:141` 断言 skip 计数为 0，触发需单次走查期间连续 8 次环回绕，属罕见高压场景，**目前未做确定性复现**（R084：未复现不开 PR）。

### 建议修复（草案，一行；待能确定性复现并补测试后再评估开 PR）
在重试耗尽返回前设置可区分的"临时不可用"错误码，与真缺失 ENOENT 区分：

```cpp
	// Freed nodes kept being recycled under the walk: skip like a
	// contended trylock.
	shm_trylock_skips.fetch_add(1, std::memory_order_relaxed);
	errno = EBUSY;  // distinguish contention-skip from ENOENT miss
	return nullptr;
```

采用 EBUSY（或 EAGAIN）而非 ENOENT，使调用方能区分"键不存在"与"竞争临时失败可重试"。是否值得独立 PR 取决于是否能构造稳定复现；当前仅落盘，不推送、不制造投机补丁（R060/R090）。

## 3. 与既有形式化资产的关系
本模块的纯函数选槽/回收环数学结构与已建 `ShmLease.lean`（#1028 槽租约无界模型）同构；本次审计补齐其并发生命周期（锁序、发布、回收护栏）的人工状态机核验，未发现需要新建 Lean 模块的新不变量缺口。
