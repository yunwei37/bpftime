# hash map 迭代器并发失效契约审计（FA-002）

- 日期：2026-11-29
- 对象：
  - 默认产品路径 `runtime/src/bpf_map/userspace/fix_hash_map.{hpp,cpp}` + `runtime/src/bpf_map/bpftime_hash_map.hpp`（固定三态开放寻址表，未定义 `BPFTIME_USE_VAR_HASH_MAP` 时编译选中）
  - 可选后端 `runtime/src/bpf_map/userspace/var_hash_map.{hpp,cpp}`（boost unordered_map，编译开关启用）
  - 锁调度点 `runtime/src/handler/map_handler.cpp`
- 方法：源码状态机核验 + 新增可执行 CBMC 三对照门禁（`cbmc/hash_iterator_contract.c`、`cbmc/run_hash_iterator_cbmc.sh`），无 mock（R099）
- 关联：FA-001 已覆盖 array map 的同类值指针生命期窗口；本项聚焦哈希表迭代器与增删交错

## 1. 结论

1. **单次 `get_next_key` 调用内内存安全成立**：两个后端 `should_lock=true`，扫描全程持 `map_lock`；固定表桶数组构造期一次定长、无 rehash、无释放，迭代器只产出拷贝出的键字节，不产出桶指针。
2. **跨调用迭代语义与内核同级（best-effort，无快照）**：并发增删导致的跳过/重启/重复访问均为允许结果，未命中锚键从头重启的行为与内核 htab 一致；不存在越界扫描或跑飞。
3. **发现一个真实语义缝隙（不补丁，挂 FA-011）**：BPF helper 返回的值槽裸指针在锁外被程序解引用，并发 `delete` 可使该指针悬垂——可选 var 后端 `erase` 立即向 SHM 分配器归还节点，固定后端则在同槽后续插入时覆盖。内核靠独立节点 + RCU 宽限避免此窗口。触发需要并发探针线程对同键 lookup/delete 主动交错，默认工作流不可达；修复属设计变更，需先做确定性压力复现（R084/R090）。

## 2. 锁与容器结构

| 维度 | 固定后端（默认） | var 后端（可选） |
| --- | --- | --- |
| 外部锁 | `should_lock=true`（fix_hash_map.hpp:30），handler 调度对 lookup/update/delete/get_next_key 全部套 `bpftime_lock_guard(map_lock)`（map_handler.cpp:119-125、317-322、507-521、678-700） | 同（var_hash_map.hpp:40） |
| 容器 | 自持三态桶数组 `data_buffer`，构造函数 `resize` 一次（bpftime_hash_map.hpp:89-91），之后无 resize/rehash | `boost::unordered_map`，rehash 只可能发生在锁内单次 insert 中，迭代器不跨调用保留 |
| 删除语义 | 置 `BUCKET_DELETED` 墓碑，`_count--`，不移动任何其他元素（:215-234） | `erase(itr)`，节点归还 SHM 分配器（var_hash_map.cpp:108） |
| 容量 | `_max_element_count`=原始桶数，满 → false → 上层 E2BIG（fix_hash_map.cpp:62-67） | `size()==max_entries` 且新增 → E2BIG（var_hash_map.cpp:88-91） |

固定表的三态机（EMPTY/FILLED/DELETED，bpftime_hash_map.hpp:54-56）是开放寻址正确性的关键：删除只打墓碑，探测链不会被截断；插入时优先复用链上首个墓碑槽（:176-188、202-209）。

## 3. 迭代器状态机（与内核 v6.12 对照）

固定后端 `map_get_next_key`（fix_hash_map.cpp:102-139）：

| 情形 | 行为 | 内核 htab | 一致性 |
| --- | --- | --- | --- |
| `key==NULL` 或空表 | 从桶 0 线性扫首个 FILLED；无则 -1/ENOENT（:109-120） | 返回首键/ENOENT | 一致 |
| 锚键未命中 | 递归以 NULL 重启（:123-126） | 未命中锚同样回首键 | 一致 |
| 锚键命中 | `get_index_of_value` 定位后从 index+1 扫首个 FILLED（:128-135） | 后继键 | 一致 |
| 锚为最后元素 | -1/ENOENT（:137-138） | ENOENT | 一致 |
| `next_key==NULL` | -1/EINVAL（:105-108） | EFAULT/EINVAL 类 | 一致 |

var 后端同构（var_hash_map.cpp:131-167）：未命中锚 → 递归首键；末元素 → ENOENT。

防御点核验：`get_index_of_value` 对越界/空指针返回 `(size_t)-1`（bpftime_hash_map.hpp:132-140），调用方 `index+1` 回绕到 0，效果等同重启扫描，不会越界；该路径实际不可达——值指针来自同一把锁内的 `elem_lookup`，必然落在缓冲区内。

## 4. 跨调用并发失效契约（锁在两次 syscall/helper 之间释放）

| 交错 | 后果 | 安全判定 |
| --- | --- | --- |
| 已扫描区插入新键 | 本轮跳过该键 | 允许（内核同样无快照保证） |
| 未扫描键被删 | 自然不访问；墓碑被 `is_empty` 跳过（bpftime_hash_map.hpp:99-102） | 安全 |
| 锚键被删 | 下次调用 lookup 失败 → 重启首键，可能重复访问前缀元素 | 安全，无 OOB/崩溃 |
| 锚键同槽被删后新键插入复用 | 重启或按新内容扫描，输出仅反映调用瞬间状态 | 安全 |
| 表清空后继续迭代 | 全桶非 FILLED → ENOENT | 安全 |

迭代器跨调用只传递调用方缓冲区里的键字节（`memcpy` 出参，fix_hash_map.cpp:115、133），从不携带桶内指针，因此容器侧不存在跨调用悬垂迭代器；所有索引访问都被 `[0,_num_buckets)` 循环界截断。CBMC 门禁对上述每一类返回都断言“在界且返回瞬间为 FILLED”。

## 5. 真实语义缝隙：值槽指针无 RCU 保护（挂 FA-011，不本项补丁）

### 交错序列

1. 线程 A 探针执行 `bpf_map_lookup_elem(k)`：锁内查到槽位，helper 返回值槽裸指针，**锁在 helper 返回时释放**；
2. 线程 B 探针执行 `bpf_map_delete_elem(k)`：取锁，var 后端 `erase` 把节点归还 SHM 分配器（固定后端置墓碑，随后同键/他键插入可复用该槽并覆写 value 字节）；
3. 线程 A 解引用第 1 步的指针：var 后端可能读到已被再分配的内存（UAF），固定后端可能读到撕裂/新值。

### 与内核的差异

内核 `BPF_MAP_TYPE_HASH` 元素是独立分配节点，lookup 处于 `rcu_read_lock` 区间，delete 只经 call_rcu 延迟回收，在跑读者始终看到一致旧节点。bpftime 两后端都没有 RCU/epoch 机制：固定后端是定长内联槽就地覆写，var 后端是立即归还。array map（FA-001 文档第 4.2 节）存在同构窗口，但哈希表 var 后端的“立即归还分配器”使可达性更强。

### 定级与处置

- 触发要件：两个并发执行线程、对同一键的 lookup/delete 在 helper 调用之间精确交错；单线程 attach 与“只读不删”的常见工作流不可达。
- 代码库已有同类缓解先例：map-in-map 的 inner fd 在锁内拷贝到 thread_local 快照后才放行调用方（map_handler.cpp:61-64、238-259），注释明确为规避“hash node freed by a concurrent delete”。把该锁内拷贝模式泛化到普通哈希值路径，或引入 epoch/seqlock 机制，是可行方向，但属于 map 热路径设计变更（触及 R085 零主动 syscall 与性能契约），**本项只登记，不提交投机补丁**；转 FA-011 时先构造确定性多线程压力复现，再谈最小修复与 A/B 基准。

## 6. 其他观察（均不本项改动）

- `elem_update` 的“预查存在性 + upsert”是两段调用（fix_hash_map.cpp:51-62；var_hash_map.cpp:77-92），但整段在同一把 `map_lock` 内，复合操作原子，不存在 TOCTOU。
- flags 校验后端间不一致：两个哈希后端用严格等式 `flags == BPF_ANY/EXIST/NOEXIST`（fix_hash_map.cpp:16-19），拒绝高位自定义位；array 后端的 `check_update_flags` 放行高 32 位（FA-001 文档 3.1 已登记）。当前无生产调用方依赖差异，登记不动。
- `lookup_and_delete` 先 `memcpy` 出值再删（fix_hash_map.cpp:87-98；var_hash_map.cpp:121-129），锁内完成，注释声明的“调用方不会拿到已释放存储”在单次调用内成立；跨调用的指针缝隙仍适用第 5 节。

## 7. 可执行门禁证据与反例搜索覆盖

新增 `cbmc/hash_iterator_contract.c`（N=6 桶、bounded、无动态分配）与 `run_hash_iterator_cbmc.sh`，接入 `tools/verify_all.sh`。FIXED 变体 11 条断言全部 SUCCESSFUL，覆盖：

1. 定向探测链：K1 占槽 0、同哈希 K2 线性探测到槽 1，删除 K1 后 K2 仍可达且槽内键值完整（墓碑必要性）；
2. 非确定三态表上首键/后继迭代器：返回值要么 ENOENT、要么在界且返回瞬间为 FILLED；
3. 未命中锚重启等价于 NULL 首键；
4. ENOENT 与“表无 FILLED 槽”严格互为充要。

变异负门（实测均红）：

| 变体 | 注入缺陷 | 实测被拦截的断言 |
| --- | --- | --- |
| BUGGY | 删除置 EMPTY、取消墓碑 | “K2 在 K1 删除后仍可达”失败，给出探测链截断的具体反例 |
| ABLATED | 迭代器取消 FILLED 复检、墓碑槽可被返回 | 首键 FILLED 性、后继 FILLED 性、ENOENT 充要条件共 3 条失败 |

bounded 局限如实声明：CBMC 不建模真实线程时序与弱内存序；单次调用内的互斥由产品 `map_lock` 保证、跨调用允许的 best-effort 结果由第 4 节状态机表穷尽，弱序性质归既有 herd7 门禁。

## 8. 边界

LRU/var-lru 哈希淘汰、per-cpu hash 的 CPU 分片语义不在本项；前者归独立 LRU 审计，后者归 FA-003。本项为纯验证资产，不改产品代码。
