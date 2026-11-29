# helper errno/返回值语义与重入契约审计（helpers 面 2）

- 日期：2026-11-29
- 对象：`runtime/src/bpf_helper.cpp` 注册的 kernel-utils helper 组（首批 10 个的指针/缓冲契约见 `helper-pointer-contracts-01.md`，本篇覆盖其余 helper 与 shm-maps 组）及全部 helper 共享的可变状态
- 对照基线：Linux 内核 `kernel/bpf/helpers.c`、`net/core/filter.c`、`kernel/events/core.c` 的返回值约定
- 方法：静态契约审计 + CBMC 有界三对照模型（`cbmc/helper_errno_contract.c`），未引入 mock（R099）

## 1. errno / 返回值语义总表

| helper | 成功返回 | 失败返回（运行时） | 内核约定 | 判定 |
|---|---|---|---|---|
| map_lookup_elem | 值指针（0=未命中） | 0（未命中即空） | 相同：指针或 NULL | 一致 |
| map_update/delete/push/pop/peek_elem | 0 | 负 errno（经 `kernel_map_helper_result` 翻译） | 负 errno | 一致（翻译边界见 §2） |
| get_current_comm | 0 | readlink 失败返回**正 1** | -EINVAL（负 errno） | E1 分歧 |
| probe_read_str（两后端） | 含 NUL 的字节数；截断返回 bufsz | -EFAULT（故障安全后端同时零填充）；bufsz=0 返回 0 | 截断/零长度为负 errno（-E2BIG），故障 -EFAULT 并零填充 | E2 分歧 |
| ringbuf_reserve | 保留区指针 | 0（NULL）；flags 非 0 仅告警仍继续 | 失败/非法 flags 返回 NULL | E4 分歧（flags 容忍） |
| ringbuf_submit/discard | 恒 0 | 无失败路径（指针合法性为 verifier 前提） | 恒 0 | 一致 |
| ringbuf_output | 0 | flags 非法 -EINVAL；reserve 失败返回**裸 -1** | 负 errno（-EINVAL/-E2BIG） | E3 分歧 |
| perf_event_output | 下游字节数 | 多条失败路径返回**裸 -1**（其中一条同时置 errno=EINVAL） | 负 errno | E3 分歧 |
| tail_call | 0 | 错误 fd/空槽/超限/执行失败均 -1（内核程序路径 -ENOTSUP） | 空槽与超限返回 **0** 继续执行；错误 fd 返回负 errno | E5 分歧 |
| get_stack | 拷贝字节数 | -ENOTSUP/-EINVAL/-EFAULT，失败路径零填充缓冲 | 非负字节数或负 errno | 基本一致 |
| get_stackid | 非负 stack id | -ENOTSUP；碰撞等负 errno 原样透传；无帧时按空栈返回 0 | 负 errno（-EEXIST/-ENOENT） | 一致（空栈适配有注释说明） |
| get_attach_cookie / get_func_ip | cookie / ip，缺失时 0 | 无失败路径 | verifier 限制仅可在带 cookie/ip 的 attach 点调用 | 适配差异 |
| get_prandom_u32 | u32 随机数 | 无失败 | 相同 | 一致 |
| strncmp | 0=相等，非 0=不同 | 无失败 | 相同 | 一致 |
| override_return / set_retval | 0（attach 后端提供） | 无失败路径 | 恒 0 | 一致 |
| trace_printk | 恒 0 | 无失败路径 | 恒 0（写入长度） | 返回值一致（stdio 落盘契约另案） |
| seq_write | 不适用 | 恒 -EOPNOTSUPP | 0 或负 errno | 显式拒绝（面 1 D6） |

## 2. errno 翻译边界（正向契约，机器证据）

`kernel_map_helper_result` 是 libc 风格（-1 + host errno）与 BPF helper 风格（返回值内嵌负 errno）之间唯一翻译点：

1. `result >= 0` → 归一化为 0；
2. `result == -1` → 翻译为 `-(errno ?: EINVAL)`，确定性负 errno；
3. 其他负值（如后端直返的 -ENOTSUP）原样透传。

syscall 面向的 shim 保持 -1 + errno 契约不变，翻译只发生在 BPF helper 边界。该三分支由 `harness_map_errno` 在全符号域上机器核验，BUGGY（裸传 -1/正值）与 ABLATED（errno=0 坍缩为成功）均被负门拦截。

## 3. 差异清单

| 编号 | 差异 | 影响 | 可达性/定级 |
|---|---|---|---|
| E1 | get_current_comm 失败返回正 1 而非 -EINVAL | 按负 errno 判错的程序把失败当成功，目的缓冲内容未定义 | readlink(/proc/self/exe) 实际不可失败；低 |
| E2 | probe_read_str 截断返回 bufsz（正）、bufsz=0 返回 0；内核截断/零长度为 -E2BIG | 程序无法区分"恰好填满"与"被截断"；零长度语义相反 | 可达；中。注：故障安全后端的 -EFAULT 路径已正确零填充，优于面 1 D2 的普通 probe_read |
| E3 | ringbuf_output/perf_event_output 以裸 -1 代替负 errno | 程序按 -E2BIG/-EINVAL 分支的精细化错误处理失效，只可判"失败" | 可达（容量耗尽/坏 fd）；中 |
| E4 | ringbuf_reserve 对 flags≠0 仅告警不拒绝 | 语义容忍，无内存安全后果；内核返回 NULL | 需程序主动传非法 flags；低 |
| E5 | tail_call 空槽/超 32 层返回 -1，内核返回 0 继续 | 程序控制流分歧：运行时把"无程序可跳"当异常；深度超限同样分歧 | 可达；中。深度上限本身与内核 MAX_TAIL_CALL_CNT=32 一致 |
| E6 | 三个 probe_read 共用实现、无 user/kernel 地址空间区分 | 面 1 D3，重述于本篇返回值视角："kernel"读取必以 -EFAULT 失败，不会误成功 | 适应性差异 |
| E7 | get_smp_processor_id 失败回退 0、ktime_get_boot_ns 平台回退 MONOTONIC | 面 1 D7/D8 | 极低 |

未发现 errno 符号反转（正值当负值）或成功路径返回负数的缺陷；map 组六个 helper 的翻译是全文件唯一的 libc→kernel errno 边界，且有门禁锁定。

## 4. 重入安全审计

### 4.1 可变状态清单

| 状态 | 存储 | 保护机制 | fork 处理 | 信号上下文 |
|---|---|---|---|---|
| `bpftime_cached_tgid` | 文件域 pid_t | 启动赋值 + atfork 子处理刷新 | atfork 重置 | 非异步信号安全 |
| `bpftime_cached_tid` | thread_local | 每线程惰性填充 | atfork 置 -1 | 同上 |
| comm basename 缓存 | BSS `constinit` | `pthread_once` 发布；无堆分配（malloc uprobe 可重入） | atfork 重 arm once | 明确禁止（pthread_once 非信号安全），注释声明 trap 后端准入前需重审 |
| task 存储 | pthread_key（堆，析构 free） | 每线程独立；失败返回 0 | 进程替换自然重建 | 非异步信号安全 |
| probe 读放大窗口 | thread_local 128B | 仅 attach 回调深度内生效；write_user 主动失效；generation 绑定单次事件 | atfork 失效 | trap 路径不开 attach 作用域，天然不激活 |
| tail_call 深度 | thread_local u32 | RAII guard 进入++/退出--，32 层准入 | 线程局部，子进程单线程归零 | 非异步信号安全 |
| probe_access_pid | 文件域 pid_t | atfork 子处理刷新 | 是 | process_vm_readv 本身非信号安全 |
| get_stackid 自旋锁 | map handler 锁 | `bpftime_lock_guard` RAII，异常安全 | SHM 崩溃恢复另案 | 非异步信号安全 |

### 4.2 重入结论

- **嵌套调用有界**：tail_call 深度计数器在 RAII  guard 下严格配对，峰值不超过 32，平衡序列后残量为 0。`harness_tail_depth` 以高水位标记在符号域 n∈[0,40] 上机器核验；BUGGY（退出不递减的重入泄漏）与 ABLATED（准入检查删除）均被负门拦截，`harness_tail_limit` 证明 33 层嵌套必有一次拒绝。
- **分配器重入**：comm 缓存首次发布无堆路径（raw readlink + BSS 拷贝），malloc/mmap/brk uprobe 自死锁场景在设计注释中显式覆盖，并有 [reentry] 单测背书；fallback 路径同样只用栈缓冲。
- **fork 重入**：三个 pthread_atfork 子处理（identity、probe pid、comm once）覆盖全部文件域/线程缓存；atfork 注册失败时各 helper 退回到每次直算路径，不使用可能半初始化的缓存。
- **信号上下文边界**：`helper_is_async_signal_safe` 白名单仅 7 个 helper（get_func_ip、get_attach_cookie、override_return、set_retval 及 trap 后端 3 个参数/返回值读取），其余一律不得进入 SIGTRAP 链接；白名单函数均只读线程局部信号上下文或写返回值槽，无锁、无堆、无 FILE*。
- **线程间共享**：map/ringbuf/perf 的跨线程状态全部收敛在 SHM 层各自的锁与原子协议后（maps 面各审计项覆盖），helper 层自身不引入新的进程域可变数据。

未发现 helper 层的重入死锁、深度泄漏或信号不安全 helper 误入白名单的路径。

## 5. 可执行门禁证据

新增 `cbmc/helper_errno_contract.c` + `cbmc/run_helper_errno_cbmc.sh`，三 harness × 三变体共 9 次 CBMC 判定，期望矩阵显式编码（BUGGY 保留准入检查、仅破坏 guard 递减，故 limit harness 在 BUGGY 下保持绿）：

| harness | 契约 | FIXED | BUGGY | ABLATED |
|---|---|---|---|---|
| harness_map_errno | 成功归一 0、失败负 errno、-1+errno0 → -EINVAL | SUCCESS | FAILED | FAILED |
| harness_tail_depth | 峰值嵌套 ≤32、平衡序列零残量 | SUCCESS | FAILED（深度泄漏） | FAILED（峰值越界） |
| harness_tail_limit | 33 层嵌套至少拒绝一次 | SUCCESS | SUCCESS（准入未被该变体破坏） | FAILED |

该 triad 接入 `tools/verify_all.sh`，本分支门禁由 12 阶段扩为 13 阶段（与 helper-pointer 契约 triad 分支汇合后合计 14 阶段）。E1–E5 为语义层差异而非内存安全缺陷，是否修改产品返回值按 R084 另立独立原子工作项，本项不夹带修复。

## 6. 反例搜索覆盖说明

- 无失败路径的 helper（prandom、strncmp、submit/discard、cookie/ip、override/set_retval）：控制流穷尽，不存在 errno 分歧面。
- map 组翻译三分支在全符号 `result` 与 errno∈[0,4095] 域上无反例（FIXED 全断言成立）。
- 重入状态表外无其他文件域可变静态量：全文件静态/thread_local 声明已逐一列入 §4.1，无遗漏的隐藏共享状态。
