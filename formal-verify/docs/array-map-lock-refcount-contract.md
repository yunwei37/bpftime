# array map 锁 / refcount / 边界契约审计（FA-001）

- 日期：2026-11-29
- 对象：
  - `runtime/src/bpf_map/userspace/array_map.{hpp,cpp}`（BPF_MAP_TYPE_ARRAY 用户态实现）
  - `runtime/src/handler/map_handler.{hpp,cpp}`（map_lock 调度、impl refcount 协议）
  - `runtime/src/handler/handler_manager.{hpp,cpp}`、`runtime/src/bpftime_shm_internal.cpp`（fd 表、dup/free 生命周期）
- 方法：源码静态契约核验 + 新增可执行 CBMC 三对照门禁（`cbmc/array_map_contract.c`、`cbmc/run_array_map_cbmc.sh`），无 mock（R099）
- 关联资产：`BpftimeFormal/Stride.lean` 与 `cbmc/stride_contract.c` 覆盖 8 字节步长布局数学；`BpftimeFormal/Fd.lean` 覆盖 syscall fd 命名空间与 refcount 守恒；本项补齐 array 实现侧的准入边界与 handler 侧“最后一个引用才释放”的销毁协议

## 1. 结论：锁、refcount、边界三条契约均成立，未发现可复现真实缺陷

逐项核验结论：

| 契约 | 代码依据 | 判定 |
| --- | --- | --- |
| array 实现不持外部锁，与内核 arraymap 无锁语义对齐 | `array_map_impl::should_lock = false`（array_map.hpp:20）；调度点仅在 `should_lock` 为真时取 `map_lock`（map_handler.cpp:119-125、317-322） | 成立 |
| 槽位指针稳定，不存在容器重分配失效 | `data` 仅构造函数一次性定长分配（array_map.cpp:22-23），全实现无 resize/push，元素为定长内联槽 | 成立 |
| 查找/更新边界与 errno 与内核一致 | 越界 lookup → NULL/ENOENT（:31-34）；越界 update → E2BIG（:49-52）；NOEXIST 命中既有槽 → EEXIST（:44-47）；delete 恒 EINVAL（:58-64） | 成立 |
| next_key 状态机与内核一致 | NULL/越界键 → 0；末键 → ENOENT；其余 → key+1（:66-82） | 成立 |
| refcount 初始化为 1，dup 递增，最后一个 free 才销毁 impl | init=1（map_handler.cpp:885-894、911-917）；dup `fetch_add`（bpftime_shm_internal.cpp:1212-1218，map_handler.hpp:256-262）；free `fetch_sub(acq_rel)`，prev>1 仅摘指针，prev==1 销毁（map_handler.cpp:1280-1299） | 成立 |
| free 后槽位 fail-closed | `clear_id_at` 末尾置 `unused_handler`（handler_manager.cpp:157）；helper 每次经 fd 表重解析，失效 fd 经 `is_map_fd` 返回 nullptr（bpftime_shm_internal.cpp:276-296） | 成立 |

负结论（未发现真实缺陷）的反例搜索覆盖见第 5 节。

## 2. 锁契约：无锁是设计，不是遗漏

### 2.1 与内核的语义对齐

内核 `kernel/bpf/arraymap.c` 的 lookup/update 不提供每元素锁，元素为定长内联槽，更新是一次 `memcpy`；大于机器字的 value 在并发 lookup 下允许读到撕裂值（torn read），BPF 程序若需原子语义必须使用 value 内嵌 spinlock 或原子 helper。bpftime 的 `array_map_impl` 复刻同一模型：

- `elem_lookup` 直接返回 SHM 内槽位裸指针（array_map.cpp:35），`elem_update` 直接 `std::copy`（:53-54），无任何锁/原子；
- `map_lock`（pthread spinlock）只保护 `should_lock=true` 的实现（hash 变体、lpm、bloom、queue/stack 等），array 路径明确不取锁。

因此“并发 update/lookup 读到撕裂 value”是与内核一致的契约行为，不是缺陷；可移植的原子性诉求属于程序侧责任（BPF_F_LOCK / 原子 helper），不在 array 实现契约内。

### 2.2 map_lock 的进程共享观察（可移植性备注，非缺陷）

`map_lock` 是内嵌于 SHM handler 对象的 `pthread_spinlock_t`，初始化统一为 `pthread_spin_init(&map_lock, 0)`（map_handler.hpp:95、108、121），第二参 0 即 `PTHREAD_PROCESS_PRIVATE`，但该对象实际位于跨进程共享内存。glibc/x86-64 上 spinlock 无论 pshared 取值都走带 lock 前缀的原子指令，事实可用；但严格按 POSIX，进程私有同步原语用于跨进程同步属未定义行为，移植到其他 libc/架构前必须改为 `PTHREAD_PROCESS_SHARED`。本项不改动该机制（影响全部 map 类型，超出 FA-001 单一职责），仅登记为平台假设。

## 3. 边界与 errno 契约（对照内核 v6.12 arraymap）

| 操作 | 输入 | bpftime 行为 | 内核行为 | 一致性 |
| --- | --- | --- | --- | --- |
| lookup | key ≥ max_entries | NULL，errno=ENOENT（:31-34） | NULL，ENOENT | 一致 |
| lookup | key < max_entries | 槽位指针 `key*value_size`（:35） | 同 | 一致 |
| update | 非法 flags 低 32 位 | -1，EINVAL（map_common_def.hpp:83-94） | EINVAL | 一致 |
| update | 槽位存在 + BPF_NOEXIST | -1，EEXIST（:44-47） | EEXIST（array 元素恒存在） | 一致 |
| update | key ≥ max_entries | -1，E2BIG（:49-52） | E2BIG | 一致 |
| update | BPF_ANY/BPF_EXIST 且在界 | 0，拷贝 value_size 字节（:53-55） | 0 | 一致 |
| delete | 任意键 | 恒 -1，EINVAL（:58-64，注释引用内核测试） | EINVAL | 一致 |
| next_key | key=NULL 或越界 | next=0，返回 0（:69-72） | next=0 | 一致 |
| next_key | key=max-1 | -1，ENOENT（:75-78） | ENOENT | 一致 |
| next_key | 其余在界键 | next=key+1（:79-81） | 同 | 一致 |

### 3.1 观察：高 32 位自定义 flags 使 NOEXIST 精确比较失效（轻微，未开 PR）

`check_update_flags` 故意放行高 32 位自定义操作位、只校验低 32 位（map_common_def.hpp:85-89），而 `elem_update` 用精确等式 `flags == BPF_NOEXIST` 判定（array_map.cpp:44）。当调用方同时置高位自定义位与低 32 位 NOEXIST 时，NOEXIST 分支不会触发，更新被放行。当前高位编码仅用于 bpftime 内部操作、不存在“高位自定义 + NOEXIST”的真实生产调用方，故无实际错误行为；登记为契约缝隙，若未来开放该组合需改为 `(flags & 0xFFFFFFFF) == BPF_NOEXIST`。不制造投机补丁（R060/R090）。

### 3.2 分配算术

构造分配 `size_t(value_size) * max_entries`（array_map.cpp:22-23），两者均为 uint32，乘积上界 `(2^32-1)^2 < 2^64`，64 位 size_t 不溢出；真实瓶颈是 SHM 段容量，耗尽时由 boost 容器抛异常。该异常是否在所有入口被边界捕获属于 host 安全契约 1 的独立审计面，本项不就未核验的捕获点做断言。

## 4. refcount 与生命周期契约

### 4.1 协议状态机

```
map_init: refcount=1, impl alive
dup (can_share_map_impl): 复制 offset_ptr，refcount fetch_add(+1, relaxed)
map_free: prev = fetch_sub(-1, acq_rel)
          prev > 1 -> 本 handler 摘指针，impl 保持存活
          prev == 1 -> 销毁 refcount 对象 + destroy_ptr(impl)
```

-  inc 用 relaxed、dec 用 acq_rel：inc 的发布由 fd 表插入（`set_handler` 完成后该 fd 才对其他进程可见）提供 happens-before，最后一次 dec 的 acq_rel 保证释放前的所有读写先于销毁——这是 C++ 标准引用计数的常规配法。
- `std::atomic_uint32_t` 对象位于 SHM 跨进程访问（map_handler.hpp:71-72）。C++ 标准不承诺跨进程原子，但 uint32 在主流平台 `is_always_lock_free`，libstdc++ 编译为普通原子指令，与 boost.interprocess 的平台前提同级，作为平台假设登记。
- 无 refcount 对象的旧路径（`map_refcnt_ptr == nullptr`）走独立 map 兜底（bpftime_shm_internal.cpp:1221-1227），不进入共享协议，不存在混用语义。

### 4.2 fail-closed 与残余 UAF 窗口（如实披露，不补丁）

安全的一面：BPF helper 每次调用都经 fd 表重新解析 handler（bpf_helper.cpp:660-665 → bpftime_shm_internal.cpp:291-296），map 释放后槽位为 `unused_handler`，`is_map_fd` 失败返回 nullptr，helper 返回 0，程序走 NULL 分支，不会跳到已释放对象。

残余窗口：`elem_lookup` 返回的是 SHM 槽位裸指针。若线程 A 在探针中拿到指针后、解引用前，线程 B/另一进程关闭该 map 的最后一个 fd，`map_free` 立即 `destroy_ptr` 释放 impl，A 随后解引用即悬垂（SHM 分配器可能已复用该区域）。内核靠 prog→map 引用计数保证 map 生命期长于任何在跑程序；bpftime 的 BPF_PROG_LOAD 路径（syscall_context.cpp:923-1005）不 retain map fd，程序只保存 fd 整数，生命期依赖 fd 账本与使用方纪律（典型 libbpf 流程在程序 detach 前不关 map fd，故不触发）。定级：需要“探针在途且同/异进程主动关最后 fd”的主动并发动作，非默认工作流可触发；修复需要引入 prog→map 持有关系，属 attach 生命周期设计变更（FA-007 面），本项只登记交错序列与后果，不提交投机性状态机（R090）。

### 4.3 异常退出泄漏

进程未 close 即异常退出时 refcount 不会回落，impl 与 SHM 残留，属跨进程退出顺序资源回收问题大类（与既有 shm 残留跟踪项同类），不在本项范围内修复。

## 5. 可执行门禁证据与反例搜索覆盖

新增 `cbmc/array_map_contract.c`（bounded，无循环、无 mock）与 `run_array_map_cbmc.sh`，接入 `tools/verify_all.sh` 成为第 13 个门禁阶段。符号域：`max_entries ∈ [1,8]`、`value_size ∈ [1,64]`、`key ∈ [0,8]`（含一个越界键）、flags 取三种合法低 32 位值、dup 次数 ∈ [0,3]、free 次数匹配现存引用数。FIXED 变体 14 条断言全部 SUCCESSFUL，覆盖：

1. 配置存储窗不超过后备数组；
2. lookup 拒绝仅发生于越界键，每个被接受的槽位 `off+value_size` 在窗内；
3. update 越界 E2BIG、NOEXIST EEXIST、合法写成功且目标窗在界；
4. next_key 三分支（重启 0 / 末键 ENOENT / 递增）；
5. refcount：free 永不作用于零计数；最后一次 free 恰好销毁一次；仍有引用时 impl 必须存活、计数精确等于 refs-frees。

变异负门（必须红，实测均红）：

| 变体 | 注入缺陷 | 实测被拦截的断言 |
| --- | --- | --- |
| BUGGY | 删除 `key >= max_entries` 守卫，偏移无条件计算 | 越界 lookup 接受、槽位出窗、越界 update 写穿后备存储（含 CBMC 数组越界自动检查） |
| ABLATED | refcount 折叠为首次 free 即销毁 | “仍有引用时 impl 存活”失败，证明引用计数是载荷性机制而非装饰 |

边界（bounded model 的固有局限，如实声明）：CBMC 不建模多线程交错与弱内存序——array 的无锁 torn-read 契约属设计允许、无需排除；弱序性质由既有 herd7 MP 门禁承担；fd 表本身的跨进程串行化属独立审计面，本项只消费其“fd 可见即发布完成”的前提。

## 6. 边界与后续

- per-cpu array（`per_cpu_array_map.cpp`，含 `max_entries*ncpu*value_size` 三元乘积与 CPU 亲和语义）与 kernel-user mmap array（`shared/array_map_kernel_user.cpp`）分别归 FA-003 与 bpf-next 切片审计，本项不展开。
- 本项为纯验证资产（文档 + CBMC 模型 + 门禁接线），不改任何产品代码。
