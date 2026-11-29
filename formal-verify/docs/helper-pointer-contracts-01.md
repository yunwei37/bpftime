# 首批 10 个 helper 指针可写性 / 缓冲区边界契约审计（helpers 面 1）

- 日期：2026-11-29
- 对象：`runtime/src/bpf_helper.cpp` 中 `get_kernel_utils_helper_group()` 注册表的前 10 个 helper（按表内注册顺序，非 func-id 数值顺序；产品文件未被现有 PR 触碰）
- 对照基线：bpftime-verifier 固定子模块版本（PREVAIL）的 `src/linux/gpl/spec_prototypes.cpp` 原型表，以及 Linux 内核 `kernel/bpf/helpers.c`、`net/core/filter.c` 的运行时语义
- 方法：静态契约审计 + CBMC 有界三对照模型（`cbmc/helper_contract.c`），未引入 mock（R099）

## 1. 范围：注册顺序的前 10 个 helper

| # | func-id | helper | 运行时实现 | 指针/缓冲区相关 |
|---|---|---|---|---|
| 1 | 4 | bpf_probe_read | `bpftime_probe_read` | 是（目的可写 + 源可读） |
| 2 | 8 | bpf_get_smp_processor_id | `bpftime_get_smp_processor_id` | 否 |
| 3 | 28 | bpf_csum_diff | `bpftime_csum_diff` | 是（两块只读缓冲） |
| 4 | 45 | bpf_xdp_adjust_head | `bpftime_xdp_adjust_head` | 是（CTX 包缓冲重定位） |
| 5 | 46 | bpf_xdp_adjust_tail | `bpftime_xdp_adjust_tail` | 是（CTX 包缓冲边界） |
| 6 | 113 | bpf_probe_read_kernel | `bpftime_probe_read`（同一函数） | 是 |
| 7 | 112 | bpf_probe_read_user | `bpftime_probe_read`（同一函数） | 是 |
| 8 | 5 | bpf_ktime_get_ns | `bpftime_ktime_get_ns` | 否 |
| 9 | 125 | bpf_ktime_get_boot_ns | `bpftime_ktime_get_boot_ns` | 否 |
| 10 | 117 | bpf_seq_write | `bpftime_seq_write` | 形式上有（桩实现不解引用） |

## 2. verifier 原型对照（PREVAIL 固定版本）

| helper | PREVAIL 参数类型（按参数序） | 运行时强制执行点 |
|---|---|---|
| probe_read | PTR_TO_WRITABLE_MEM, CONST_SIZE_OR_ZERO, ANYTHING | `bpftime_probe_read` 负长度拒绝 + 故障安全后端 |
| get_smp_processor_id | 无参数 | 不适用 |
| csum_diff | READABLE_MEM_OR_NULL + CONST_SIZE_OR_ZERO ×2, ANYTHING(seed) | `%4` 对齐检查；NULL 检查**缺失**（见 D1） |
| xdp_adjust_head | PTR_TO_CTX, ANYTHING | `data_end - ETH_HLEN`、`buffer_end`、`buffer_start` 三重边界 |
| xdp_adjust_tail | PTR_TO_CTX, ANYTHING | 新 data_end 落在 `[max(data,buffer_start), buffer_end]` |
| probe_read_kernel | PTR_TO_WRITABLE_MEM, CONST_SIZE_OR_ZERO, ANYTHING | 同 probe_read；地址空间类别**不区分**（见 D3） |
| probe_read_user | 同上 | 同上 |
| ktime_get_ns | 无参数 | 不适用 |
| ktime_get_boot_ns | 无参数 | 不适用 |
| seq_write | PTR_TO_BTF_ID, READABLE_MEM, CONST_SIZE_OR_ZERO | 桩直接返回 -EOPNOTSUPP，无指针解引用（见 D6） |

PREVAIL 的 `PTR_TO_WRITABLE_MEM` 要求目的缓冲可写且容量覆盖 size 参数；`CONST_SIZE_OR_ZERO` 允许零长度；`*_OR_NULL` 要求指针为 NULL 时配对 size 必须为 0（verifier 在 `check_helper_mem_access` 中拒绝 NULL 指针配非零 size）。即 D1 的 NULL/非零 size 组合对**已验证程序不可达**，只影响未验证程序的运行时纵深防御。

## 3. 逐项契约核验

### 3.1 probe_read / probe_read_kernel / probe_read_user（1/6/7，同一实现）

实现（`bpftime_probe_read`）：

1. `size < 0`（s64）→ 返回 -EFAULT，不发生写入。verifier 的 u32 参数无法表达负值，此为运行时额外硬化。
2. `size == 0` → 成功 no-op 返回 0，与 `CONST_SIZE_OR_ZERO` 一致。
3. 启用 `ENABLE_PROBE_READ_CHECK` 时走 `process_vm_readv` 故障安全后端：整段取齐返回 0；短读/故障返回 -EFAULT。
4. 未启用检查时为裸 `memcpy`：属显式命名的 opt-in 基准后端（host 安全不变量第 5 条），不是静默默认。
5. attach 回调内的读放大窗口只缓存源端字节快照，写入目标始终是 BPF 程序自有栈/图缓冲，目的端契约不变（源码 M2 注释已声明）。

### 3.2 csum_diff（3）

- `from_size % 4 != 0 || to_size % 4 != 0` → -EINVAL，与内核 verifier 的 4 字节对齐要求一致。
- 累加溢出（csum 变负）→ -EINVAL，与内核一致。
- NULL 指针无条件跳过循环，不检查配对 size —— 与内核运行时 `if (from_size && !from) return -EINVAL` 不一致（D1）。
- 负长度且为 4 的倍数时（如 -4），C 取模为 0、循环上界为负不执行，被静默当作空缓冲（D1 的一部分）。
- 指针为裸解引用，无故障安全后端：有效性完全依赖 verifier 的 `PTR_TO_READABLE_MEM` 前提。

### 3.3 xdp_adjust_head / xdp_adjust_tail（4/5）

- adjust_tail：新 `data_end = data_end + delta` 必须满足 `>= data`、`>= buffer_start`、`<= buffer_end`，否则 -EINVAL，包络与内核 frame 检查同构。
- adjust_head：正向移动不得越过 `data_end - ETH_HLEN` 与 `buffer_end`；负向移动越过 `buffer_start` 时不返回错误，而是 `memmove` 把包搬到 `buffer_start` 并钳制到该位置返回 0。内核对超出 hard_start 的负偏移直接 -EINVAL（D5）。
- 上下文字段 `buffer_start/buffer_end`（`runtime/extension/userspace_xdp.h`）是用户态扩展，对应内核 `xdp_buff` 的 hard_start/frame 边界。

### 3.4 无指针 helper（2/8/9）

- get_smp_processor_id：`sched_getcpu()` 失败回退 CPU 0（内核不会失败，D7）。
- ktime_get_ns：`steady_clock` 纳秒时戳，单位与内核一致。
- ktime_get_boot_ns：优先 `CLOCK_BOOTTIME`，平台缺失时回退 `CLOCK_MONOTONIC`（Linux 构建恒有 BOOTTIME，D8 仅 Darwin 路径可见）。

### 3.5 seq_write（10）

桩实现恒返回 -EOPNOTSUPP，不解引用任何指针。属于显式 errno 拒绝而非静默 no-op，满足 host 安全不变量第 7 条；verifier 仍按 Linux 原型放行调用，拒绝发生在运行时。

## 4. 差异清单（verifier / 内核期望 vs 运行时实际）

| 编号 | 差异 | 内核/verifier 期望 | 运行时实际 | 定级 | 可验证程序可达性 | 门禁证据 |
|---|---|---|---|---|---|---|
| D1 | csum_diff NULL 缓冲配非零 size | -EINVAL（内核 `helpers.c` 显式检查；verifier OR_NULL 要求 size=0） | 跳过 NULL 静默接受；负的 4 倍数长度同样漏过 | 低（纵深防御缺口，非内存安全） | 不可达（verifier 拦截组合）；仅未验证程序 | `helper_contract.c` BUGGY `harness_csum_diff` 红 |
| D2 | probe_read 失败后的目的缓冲内容 | 失败时内核 `memset(dst, 0, size)` 零填充，保证无陈旧字节 | `process_vm_readv` 短读/失败时保留部分/全部旧字节 | 中（破坏 -EFAULT 后的确定性，程序可读到自身陈旧栈/图数据） | 可达（源指针故障不由 verifier 排除） | BUGGY `harness_probe_zero` 红 |
| D3 | 三个 probe_read 的地址空间区分 | user/kernel 类别分别强制，错类别返回 -EFAULT | 三者映射同一函数，统一对自身进程 `process_vm_readv`，无地址空间概念 | 适应性差异（用户态无内核地址空间；"kernel" 读取必然故障为 -EFAULT） | 不适用 | 文档记录 |
| D4 | 裸 memcpy 后端的故障报告 | 故障 → -EFAULT | 未启用检查时裸 memcpy 对坏指针直接崩溃 | 受控风险（显式 opt-in，不变量第 5 条命名跟踪） | 取决于构建配置 | ABLATED `harness_probe_read` 红（证明故障检查是承重护栏） |
| D5 | adjust_head 头部空间不足 | -EINVAL | memmove 钳制到 buffer_start 并返回 0 | 低（有意的用户态适配，源码注释说明旧实现会越界）；行为分歧本身需被消费程序知晓 | 可达 | 文档记录 |
| D6 | seq_write 语义 | 写 seq 文件，0/-EINVAL | 恒 -EOPNOTSUPP | 无风险（显式拒绝，无静默 no-op、无指针解引用） | 可达但语义诚实 | 文档记录 |
| D7 | get_smp_processor_id 失败路径 | 恒成功 | 失败回退 0 | 极低（`sched_getcpu` 实际不失败） | 理论可达 | 文档记录 |
| D8 | ktime_get_boot_ns 时钟源 | 恒 BOOTTIME（含休眠时间） | 平台缺失时回退 MONOTONIC | 极低（仅非 Linux 构建） | Linux 不可达 | 文档记录 |

未发现越界写：probe_read 目的端写入长度严格等于经校验的 size；xdp 两个 helper 的全部写入路径均在 `[buffer_start, buffer_end)` 内；无符号下溢残留点（`data_end - ETH_HLEN` 在 data_end < 14 的畸形上下文上）列入后续 triad 扩展候选，当前畸形上下文不由正常 attach 路径构造。

## 5. 可执行门禁证据

新增 `cbmc/helper_contract.c` + `cbmc/run_helper_contract_cbmc.sh`，三个 harness × 三个变体共 9 次 CBMC 判定，FIXED 全绿、BUGGY/ABLATED 全红：

| harness | 检查的契约 | FIXED | BUGGY | ABLATED |
|---|---|---|---|---|
| harness_probe_read | 负长度拒绝、写窗口不越界、故障必报负 errno、零长度 no-op | SUCCESS | FAILED（去掉负长度护栏，巨长传输越界） | FAILED（故障检查坍缩为成功） |
| harness_csum_diff | 4 字节对齐/非负、NULL 仅配零长度 | SUCCESS | FAILED（复现运行时 NULL 跳过路径） | FAILED（对齐检查删除） |
| harness_probe_zero | 失败读取零填充整个目的尾部 | SUCCESS | FAILED（复现运行时保留陈旧字节） | FAILED（只清首字节） |

该 triad 已接入 `tools/verify_all.sh`，门禁由 12 阶段扩为 13 阶段。BUGGY 变体刻意镜像当前运行时行为而非假想缺陷，使 D1/D2 差异具备可复算的反例证据；是否修改产品代码属于独立工作项（R084 单一职责，R060 禁止在无确定性复现与独立评审前堆补丁），本项只交付契约、差异与门禁。

## 6. 反例搜索覆盖说明

无真实缺陷的 helper（2/8/9/10 及 xdp_adjust_tail）给出覆盖说明而非空泛"无问题"：

- 无指针 helper：不存在可写性/边界攻击面，仅核验返回值与失败回退（D7/D8）。
- seq_write：全函数体唯一出口为常量 -EOPNOTSUPP，控制流穷尽。
- xdp_adjust_tail：三条拒绝谓词覆盖新端点相对 data/buffer_start/buffer_end 的全部越界方向，接受路径唯一赋值语句在包络内。
- probe_read 成功路径：写长度 = 校验后 size，目的端越界在 CBMC 全符号域（size ≤ DST_CAP）下无反例；A1 在 FIXED 全变体成立即该覆盖的机器证据。
