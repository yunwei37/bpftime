# Linux 内核 user_ringbuf drain 消费者（不可信用户内存）安全审计（核心面 1 上游侧）

- 日期：2026-11-28（第一百三十七时段）
- 对象：torvalds/linux master `kernel/bpf/ringbuf.c:748-880`（`__bpf_user_ringbuf_peek` / `__bpf_user_ringbuf_sample_release` / `bpf_user_ringbuf_drain`）与 mmap 保护 `:291-307`
- 方法：攻击者模型推演（用户态生产者可任意伪造 header/pos）+ 整数溢出/越界/对齐/资源泄漏逐项核验；纯静态、无 mock
- 常量落实：本地 libbpf uapi（镜像内核 uapi）`BPF_RINGBUF_BUSY_BIT=(1U<<31)`、`BPF_RINGBUF_DISCARD_BIT=(1U<<30)`、`BPF_RINGBUF_HDR_SZ=8`
- 边界：GitHub raw 本槽后段返回 429 限流，未做 git 历史核实；结论限定当前 master 快照（R096）

## 攻击者模型
user_ringbuf 与经典 ringbuf 相反：**用户态是生产者、内核 BPF 程序是消费者**。`hdr->len`、`producer_pos`、数据页均为用户可写，内核 `bpf_user_ringbuf_drain` 直接解析不可信内存，攻击面显著大于经典 ringbuf。重点找：整数溢出绕长度校验、越界读、非对齐访问、consumer_pos 被篡改、busy 泄漏。

## 逐项核验（全部闭合）

1. **u32 长度加法无溢出**：`sample_len = hdr_len & ~(BUSY|DISCARD)`（:768）剥掉最高 2 位，上界 0x3FFFFFFF；`total_len = round_up(sample_len + 8, 8)`（:769）最大 round_up(0x40000007,8)=0x40000008，仍在 u32 内，不回绕。恶意巨大 len 在解引用前先撞 :776 `total_len > ringbuf_total_data_sz`（=mask+1，远小于 1GB）返回 -E2BIG，无越界。

2. **consumer_pos 用户不可写（关键）**：`ringbuf_map_mmap_user`（:297-303）对 pgoff==0（consumer_pos 页，经 RINGBUF_PGOFF）的可写映射直接 -EPERM；用户仅能写 producer_pos 与数据页。故 consumer_pos 由内核独占，初值 0 且每次按 round_up(...,8) 推进，归纳保持 8 字节对齐，`hdr` 指针（:764）与 `smp_load_acquire((u32*)hdr)` 不会非对齐。

3. **用户可控 producer_pos 的对齐有显式守门**：:756 `if (prod_pos % 8) return -EINVAL;`，伪造非对齐 pos 被拒。

4. **多重边界先于指针计算**：:772 记录须落在 producer 已声明区域（`prod_pos-cons_pos`，且 :761 已保证 cons<prod 无下溢）、:776 须落在数据区、:780 `bpf_dynptr_check_size` 限 dynptr 上限；全部通过后 :797 才计算 sample 指针，`(cons_pos+8)&mask` 限定在 mask+1 数据区内，无 OOB。

5. **单消费者 busy 在所有出口释放**：:832 `atomic_try_cmpxchg` 抢 busy，失败 -EBUSY；正常结束与错误 goto（:850 schedule_work_return）都汇聚到 :864 `atomic_set_release(&rb->busy,0)`，恶意 header 触发 EINVAL/E2BIG 也不泄漏 busy；release 序保证清 busy 不与 consumer/producer pos 存储重排。

6. **discard 记账一致、无重复推进**：discard 在 peek 内 :790 自行推进 consumer_pos 后返回 -EAGAIN，drain 循环 :847 `continue` 不再调 sample_release；成功样本才在 :856 调一次 release，release 的 rounded_size 与 peek 的 total_len 同公式，无双重推进/漏推进。BUSY+DISCARD 同时置位按 discard 跳过，仅跳过不可信记录，无内存安全后果。

7. **循环有界**：`BPF_MAX_USER_RINGBUF_SAMPLES` 限定 drain 迭代上界，满足验证器有界终止，无内核态无限循环。

## 结论
当前 master 快照的 user_ringbuf 内核消费者对不可信用户内存的处理是防御完整的：mmu 页保护锁死 consumer_pos、位掩码根除 u32 溢出、三道长度/区域边界先于任何解引用、busy 全出口释放、循环有界。**未发现可复现缺陷，无补丁可起草**。这是本任务上游侧覆盖的最高攻击面新代码，负结论与经典 ringbuf（第 59 节）共同构成 kernel/bpf/ringbuf.c 全文件静态通过。深度确认仍需全仓编译 + KASAN/syzkaller 内核态 fuzzing，超本机静态范围。
