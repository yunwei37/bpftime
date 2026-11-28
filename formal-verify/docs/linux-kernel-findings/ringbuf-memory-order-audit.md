# Linux 内核 bpf ringbuf 弱内存/唤醒竞态静态审计（核心面 1 上游侧）

- 日期：2026-11-28（第一百三十六时段）
- 对象：torvalds/linux master `kernel/bpf/ringbuf.c`（880 行，单文件 raw 拉取，未做全仓 clone）
- 方法：内存序配对分析 + 唤醒丢失（lost-wakeup）窗口推演；纯静态、无 mock
- 边界：未编译内核、未跑内核态测试；仅针对当前 master 单文件，git 历史核实受 api 匿名限流未完成（结论限定当前快照）

## 1. 内存序配对（release/acquire 完整）

- 生产者 `__bpf_ringbuf_reserve`/commit：`smp_store_release(&rb->producer_pos, new_prod_pos)`（ringbuf.c:533），注释明确与消费者 acquire 配对；
- 消费者/用户态：`smp_load_acquire(&rb->producer_pos)`（:323/:755），保证看到 producer_pos 推进时，其前的 record 数据与 header len 写入均可见；
- record 提交用 `xchg(&hdr->len, new_len)`（:573）清 BUSY 位，xchg 是全屏障，且 header 在 producer_pos 推进前写入，顺序正确；
- overwrite 路径 `WRITE_ONCE(rb->overwrite_pos, over_pos)`（:524）在 acquire producer_pos 之后，配套注释说明内存序。

未发现 store-release/load-acquire 失配或反向序导致的乱序可见性缺陷。

## 2. 唤醒丢失窗口分析（重点，未发现 lost-wakeup）

`bpf_ringbuf_commit`（:559-585）的唤醒判定顺序：
1. 先 `xchg` 提交 record（:573）；
2. 再 `smp_load_acquire(consumer_pos)`（:579）；
3. 仅当 `cons_pos == rec_pos`（消费者正等在该记录位置）或 FORCE_WAKEUP 时 `irq_work_queue`（:581-584）。

关键安全性：producer_pos 的 release 发布（:533）先于 consumer_pos 读取。消费者侧 `ringbuf_poll`/wait 在 wait_queue 上睡眠前会先 acquire 检查 producer_pos（:319-326 区域），因此：
- 若消费者在 producer 读 consumer_pos 之前已入睡并记录等待位置，它入睡检查时已能看到 release 的新 producer_pos，不会进入等待；
- 若消费者尚未入睡，producer 的 irq_work 唤醒会在其入睡后仍由 wait_queue 机制保留为可唤醒状态（wake_up_all 对即将睡眠者安全）。
两条路径合并不存在"消费者已睡且生产者漏发唤醒"的窗口。irq_work 把唤醒延迟到中断上下文，避免在 BPF 原子上下文睡眠，设计正确。

## 3. 与 bpftime 用户态实现的对照
bpftime 的 ringbuf_map（results/ringbuf-pairing-audit.md 已审计）采用相同的 BUSY/DISCARD 位语义与 release/acquire 序，差异仅在用户态无 irq_work（polling 消费者，无需唤醒），二者契约一致、无偏差。这与既有 SMT ringbuf 模型（smt_ringbuf_reserve.py）的 ENOSPC/回绕/页界结论相互印证。

## 4. 结论与处置
当前 master 快照的 kernel/bpf/ringbuf.c 未发现可复现弱内存或 lost-wakeup 缺陷，**无补丁可起草**。按 R096，未完成 git 历史核实前不宣称"上游从未修复过某 bug"，仅声明当前快照静态分析通过。内核侧深度缺陷挖掘需要全仓 clone + 编译/内核态测试或 Syzkaller 类 fuzzing，超出本机静态可达范围；本切片审计作为上游侧方法学验证保留。
