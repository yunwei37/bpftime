# Linux 内核 hashtab 元素分配/释放生命周期与桶锁序审计（核心面 1 上游侧）

- 日期：2026-11-28（第一百三十八时段）
- 对象：torvalds/linux master `kernel/bpf/hashtab.c`（3740 行），本槽有界聚焦 `alloc_htab_elem`（:1261）、`free_htab_elem`（:1183）、`htab_elem_free`（:1132）、`htab_map_update_elem` 替换路径（:1421-1477）
- 方法：UAF/double-free/竞态/资源泄漏逐项推演 + RCU 锁序核对；纯静态、无 mock
- 范围边界：仅覆盖元素 alloc/free 生命周期与桶锁排序这一指令点名机制；hashtab.c 的 LRU 淘汰、map_in_map、iter、syscall 批量路径等其余 ~2300 行未在本槽覆盖，不宣称全文件通过
- git 历史核实未做（raw 限频），结论限当前 master 快照（R096）

## 核验机制与结论（未发现缺陷）

1. **两条释放路径对称、无 double-free**
   - prealloc：`free_htab_elem` 走 `pcpu_freelist_push` 回收（:1190），元素来自固定预分配池，配合 elem_count 增减；
   - 非 prealloc：走 `htab_elem_free → bpf_mem_cache_free(pcpu_ma?) + bpf_mem_cache_free(ma)`（:1132-1139），percpu hash 额外释放 pcpu 容器，顺序与分配（:1306/:1322）严格逆序。

2. **分配失败路径无泄漏、计数回滚正确**
   - 非 prealloc 主容器分配失败 `goto dec_count`（:1309）回滚 elem_count；
   - percpu 次级容器分配失败时先 `bpf_mem_cache_free(ma)` 回收已取主容器再 dec_count（:1325-1327），无主容器泄漏；
   - prealloc freelist 空返回 -E2BIG（:1290），map 满且非替换返回 -E2BIG（:1304），均不产生半初始化元素。

3. **NMI/kprobe 同 CPU 重入有专门防护**
   - prealloc 替换路径不取 freelist，而用 per-cpu `extra_elems` + `try_cmpxchg_local`（:1279-1284），槽空返回 -EBUSY，避免 NMI 上下文 freelist pop/push 重入破坏；注释明确说明 NMI/kprobe 在本 CPU 更新该 map 的窗口语义。

4. **替换排序 RCU 安全、无 UAF（关键）**
   `htab_map_update_elem`（:1456-1472）顺序：
   - `hlist_nulls_add_head_rcu(l_new)` 先挂新元素到表头，并发无锁查找优先见新；
   - 再 `hlist_nulls_del_rcu(l_old)` 脱链；
   - prealloc：`check_and_cancel_fields` 后才把 l_old 写回 per-cpu extra_elems 槽（:1466-1467），保证入槽可被下次复用前已取消可复用特殊字段；
   - 非 prealloc：**先 `htab_unlock_bucket`（:1470）后 `free_htab_elem`（:1472）**。free 经 `bpf_mem_cache_free`，bpf_mem_alloc 内部以 RCU 宽限期延迟实际重用，故脱链后仍在 `rcu_read_lock` 临界区的无锁读者不会访问到已重用内存，free-after-unlock 安全。

5. **桶锁单一、无嵌套反转**
   元素 alloc（可能 GFP_ATOMIC 睡眠，见文件头 :68-77 注释）发生在桶锁内但 bpf_mem_alloc 为此设计为原子上下文安全；free 移到锁外，避免持锁回调析构；未见桶锁与 elem lock（BPF_F_LOCK）反向获取，BPF_F_LOCK 路径在桶锁外先尝试、锁内再查一次（:1431-1443），锁序一致。

## 结论
当前 master 快照下，hashtab 元素 alloc/free 生命周期与桶锁/RCU 排序防御完整：失败路径计数与容器回滚干净、NMI 重入有 per-cpu 槽防护、替换经 RCU 宽限杜绝 UAF、无 double-free。**本机制未发现可复现缺陷，无补丁可起草**。hashtab.c 其余路径（LRU 淘汰、iter、map_in_map）留待后续有界审计；深度确认仍需全仓编译 + KASAN/lockdep 内核态运行，超本机静态范围。
