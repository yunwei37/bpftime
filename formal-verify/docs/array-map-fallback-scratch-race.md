# array_map_kernel_user mmap-fallback 共享查找缓冲竞态（新潜伏缺陷，无在途 PR 覆盖；候选 Ready PR，受写凭据冻结阻塞）

- 日期：2026-11-28（第一百四十时段）
- 组件：`runtime/src/bpf_map/shared/array_map_kernel_user.cpp` / `.hpp`
- 上游状态：torvalds 无关；`eunomia-bpf/bpftime` origin/master 当前快照仍含此代码（本地固定 SHA 4daf85e 同样含）
- 定性：与已开放 PR **#1044**（hash 查找缓冲改 thread_local 槽）**同根因类**，但位于不同文件、不同代码路径，#1043/#1044/#1047/#1048 均未覆盖；非重复项
- 证据级别：静态构造级确认（data race by construction）；未做运行时复现（触发需先令 mmap 失败，见第 4 节可执行复现路径）

## 1. 根因

`array_map_kernel_user_impl` 的内核 map（`has_kernel_map==true`）查找有两条路径：
- 主路径 `mmap_ptr != nullptr`：直接对内核 map mmap，按 key 返回稳定的逐元素指针，无 scratch 别名问题（其步长缺陷另由 #1043 跟踪）。
- **fallback 路径 `mmap_ptr == nullptr`**：
  ```cpp
  // origin/master array_map_kernel_user.cpp, elem_lookup()
  int res = bpf_map_lookup_elem(map_fd, key, value_data.data());
  if (res < 0) return nullptr;
  return (void *)value_data.data();
  ```
  `value_data` 在头文件声明为 `bytes_vec value_data;`，构造时以 `memory.get_segment_manager()` 在 **managed_shared_memory 段内分配**——同进程多线程、以及附加同一 SHM 的其他进程共享同一份；类常量 `should_lock = false`，查找完全无串行化。`init_map_fd()` 在该模式下 `value_data.resize(_value_size)` 把它当作单元素 scratch。

  两次并发 `elem_lookup` 都把内核结果 copy 进同一 `value_data`，并把同一指针返回给各自的 eBPF 调用方；任一调用方解引用前，缓冲可能被另一线程/进程的查找覆盖，造成读到错位/陈旧值。这与 #1044 在 `hash_map_kernel_user` 中修掉的危害完全同源（#1044 头注原文即描述此 scratch 别名）。

## 2. 可达性（非死代码）

fallback 是显式保留的活路径（注释 `// fallback to read kernel maps`）。`init_map_fd()` 中任一 mmap 失败即令 `mmap_ptr=nullptr` 并 `return true` 继续：
- 首次匿名 `mmap(NULL, mmap_sz, ...)` 返回 `MAP_FAILED`（地址空间受限 / `RLIMIT_AS` / 碎片化）；
- 二次 `mmap(mmap_ptr, ..., MAP_FIXED, map_fd, 0)` 返回 `MAP_FAILED`（fd 不可 mmap / 权限）。
失败后对象仍正常服务，所有查找落入共享 scratch fallback，竞态即在该降级模式下生效。

## 3. 为何不与现有 PR 重复（去重证据）

- #1043（kernel-array-map-stride）：只把 mmap 主路径的逐元素索引从原始 `_value_size` 改为 `roundup(_value_size,8)`，未触碰 fallback scratch；
- #1044（kernel-hash-map-lookup-slots）：仅改 `hash_map_kernel_user.*`，引入 `thread_local kernel_hash_lookup_slots`，未改 array 文件；
- #1047/#1048：per-cpu cpuset / hash 并发不变量测试，不涉 array fallback；
- `origin/master` 对 `hash_map_kernel_user.cpp` 零改动（#1044 未合入），对 `array_map_kernel_user.cpp` 的 fallback 同样仍是共享 `value_data`、无 thread_local。
故本项是独立的、origin/master 现存的新缺陷。

## 4. 可执行复现路径（供凭据恢复后验证，非本轮已跑）

1. 构造 `BPF_MAP_TYPE_KERNEL_USER_ARRAY` 内核共享 array map；
2. 令其 mmap 失败：对运行进程设极低 `RLIMIT_AS`，或 seccomp 拦截 `mmap` 使其在 `init_map_fd` 内返回 MAP_FAILED，强制进入 fallback；
3. 多线程并发对不同/相同 key 调 `bpf_map_lookup_elem`，每个调用方持有返回指针并稍后解引用；
4. TSAN 应报告 `value_data` 上的 data race，且可观测到调用方读到非本 key 的值。

## 5. 最小修复草案（单一职责，沿用 #1044 已确立模式）

仅替换 **fallback 的 scratch 用途**，严禁改动 `!has_kernel_map` 自管模式——后者 `value_data` 是按 `value_size*max_entries` 索引的真实后备存储，必须留在 SHM：

```cpp
// 文件内匿名命名空间
namespace {
thread_local std::vector<uint8_t> tls_array_lookup_scratch;
}
// elem_lookup() 的 has_kernel_map fallback：
if (tls_array_lookup_scratch.size() < _value_size)
    tls_array_lookup_scratch.resize(_value_size);
void *dst = tls_array_lookup_scratch.data();
if (bpf_map_lookup_elem(map_fd, key, dst) < 0)
    return nullptr;
return dst;
```
单缓冲 thread_local 即足以消除跨线程/跨进程别名（每线程独立）；若未来需要单次调用内同时持有多个查找结果，再升级为 #1044 的轮转槽池。改动量 < 10 行，无新抽象、无新 IPC、无默认关闭开关，符合 R081/R084/R090。

## 6. 处置

- 当前 gh 写凭据全通道冻结，**无法开 PR**；本文件作为候选原子 Ready PR 的完整底稿留存，凭据恢复后按 prompt 第一节流程（仓库级身份、脱敏、真实构建+并发回归+A/B 基准+四零门禁）开出，分支名勿含内部信息。
- 严重度诚实标注：竞态本身构造级确定，但触发以 mmap 失败降级为前提，概率低于 hash 侧（hash 始终用 scratch）；属活错误路径中的潜伏正确性/数据竞争缺陷，而非主路径常态问题。
- 不外发任何邮件/PR（R047）。
