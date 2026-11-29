# LKML 补丁草稿目录（R047 硬门槛：只落盘，绝不自动外发）

本目录存放面向 Linux 内核邮件列表（LKML）/ stable 回填的补丁草稿。
**这些文件是分析产物，不是已发送邮件。** 未经用户当次单独批准，任何 Agent、
定时任务或后台进程都不得执行 `git send-email`、SMTP 投递或等价外发动作。

## 当前草稿

| 文件 | 目标 | 状态 |
|---|---|---|
| `0001-bpf-reject-queue-stack-map-sizes-overflowing-u32-ari.patch` | torvalds/linux `v7.3`（`c03c1a145`）的 `kernel/bpf/queue_stack_maps.c` | DRAFT，未发送；master 已存在等价修复，定位为 stable 回填候选 |

## 缺陷与修复要点

- 缺陷细节见上级目录 `queue-stack-u32-overflow-audit-v7.3.md`：
  1. `qs->size`（u32）在 `max_entries == U32_MAX` 时截断为 0，map 恒满；
  2. `head/tail * value_size` 的 u32 乘法在乘积超过 2^32 时回绕，map 内数据错位。
- 草稿守卫 `max_entries >= U32_MAX / value_size → -E2BIG` 与 master 现行修复
  同一形态（master 相对 v7.3 对该文件的唯一实质改动即此守卫），独立分析与
  上游结论互相印证。
- 触发需 `CAP_BPF`/`CAP_SYS_ADMIN` 且主机具备数 GiB vmalloc 余量，影响限于
  调用者自有 map 的功能失败与数据错位，无 OOB/提权，定级低危健壮性问题。

## 可应用性证据（已实测）

- 基线：v7.3 浅克隆 sparse checkout，源文件 blob SHA
  `6e8b18c32a106a68ed4f9578570bc07ed1fce52d` 与标签内 blob 字节一致；
- `git apply --check` 在干净 v7.3 工作树上通过（8 行新增，0 删除）；
- 草稿为 `git format-patch` 标准 mailbox 格式。

## 外发前必须完成的人工步骤（Agent 不得代做）

1. 用户当次明确批准外发（R047）；
2. 替换 `FV DRAFT <fv-draft@example.invalid>` 为真实提交者身份与有效
   `Signed-off-by`，按内核 DCO 要求补充；
3. 先核查目标周期 master 与各 stable 分支现状：若 master 修复已进入正式发布，
   改写为 stable 回填邮件并加 `Cc: stable@vger.kernel.org`，引用上游修复提交；
4. 按内核补丁提交流程走 `bpf` 子系统维护者（`bpf@vger.kernel.org`）而非直发 LKML。
