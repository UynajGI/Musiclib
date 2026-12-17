# Musiclib Benchmark

首版 SDK 为符号音乐生成模型提供版本化任务、独立谱面复核、训练数据导出、模型运行归档、训练检查点和分项分布指标。每份记录同时保存任务、原始响应摘要、适配器信息、预算和逐项证据。Composer 的 `Plan`、`verify_plan`、`generator_certificate` 与 `audit_generator` 是规则判定来源；任何响应中的自评分字段均不读取。

## 安装与验收入口

在仓库根目录、已安装 Lean 工具链的 Python 环境执行：

```sh
python -m pip install -r Services/IO/requirements.txt -r Services/Composer/requirements.txt -r Services/Benchmark/requirements.txt
python -m unittest discover -s Services/Benchmark -p 'test_*.py' -v
python Services/Benchmark/cli.py full-acceptance --tasks DATA/tasks.json --test-inputs private/test-inputs.json --profile Services/Benchmark/profile.json --train-sequences DATA/train-sequences.json --candidates RUN/train-candidates.json --out-dir RUN/full-acceptance
```

`--train-sequences` 接收至少两行的 JSON 数组，每行形如 `{"task_id":"train-1","pitches":[64,67]}`，题号须在授权训练清单中。初始检查点使用前半训练序列，更新检查点使用全部序列。两者在相同 dev 题面和预算下各生成一次，按通过数选模，平局保留初始检查点。`dev-report.json` 同时保存 Composer、随机域采样、越界负例及两个检查点的请求、响应和复核结果。`random_filtered` 单列至多 32 次采样的全部尝试。`checkpoint-comparison.json` 记录按来源组配对的区间与新增通过、退化题号。

单次报告入口为：

```sh
python Services/Benchmark/cli.py acceptance --tasks DATA/tasks.json --profile DATA/profile.json --candidates RUN/candidates.json --out RUN/acceptance-report.json
```

输入数据必须是版本化 JSON。任务字段参见 `schemas/task.schema.json`；Profile 定义主指标、调用预算、复现级别和统计策略；候选数组每项包含 `task_id`、`candidate`、可选 `candidate_id` 与 `format`。普通 Benchmark 只加载 train/dev，不接受 test task。`acceptance` CLI 的 `--tasks` 若包含任何 test task，会拒绝整份报告并以错误退出；需将 test 题另存为冻结输入，通过 `FrozenTestExecutor` 执行。逐题评分可用于开发集诊断，训练奖励和导出只接受有授权的 train 题。隐藏测试输入单独存为无 target 的 JSON，由 `load_frozen_test_executor` 加载；答案另存于隔离文件且不进入请求或评分输入。

## SDK 与判定

```python
from Services.Benchmark import Benchmark, audit_candidate, make_task
result = audit_candidate(task, candidate)
print(result.to_dict())
```

任务可传 Composer `Plan` 或其 `Plan.data`。计划字段和最终候选谱面分别留存，规则在候选最终状态上重新运行。结果区分解析/完成状态、规则判定层、覆盖、来源格式损失、反例、证书与审计回放。缺少可执行 Plan/声部身份或规则未产生适用检查时标记不可检查，不按通过处理。MIDI 投影固定 480 PPQN，保留轨号、通道、轨尾、声部顺序、音符和休止时值；轨内重叠时拒绝投影。音名拼写、和弦和段落结构无法从 MIDI 恢复，并列入损失报告。空谱、缺字段、静音、截断、锁定事件变化与范围外编辑均按失败处理。

当前直接映射的形式化检查项包括 Composer formal rule ID、`range` 和 `parallel_perfect`。其他任务规则必须由 Composer 报告产生对应证据；未映射规则会作为不可检查暴露，不能获得成功奖励。二值奖励只在谱面完整且每项硬条件已检查并通过时为 1。

## 任务、训练和运行

支持 `constrained_generation`、`continuation` 与 `local_edit` 三类任务；`source_group` 必须先分组再切分，语料审核拒绝来源组跨集合及输入谱近重复。语料须包含至少三个显式领域。每项任务必须含许可证 ID 与 `rights` 记录，逐项声明 `training_allowed`、`redistribution_allowed`、来源 URL 和内容哈希；`make_task` 默认将训练权与再分发权设为拒绝，训练清单、SFT、偏好和奖励导出会再次核验训练授权。材料许可由 `licenses.json` 维护。

`make_sft` 和 `make_preferences` 只接受训练集题目。偏好对使用相同任务的独立 Composer 结果；无差异不产出配对。`batch_reward` 保留候选编号、逐条结果、违规定位及奖励。`Benchmark.run` 仅接受常规 Benchmark 已加载的 train/dev 题目，归档完整请求、响应、哈希、适配器信息、时间、预算和逐谱证据；任何 test 题均拒绝。隐藏测试只能通过 `FrozenTestExecutor` 执行。`audit_candidate` 同样只接受 train/dev，直接传 test 题会报错。

`CallableAdapter` 提供进程内生成接口，`CommandAdapter` 以 JSON stdin/stdout 调用本地模型进程；两者接收相同请求并记录固定模型、配置摘要和时间预算。`Benchmark.run` 保留每次重试状态和响应哈希。`FrozenTestExecutor` 要求冻结清单含模型权重摘要、推理配置摘要和固定提交上限，并将尝试状态持久化到独立 ledger。执行器只返回总体成功数和比例，逐题原始响应、判定和证书写入隔离审计文件；`Benchmark.run` 不接受 test 题；`Benchmark.score` 只从 train/dev 题库按 ID 查找评分，未知 test ID 报错。`acceptance` CLI 遇到混入 test 的任务文件时会拒绝整份报告。`full-acceptance` 命令生成冻结清单与 dev 比较报告，test 提交仍通过上面的独立 SDK 入口运行。

以下代码由隔离执行进程运行。`adapter` 由审计方按冻结配置创建，返回内联 JSON 谱面。`full-acceptance` 将冻结清单写到独立题面所在目录。

```python
import json
from pathlib import Path
from Services.Benchmark import load_frozen_test_executor, markov_adapter

manifest = json.loads(Path('private/frozen-test-manifest.json').read_text(encoding='utf-8'))
run = json.loads(Path('RUN/full-acceptance/summary.json').read_text(encoding='utf-8'))
adapter = markov_adapter(run['selected_checkpoint'], manifest['configuration'])
executor = load_frozen_test_executor('private/test-inputs.json', frozen_manifest=manifest,
    adapter=adapter, ledger_path='private/test-submissions.json', audit_root='private/test-audit')
summary = executor.run()
```

审计方按台账记录的文件名核对归档摘要，复算逐题判定、成功数、分母与通过率：

```sh
python Services/Benchmark/cli.py replay-test-audit private/test-audit/hidden-test-1.json private/test-inputs.json --ledger private/test-submissions.json
```

`SymbolicMarkovModel` 是可重建的 CPU 符号音程序列模型，按训练材料拟合音程/音级条件的转移计数，权重以 JSON 检查点保存；生成过程不调用 Composer、不读取目标答案。`train` 与 `generate` 命令可用于基线以及真实材料训练流水线。它是可解释的轻量生成基线，不等同大型预训练模型。检查点比较采用任务配对、来源组为抽样单位的 bootstrap 区间。

## 格式和指标

MusicXML、MIDI 与 LilyPond 读取复用 `Services/IO/score_io.py` 解析器，规范谱保留声部顺序、拼写音高、有理时值和事件 ID；MIDI 原格式约束与损失报告见 [IO 手册](../IO/README.md#可交换的子集)。可选依赖按锁定版本安装。MusPy 描述统计、mgeval `pitch_range` 与 `total_used_pitch` 统计分别列出；后两者按上游定义由本仓库独立实现，第一乐器 100 Hz piano-roll 约定可由命令复算，并由负责人在固定提交 `1059c5a4c4128a15812376e2f62dce650e55cd96` 上交叉验证。任何一个指标都不替代 Composer 形式规则结论。

嵌入距离先用明确提供的训练序列拟合 PCA，再将生成与参考序列投影到同一个冻结空间后计算 Fréchet 距离；检查点哈希、训练样本数与降维器参数摘要写入报告。命令需显式传 `--train TRAIN_SEQUENCES.json`，输入应从 train 清单读取。编码器不载入外部 FMD/CLaMP 权重，避免未核实权重授权。`licenses.json` 明确登记本仓库实现、固定依赖、mgeval 验证边界和材料默认授权策略。

## 生成基线和统计

`baselines.py` 提供 Composer 解、任务声明音高域采样、越界音负基线和同一评分器过滤选择；符号 Markov 检查点提供独立生成基线。随机域采样只保证来自声明域，是否满足全部约束由 Composer 复核决定。运行列表应使用同一任务、解码次数与预算，保留全部原始响应，不混合 best-of-N 与单次结果。`evaluate_pair` 输出题目配对差值、重采样种子、95% percentile 区间。正式报告按任务、规则和领域分层，保存失败样本，不合并成总分。

## 当前实现边界

SDK、格式入口、策略接口、训练和报告结构已经落地。真实模型 API 连接器由适配器实现 `generate(request)` 与 `metadata()`；具体数据集内容、模型权重、外部运行预算与 218 验收产物由运行方提供。隐藏测试只返回提交编号、样本数、成功数和通过率。审计文件包含原始响应和可重算分数；`replay_test_audit(audit_path, test_inputs_path, ledger_path=ledger_path)` 从分开的无答案题面复算逐题分数并校验报告一致性。目标答案由数据管线存入独立目标库，不进入 test input、冻结请求或运行审计文件。运行方须用独立进程和文件权限隔离题库、台账与审计目录，向提交方只开放 `run()` 对应的服务接口。
