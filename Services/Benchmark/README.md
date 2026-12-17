# Musiclib Benchmark

首版 SDK 为符号音乐生成模型提供版本化任务、独立谱面复核、训练数据导出、模型运行归档、训练检查点和分项分布指标。每份记录同时保存任务、原始响应摘要、适配器信息、预算和逐项证据。Composer 的 `Plan`、`verify_plan`、`generator_certificate` 与 `audit_generator` 是规则判定来源；任何响应中的自评分字段均不读取。

## 安装与验收入口

在仓库根目录、已安装 Lean 工具链的 Python 环境执行：

```sh
python -m pip install -r Services/IO/requirements.txt -r Services/Composer/requirements.txt -r Services/Benchmark/requirements.txt
python -m unittest discover -s Services/Benchmark -p 'test_*.py' -v
```

发布验收的一条完整入口为：

```sh
python Services/Benchmark/cli.py acceptance --tasks DATA/tasks.json --profile DATA/profile.json --candidates RUN/candidates.json --out RUN/acceptance-report.json
```

输入数据必须是版本化 JSON。任务字段参见 `schemas/task.schema.json`；Profile 定义主指标、调用预算、复现级别和统计策略；候选数组每项包含 `task_id`、`candidate`、可选 `candidate_id` 与 `format`。训练任务批量评分仅接受 `train` ID。`dev` 仅可用于检查点比较；`test` 运行必须由 `Benchmark.run` 传入 `purpose=frozen_test` 的独立执行环境。

## SDK 与判定

```python
from Services.Benchmark import Benchmark, audit_candidate, make_task
result = audit_candidate(task, candidate)
print(result.to_dict())
```

任务可传 Composer `Plan` 或其 `Plan.data`。计划字段和最终候选谱面分别留存，规则在候选最终状态上重新运行。结果区分解析/完成状态、规则判定层、覆盖、来源格式损失、反例、证书与审计回放。缺少可执行 Plan/声部身份或规则未产生适用检查时标记不可检查，不按通过处理。MIDI 投影固定 480 PPQN；音符重叠时拒绝投影，因 MIDI 丢失拼写、声部身份和结构信息而缺失的检查能力单列记录。空谱、缺字段、静音、锁定事件变化与范围外编辑均按失败处理。

当前直接映射的形式化检查项包括 Composer formal rule ID、`range` 和 `parallel_perfect`。其他任务规则必须由 Composer 报告产生对应证据；未映射规则会作为不可检查暴露，不能获得成功奖励。二值奖励只在谱面完整且每项硬条件已检查并通过时为 1。

## 任务、训练和运行

支持 `constrained_generation`、`continuation` 与 `local_edit` 三类任务；`source_group` 必须先分组再切分，语料审核拒绝来源组跨集合及输入谱近重复。语料须包含至少三个显式领域。材料许可由 `licenses.json` 的字段逐项记录，训练权/再分发权默认拒绝。

`make_sft` 和 `make_preferences` 只接受训练集题目。偏好对使用相同任务的独立 Composer 结果；无差异不产出配对。`batch_reward` 保留候选编号、逐条结果、违规定位及奖励。`Benchmark.run` 归档完整请求、响应、哈希、适配器信息、时间、预算和逐谱证据。测试集在非冻结测试目的下拒绝运行。

`CallableAdapter` 提供进程内生成接口，`CommandAdapter` 以 JSON stdin/stdout 调用本地模型进程；两者接收相同请求并记录固定模型、配置摘要和时间预算。`Benchmark.run` 保留每次重试状态和响应哈希。`FrozenTestExecutor` 验证冻结的模型/配置摘要，只返回总体成功数和比例，逐题原始响应、判定和证书写入隔离审计文件；普通 `Benchmark.run` 与 `acceptance` CLI 都拒绝访问 test 题。

`SymbolicMarkovModel` 是可重建的 CPU 符号音程序列模型，按训练材料拟合音程/音级条件的转移计数，权重以 JSON 检查点保存；生成过程不调用 Composer、不读取目标答案。`train` 与 `generate` 命令可用于基线以及真实材料训练流水线。它是可解释的轻量生成基线，不等同大型预训练模型。检查点比较采用任务配对、来源组为抽样单位的 bootstrap 区间。

## 格式和指标

MusicXML、MIDI 与 LilyPond 读取复用 `Services/IO/score_io.py` 解析器，规范谱保留声部顺序、拼写音高、有理时值和事件 ID；MIDI 原格式约束与损失报告见 [IO 手册](../IO/README.md#可交换的子集)。可选依赖按锁定版本安装。MusPy 描述统计、mgeval `pitch_range` 与 `total_used_pitch` 统计分别列出；后两者按上游定义由本仓库独立实现，第一乐器 100 Hz piano-roll 约定可由命令复算，并由负责人在固定提交 `1059c5a4c4128a15812376e2f62dce650e55cd96` 上交叉验证。任何一个指标都不替代 Composer 形式规则结论。

嵌入距离先用明确提供的训练序列拟合 PCA，再将生成与参考序列投影到同一个冻结空间后计算 Fréchet 距离；检查点哈希、训练样本数与降维器参数摘要写入报告。命令需显式传 `--train TRAIN_SEQUENCES.json`，输入应从 train 清单读取。编码器不载入外部 FMD/CLaMP 权重，避免未核实权重授权。`licenses.json` 明确登记本仓库实现、固定依赖、mgeval 验证边界和材料默认授权策略。

## 生成基线和统计

`baselines.py` 提供 Composer 解、任务声明音高域采样、越界音负基线和同一评分器过滤选择；符号 Markov 检查点提供独立生成基线。随机域采样只保证来自声明域，是否满足全部约束由 Composer 复核决定。运行列表应使用同一任务、解码次数与预算，保留全部原始响应，不混合 best-of-N 与单次结果。`evaluate_pair` 输出题目配对差值、重采样种子、95% percentile 区间。正式报告按任务、规则和领域分层，保存失败样本，不合并成总分。

## 当前实现边界

SDK、格式入口、策略接口、训练和报告结构已经落地。真实模型 API 连接器由适配器实现 `generate(request)` 与 `metadata()`；具体数据集内容、模型权重、外部运行预算与 218 验收产物由运行方提供。隐藏测试执行器不包含训练评分导出接口；需要在独立进程/凭证和冻结清单上部署后执行外部验收。
