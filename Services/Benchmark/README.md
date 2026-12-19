# Musiclib Benchmark

首版 `symbolic-music-v1` 对受约束生成、续写和局部修改进行逐谱复核。输入采用 Composer `Plan` 与带事件 ID 的规范谱面。训练侧提供监督微调样本、偏好对和批量奖励。评测侧保存原始响应、程序检查、证书和投影损失，按开发集结果选择检查点，再独立执行隐藏测试。验收数据见 [第三阶段记录](../../PHASE3.md#实施记录)。

## 复现扩展实验

使用下节的 Python 环境，在仓库根目录执行。`run` 和 `public` 各自要求新目录。`public` 和 `replay-public` 可以独立完成公开训练、选模与复算。

```sh
python -m Services.Benchmark.study run study-v2
python -m Services.Benchmark.study replay study-v2
python -m Services.Benchmark.study public public-only
python -m Services.Benchmark.study replay-public public-only
```

`symbolic-study-v2` 使用 24 条授权合成训练旋律。开发集 12 个母题、隐藏集 6 个母题，各自派生双小节受约束生成、保留首小节续写、跨小节窗口编辑三题。三个领域分别检查旋律级进、C 五声音集与级进的组合、加法节奏与级进的组合。所有任务预先用 Composer 验证可行性。双声部和严格四声部另见 v1 试运行。

`public/registration.json` 固定种子 17、41、103，登记 Python 实现和版本、Benchmark 依赖清单及 Benchmark、Composer、IO 的运行源码摘要。源码及依赖清单按 UTF-8 读取，行尾统一为 LF 后计算 SHA-256。复算前核对版本指纹，出现 `study runtime version mismatch` 时按列出的文件或环境项恢复对应版本。

反馈训练将通过复核的新样本用于重训。三个种子各自使用同一批 24 条监督序列拟合初始 Markov 模型，再由初始模型对每道训练题采样一次。`batch_reward` 逐谱复核候选，只有通过复核且音高序列未重复的样本才追加到原训练集。更新模型从扩充后的训练集重新估计起始音和转移计数。每个种子目录保存两套权重、`feedback.json`、`updated-sequences.json` 和 `dev-report.json`。

三个独立种子在同一批 36 道开发题上重复实验，每个检查点共生成 108 次。每道题先计算三个种子下更新模型与初始模型的成功率之差，再以 12 个母题对应的来源组为抽样单位做 2000 次配对 bootstrap。同一母题派生的三道题随组一起抽取。`public/selection.json` 保存分层分母、改善与退化题及合计成功数，平局保留初始模型。随机单次和至多四次筛选单列，不参与选模。

私有进程在训练前独立抽取题库种子和题号，将预检清单的摘要交由父进程保存。提交和复算均核对此摘要。选模后只提交种子 17 的选定版本，台账限一次。公开 `summary.json` 保存预检清单摘要、选模摘要和隐藏集汇总。重试成功时按最终响应计分，保留全部调用记录。重试后仍有适配器错误时中止选模或将提交记为未完成。保留整个目录供 `replay` 重建训练反馈、重训并核对权重、逐谱复算开发集和隐藏集、核对台账及选模绑定。每次新运行重新抽取隐藏材料。进程隔离用于本地可信实验，外部部署须由独立账户保管 `private/`。本实验复核程序规则，Lean 内核审计另见下文。

## 复现试运行

重放 `15cd720` 和 `cd7b76e` 的 v1 归档时，使用提交 `cd7b76e` 的历史检查器及相应环境，在该版本的仓库根目录执行下方两条 `replay` 命令。将 `pilot` 替换为对应的归档目录。逐谱核对包含 `certificate` 和 `audit`，跨版本生成的证书差异会使复算失败。

在 218 的隔离目录中使用 `cd7b76e` 检查器复算后，`15cd720` 和 `cd7b76e` 两套归档的开发集均有 7/7 题与原记录一致，选模结果均为 `initial`，隐藏集均有 3/3 题与原记录一致。每套归档的 28 个文件在复算前后摘要均未变化。

新建试运行时，在仓库根目录执行以下命令。验收使用 Python 3.12、仓库指定的 Lean 工具链和已构建的 Musiclib。新环境先执行 `lake build`。`pilot` 和 `reference` 须使用新目录。

```sh
python -m pip install -r Services/IO/requirements.txt -r Services/Composer/requirements.txt -r Services/Benchmark/requirements.txt
python -m unittest discover -s Services/Benchmark -v
python -m Services.Benchmark.pilot run pilot
python Services/Benchmark/cli.py replay-dev pilot/reports/dev-report.json pilot/tasks.json
python Services/Benchmark/cli.py replay-test-audit pilot/private/audit/hidden-test-1.json pilot/private/inputs.json --ledger pilot/private/ledger.json
```

`pilot` 在本地 CPU 拟合音级和音程转移计数模型。初始检查点采用前 3 条授权序列，更新检查点采用全 6 条。两组权重在相同的 7 道开发题上各生成一次，按成功数选择，平局保留初始模型。预检用 Composer 构造可行解。脚本在独立进程中运行选定检查点，隐藏题仅允许提交一次。每次新建试验都会重新抽取测试节奏、前缀和编辑材料。重现某次测试应保留该次 `private` 目录并运行审计复算命令。

| 文件 | 内容 |
| --- | --- |
| `pilot/tasks.json`、`candidates.json`、`sequences.json` | 公开训练和开发题、带偏好对的训练候选、获准训练的有声声部序列 |
| `pilot/reports/training-manifest.json`、`training-data.json` | 训练题号、来源组、许可 ID、题目与导出内容摘要 |
| `sft.jsonl`、`preferences.json`、`batch.json`、`batch-metrics.json` | `reports` 下的训练数据、12 个候选的反馈、耗时和吞吐量 |
| `initial.json`、`updated.json`、`configuration.json` | 两个检查点及选模时使用的推理配置 |
| `dev-report.json`、`checkpoint-comparison.json`、`dev-replay.json` | 逐题归档与分层统计、配对差值及退化题、程序复算结果 |
| `sensitivity.json`、`distributions.json`、`pilot.json` | 敏感性对照、各系统分布指标、开发集与独立测试汇总 |
| `pilot/private/` | 无答案测试输入、冻结清单、提交台账和逐题审计文件，仅审计方可读 |

## 规则和证据

[规则目录](rules.json) 登记音域、旋律级进、C 五声音集、纵向音程和严格四声部解决音。节奏、总长度、声部及其他硬条件由题面中的计划定义。`verify_plan` 复查最终谱面，忽略模型自报分数与证书。`generator_certificate` 生成声明摘要。`audit_generator` 运行 Lean 内核与公理检查。`kernel_and_axioms_checked` 描述证明检查状态，命题真值见规则结果。严格四声部的 `chorale_checked` 验证组合判据。普通批量评分使用程序检查，未运行内核的记录保留 `pending_external_kernel_audit`。

```sh
python -m Services.Benchmark.audit_reference reference --mgeval-core /path/to/mgeval/core.py
```

使用 [mgeval](https://github.com/RichardYang40148/mgeval) 提交 `1059c5a4c4128a15812376e2f62dce650e55cd96` 的 `mgeval/core.py`。脚本先核对 [台账](licenses.json) 中的 SHA-256，再从语法树提取 `pitch_range` 和 `total_used_pitch`。省略该参数时只做 Lean 审计。`reference/kernel.json` 汇总五组正反例及已有八小节 Composer 作品。各例在同一目录保留任务、谱面、Lean 文件、日志和证据。`metrics.json` 保存五个真实 PrettyMIDI 样例和一维 Fréchet 解析对照。

## 自定义任务和模型

[任务](schemas/task.schema.json)、[谱面](schemas/score.schema.json)、[运行记录](schemas/experiment.schema.json) 及 [Profile](profile.json) 定义首版交换格式。`make_task` 接受 `Plan` 或其数据。硬规则至少要有一个适用实例。无适用实例记 `not_applicable`，信息丢失记 `uncheckable`。软偏好按预设权重单独计费。续写保留每个前缀事件，局部修改使用四分音符为单位的半开窗口，检查修改前后的起止位置及锁定 ID。

```python
from Services.Benchmark import Benchmark, audit_candidate, batch_reward

result = audit_candidate(task, candidate)
corpus = Benchmark(tasks, profile)
rewards = batch_reward(corpus, [{'task_id': task['task_id'], 'candidate_id': 'a', 'output': candidate}])
```

`audit_candidate` 和普通 `Benchmark` 仅接受 train/dev。`make_sft`、`make_preferences`、`batch_reward` 只接受获准训练的 train 题。空谱、截断及违反锁定条件记 0。MIDI 拼写丢失导致必需规则不可判时，批量接口返回 `update_allowed=false` 与 `reward=null`，原始复核结果留在 `evidence`。检查器异常或错误题面中止该次评分。偏好对排除不可解析、不可判和无差异的候选。

按作品及派生关系填写 `source_group`。语料检查拒绝来源组、来源 URI 或内容摘要跨集合，并比较带时值的声部片段。近重复阈值为 90%，滑动移调匹配从 4 个事件开始。训练和再分发授权分列，默认均拒绝。外部材料必须提供来源与内容摘要。完整验收检查全部领域是否与 Profile 一致，单域 SDK 可独立运行。

```sh
python Services/Benchmark/cli.py train pilot/sequences.json rebuilt.json --tasks pilot/tasks.json --candidates pilot/candidates.json
python Services/Benchmark/cli.py generate rebuilt.json generated.json --length 8 --seed 17
python Services/Benchmark/cli.py acceptance --tasks DATA/tasks.json --profile Services/Benchmark/profile.json --candidates DATA/responses.json --out RUN/acceptance.json
python Services/Benchmark/cli.py full-acceptance --tasks DATA/tasks.json --test-inputs private/inputs.json --profile Services/Benchmark/profile.json --train-sequences DATA/sequences.json --candidates DATA/candidates.json --out-dir RUN/reports
```

`acceptance` 的候选数组每项含 `task_id`、`candidate` 和可选的 `candidate_id`、`format`，每道题须有且仅有一份响应。`full-acceptance` 只接收训练候选，另用 `--tasks` 指定 train/dev 任务。序列数组每行形如 `{"task_id":"train-1","pitches":[64,67]}`，须与该题通过复核的有声声部逐音一致。初始模型用前半序列，更新模型用全部序列。命令写出开发集报告和冻结清单，独立提交由审计方执行。

`CallableAdapter` 在进程内调用，`CommandAdapter` 使用标准输入输出交换 JSON。两者接收相同的题面、规则、锁定条件和预算，返回内联谱面。`Benchmark.run` 按运行 ID 归档每次调用、重试、耗时、模型版本、配置和评分。每题预算 120 秒，适配器异常至多重试一次。进程内调用按返回后的累计耗时判定超时。提供 `usage.completion_tokens` 或 `usage.output_tokens` 时核验 4096 个令牌的上限。符号采样器直接输出事件。`compare-checkpoints` 接收两组运行记录及题号到来源组的映射，按题号、题目摘要和请求预算配对。该命令直接采用记录中的奖励，输出标记为 `unverified_reported_rewards`。需要逐谱复核的比较使用 `study replay`。

题面可通过 `input.allowed_pitches` 逐声部指定可写音符的 MIDI 音高集合，`input.durations` 指定各声部共用的时值序列。续写题可以给全谱时值或只给续写部分的时值。评分器从最终谱面复核这两项条件。SFT 导出保存评分时的规范谱面和事件 ID。

命令正常退出且输出非法 JSON 时，归档保留 `raw_stdout`，格式失败记零分，不重试。适配器多次异常退出时，开发集保存 `dev-incomplete.json` 并中止选模。隐藏测试将本次提交记为 `incomplete`，保留审计记录和已占用的提交次数。命令适配器的超时须与冻结预算一致。

`replay-dev` 从报告所在目录读取两套检查点、训练序列、`training-data.json` 和 `checkpoint-comparison.json`，核对训练摘要与配置，重新运行已返回结果的检查点并比对响应。请保留这些文件的相对位置。`compare-checkpoints` 要求两组运行记录包含相同推理配置及超时，并核对配置摘要。

## 隔离与统计

`full-acceptance` 由可信审计方运行。测试输入与报告分目录存放，执行器核对模型、配置、测试题摘要和提交上限，台账按提交加锁。`load_frozen_test_executor` 的调用示例见 [pilot.py](pilot.py) 中的 `submit` 分支。执行器只返回提交编号、样本数、成功数和比例。试运行使用独立子进程和私有目录。面向外部提交者部署时，题库、审计和台账须由独立账户管理，仅对外开放提交接口。

主指标的分母为全部预分配可行题。随机筛选轨道保存至多 32 次尝试，首个通过的候选入选，耗尽预算仍失败的题保留在分母中。区间按来源组做 2000 次配对 bootstrap，种子 0。主要比较为更新检查点减初始检查点，其他系统只作描述性对照。

分布统计使用可解析输出第一声部的有声音高，参考集为六条训练旋律。筛选轨道仅纳入选中输出，样本数记录在 `embedding.n_generated`。MusPy 和独立实现的 mgeval 统计分别报告音域及不同音高数量。符号 Fréchet 距离使用 12 维音程直方图和训练集拟合的 PCA，权重与摘要随结果保存。`metrics` 需要生成和参考序列数组，以及 `--train`、`--tasks`、`--candidates` 三项训练来源参数。格式约定见 [IO 手册](../IO/README.md)。
