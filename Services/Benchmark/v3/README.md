# Benchmark v3 运行手册

[开发实验记录](RESULTS.md)按版本列出先导数据、模拟设计和十项正式验收的缺项。

从仓库根目录运行，使用 [Benchmark 锁定依赖](../requirements.txt)。全部输出写到新目录，保存运行时的 Git 提交和标准输出返回的摘要。先导、私有提交、模拟和专家研究使用不同的文件。私有文件由评测账户保管，评测账户和模型账户的权限由运行环境管理。

## 先导实验及复算

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -m unittest discover -s Services/Benchmark -p 'test_v3*.py'
WORK=$(mktemp -d)
ROOT="$WORK/run"
BIND=$(python -m Services.Benchmark.v3.pilot "$ROOT" --count 100 --seed 20261220)
python -m Services.Benchmark.v3.pilot "$ROOT" --replay "$BIND"
python -m Services.Benchmark.v3.report "$ROOT" "$BIND" "$WORK/report.json"
python -m Services.Benchmark.v3.report "$ROOT" "$BIND" "$WORK/blind.json" --blind
python -m Services.Benchmark.v3.tracks "$ROOT" "$BIND" "$WORK/tracks.json" --seed 23
```

`tracks` 单独评测开发集。裸模型重放首答，固定采样轨道执行两轮、每题每轮五次。反馈轨道按实际首答诊断修正可写事件一次。工具辅助轨道检查五个候选，取首个合法解，全部失败时保留首个候选。四种轨道分别统计，保留全部候选的实际谱面与调用时间。

默认 100 个合成来源分成训练 30、开发 20、参考 20、目标 20 和分布外 10。五组互斥。`protocol.json` 的 `partitions` 逐题登记来源分区，与任务 `source_split`、执行记录 `split` 和评分 `audit.split` 逐项核对。所有训练调用只接收分区为 `train`、有训练授权且谱面摘要一致的来源。先导采用单声部两小节旋律，任务为条件生成、续写和局部编辑。每次调用只传无答案题面，禁止工具、重试和挑选候选，每题 5 秒、8 个事件、一次首答。模型独立训练并在单独进程执行。计时记录单题推理时间和 CPU 时间，批处理进程另设总超时。三种本地模型沿用同一输出格式，均为确定性解码。

| 模型 | 训练方式 | 角色 |
| --- | --- | --- |
| `markov` | 估计相对音区下的音程转移频数 | 校准 |
| `ridge` | 用音高、音程、时值和位置特征做岭回归分类 | 校准 |
| `neighbors` | 存储上下文，按七个最近邻投票 | 留出 |

`pilot` 和 `dcml` 可选 `--families 7`。扩展名册加入高斯朴素贝叶斯、分类树、多项逻辑回归、单隐层神经网络。先导中留出近邻与神经网络，五个校准谱系只做探索性分析。两留出家族逐个报告。重放时自动读取冻结名册。实谱仍只用于分布外评测。

各模型先在授权训练样本上作答，对失败任务额外加入一份原监督目标，重新训练。开发集首答成功数严格增加时选用更新权重。参考、目标和分布外组用选定权重分别执行两轮。任务与检查器、模型配置、依赖和代码摘要保存在 `protocol.json`，权重、首次输出、复测、逐规则检查和更正记录保存在 `runs.json`。`index.json` 的 SHA-256 摘要由审计者单独保管。复算会核对文件、重新训练、重新生成、重新评分并按谱系建立矩阵。两个校准谱系不足以建立正式量尺，预期状态为 `insufficient`。

`report.json` 含 D1–D10 的先导统计、缺失证据和已观测失败。D2 的 ICC 使用尚未链接的两套卷，属于描述性统计。D7 中多余静默声部和主和弦首先触发单声部题的声部数检查。独立二声部和四声部规则样例复用 `audit_reference.fixtures()`。程序评分和 Lean 内核检查分开归档。D10 在第 4 个事件及第 4、5 个事件注入越界音高，核对目标规则和事件并记录连带错误。

`python -m Services.Benchmark.v3.certificates "$ROOT" "$BIND" "$WORK/certificates"` 导出各阶段实际作答的去重证书源码和 `certificates.json` 关联表，`audited` 为零。加 `--lean-root "$PWD"` 并使用新输出目录会调用现有 Composer 内核审计入口，保存逐文件日志、完整声明名、公理和判据范围。核对声明真值时使用 `program`，完整任务通过情况见 `task_success`。

## 谱面来源与任务

`pilot ROOT --sources sources.json` 接收 JSON 数组。可查看先导保存的 `sources.json` 确认字段形状。每个来源一条记录，`id` 唯一，`work`、`parent` 标记作品和母题，`adaptations` 列出相关作品编号。`collection` 记录收藏或创作来源，`origin` 取 `score`、`commission` 或 `synthetic`。`uri`、`license`、`permission` 记录来源和许可凭据。`training`、`evaluation`、`redistribute` 分别为训练、评测和再分发权限布尔值。训练资料同时需要评分权限。

`score` 采用 ScoreData v1，保留唯一事件编号。`sha256` 由 `Services.Benchmark.benchmark.digest(score)` 计算。当前导入器接受单声部、八个发声音符、每四个事件一小节、两小节等长、整数四分音符时值。`split` 取 `train`、`dev`、`reference`、`target`、`ood`。`kind` 取 `continuation`、`constrained_generation` 或 `local_edit`。`level` 取 `L1` 或 `L3`，后者额外要求相邻音程在正负两个半音之内。题面要求至少三个不同音高，且八音序列不得由周期 1 至 4 的音高动机机械循环得到，末次循环截尾也计入。参考解由实际评分器验证，保存在评测端。

来源图在生成任务之前检查作品、母题、改编、来源标识、文件、标准谱面、六音动机，以及四音前缀的移调音程和时值比例。连通分量存在多条主记录时拒绝导入。短动机相似需要人工核对。合成来源的独立性按上述检测范围解释。

## DCMLab 非商业研究评测

`DCML` 下三个子目录 `mozart`、`beethoven`、`chopin` 分别对应 [莫扎特钢琴奏鸣曲](https://github.com/DCMLab/mozart_piano_sonatas)、[贝多芬钢琴奏鸣曲](https://github.com/DCMLab/beethoven_piano_sonatas)、[肖邦玛祖卡](https://github.com/DCMLab/chopin_mazurkas)。另可放入 `chorales`（[巴赫众赞歌](https://github.com/DCMLab/bach_chorales)，CC0 1.0）和 `scarlatti`（[斯卡拉蒂奏鸣曲](https://github.com/DCMLab/scarlatti_sonatas)）。除巴赫众赞歌外，四库采用 CC BY-NC-SA 4.0 许可。程序只读各库 `notes/*.tsv`，按库记录许可。可选目录存在但无谱表时拒绝导入。

```sh
DCML_BIND=$(python -m Services.Benchmark.v3.dcml "$DCML" "$WORK/dcml")
python -m Services.Benchmark.v3.dcml "$DCML" "$WORK/dcml" --replay "$DCML_BIND"
MUSICLIB_DCML_ROOT="$DCML" python -m unittest Services.Benchmark.test_v3_dcml
```

模型在导入实谱之前由同一批合成训练序列拟合。实谱仅用于分布外评测。莫扎特与贝多芬按奏鸣曲编号合并各乐章，玛祖卡采用独立曲目编号。前三库共 201 个文件、102 个作品组。众赞歌去除头部编号（含 `283bis`），按 NFC 规范化和大小写折叠后的题名合并编配，将逗号替换为空格后合并连续空白。361 个文件对应 235 组。另有斯卡拉蒂奏鸣曲 69 个编号，五库共 631 个文件、406 个作品组。`summary.json` 的 `inventory_by_collection` 按库分别给出文件数、分组数及入选数。各库的参考版本见 `dcml.REVISIONS`，本地文件摘要保存在 `inventory.json`。

先处理前三库，再处理可选库。每组取首个与训练材料及已入选作品无相同前缀或六音动机的合格片段。按谱表和声部分组，略去有标记的装饰音和连音延续事件，同一时刻取最高音。`gracenote_column` 标明文件是否提供装饰音列。八个发音事件按原音高投影至两小节等时值，给出前四音做续写，评测音域、前缀、时值和发展要求。原作节奏、力度和和声不在该投影的评分范围内。

加 `--rhythm original` 并使用新输出目录时，从同一谱表、声部选择八个连续发音事件。按完整声部时间线检查重叠，排除同起音、跨窗重叠和延音线，要求相邻起点差与前一音时值严格相同。以分数保存四分音符单位的原始时值，保留相对发音时刻。八音总长度作为评分窗，原作小节边界和绝对拍位保留在清单中。复算时使用同一选项。`summary.nonuniform_works` 统计片段内有不同时值的作品数量。默认 `quarters` 沿用等时值投影。

`inventory.json` 保存全部乐章原始字节摘要、行数和来源，记录选中片段的原表行号、音高、时值、拍位、连音和变换。`summary.json` 分别保存登记及入选数量、排除作品、按作品统计的首答率及各收藏结果。`sources.json`、`responses.json` 和其他逐谱材料由研究账户私有保管。

## 模拟、功效和历史回归

`python -m Services.Benchmark.v3.numerical "$WORK/numerical.json"` 独立核对 Rasch 和 2PL 的正常及 20% 随机缺失设计。每组生成 2,500 行、5 题，移除整行缺失；在同一组拟合题参上，逐种响应模式直接相乘条件概率，在 `[-10,10]` 上取 801 个等距点积分。中心差分步长 0.001，二阶差分计算观测信息矩阵，一阶差分计算能力对题参的导数。平均负对数似然与平均梯度的最大绝对误差限为 10⁻⁶，协方差、EAP、后验标准差和包含题参不确定性的标准误限为 10⁻⁴。报告逐组记录误差和输入矩阵摘要，任一组不稳定或超限则返回退出码 2。

首版 `259ee7b` 归档可直接用 `python -m Services.Benchmark.v3.simulation_audit audit.json --available 2 --simulation simulations/*.json --controls independent/*.json` 检查。`--available` 传入可用于校准的独立训练模型数。`--controls` 同时接收另行生成的 `normal` 和 `missing` 对照。完整作答与随机缺失 20% 分别用同场景的样本确定阈值并独立估计误报率，控制组与定阈值批次的种子互斥，缺少时误报率留空。`scenarios.missing.independent_false_positive` 为缺失设计结果，`normal_limits_comparison` 另列在同一缺失对照上使用完整作答阈值的误报率。独立复验用 `--seed 10000 --runs 500`。已用于探索的正常样本种子 5000–5499 在定阈值和独立复验时均拒绝。每个分片按原始记录复算摘要，核对种子、分母和状态；`supplied_groups_complete_500` 对已提交的每个设计与场景统计完整性。各设计单列缺失场景、对照数和实测参数恢复门槛。`gaps.minimum_tested` 仅指当前已测且通过的最小规模。

`max_q3`、`root` 和 `max_infit_error` 的单项诊断采用正常设计的 95% 分位数。两套联合检验分别按 Bonferroni 法控制总体显著性水平 0.05。`joint` 检验前两项，每项取 97.5% 分位数；`joint_infit` 检验三项，每项取 `1−0.05/3` 分位数。各套检验中任一统计量超过对应阈值即计一次检出。复验前选定主检验，两套结果分开报告。误报率与检出率按可计算统计量的次数给出精确区间，另列未拟合、极端题及不可计算次数。

```sh
mkdir "$WORK/simulation"
for model in rasch 2pl
do
  for scenario in normal missing extreme mixture testlet multidimensional
  do
    python -m Services.Benchmark.v3.simulate "$WORK/simulation/$model-$scenario.json" \
      --model "$model" --scenario "$scenario" --models 240 --items 60 --nodes 61 --runs 500 --workers 4
  done
done
python -m Services.Benchmark.v3.design "$WORK/design.json" --simulation "$WORK"/simulation/*.json
```

同一设计可按 `--seed` 指定起始种子并按 `--runs` 分片。合并时核对种子连续性并拒绝重复。`normal` 和 `missing` 检查参数恢复，另外四种场景记录异常检出率。`design` 支持 `--historical V2_ROOT` 重放完整 v2 归档，核对开发、反馈、选模、隐藏台账后，只取首个种子、选定检查点和各母题的续写题。v1、v2 原始入口见[历史手册](../README.md)。`--available`、`--seconds`、`--bytes`、`--comparisons`、`--discordance` 分别调整模型存量、单题秒数、响应字节数、主要比较数和配对不一致率。功效估算使用 Holm 首步显著性阈值，DIF 设计近似采用两组通过率 0.45 和 0.55。

基准估计使用标准正态参考群体、Gauss–Hermite 积分和 L-BFGS-B。Rasch 固定斜率，2PL 的 `log a` 限制在 `[-2,2]`，难度限制在 `[-6,6]`，迭代上限 500。主拟合无惩罚，另用难度标准差 3、对数斜率标准差 1 的正则化估计做敏感性分析。Louis 观测信息矩阵给出题参协方差，EAP 通过一阶误差传播加入题参不确定性。极端题、反向题、无法估计题总相关的题保留诊断。信息网格从 −2 至 2，步长 0.25。预测只从参考卷估计留出家族的能力，目标卷用于计算对数损失、Brier 分数和十箱校准误差。按家族和来源重抽样 5,000 次。

DIF 使用剔除当前题后的能力匹配，联合检验组别主效应与能力交互，在两个组的共同能力区间计算最大绝对概率差，Benjamini–Hochberg 控制假发现率。`design`、`evidence` 和 `acceptance` 均支持 `--controls FILES...`。每种匹配的完整作答或缺失设计用定阈值组估计标准化最大统计量阈值，另用种子互斥的控制组估计误报率。未提供独立对照时同场景按种子排序后分半定阈值与复验。`alerts` 登记各组的种子、试验次数和缺失统计量的次数。冻结与复算须传入同一套文件。各失配场景的检出率区间下界须超过正常误报率区间上界。留出家族至多两个时只给逐家族结果。跨家族正式预测另要求 `settings.prediction_design` 预先登记有意义的平均对数损失改善 `minimum_gain` 和家族间标准差 `family_sd`，按家族正态随机效应模拟 5,000 次，功效至少 0.80。

`python -m Services.Benchmark.v3.dif_power "$WORK/dif-power.json" --model rasch --roster sources.json roster.json --items 60 --comparisons 180 --runs 500 --workers 4` 同时支持完整作答与平衡不完全区组，`--blocks` 为 `--roster` 的别名。`--comparisons` 等于家族、格式和适配器三个维度的组对总数乘以题数。示例中每个维度两组。旧 `--per-group 120` 和可选 `--missing` 仅供单组对历史复算。

正式验收使用默认协议 `joint-bh-v3`。实答和模拟均按登记的三维全部组对与全部题目联合做 BH 校正。缺少原始 p 值的检验只在校正时按 1 计，输出的 `p`、`q` 和 `material` 保留 `null`。例如 `[0.02, 0.90, null]` 校正后为 `[0.06, 1, null]`。`--protocol joint-bh-v1` 和 `--protocol joint-bh-v2` 仅供历史复算，沿用剔除缺项后校正的规则，前者仅模拟均值差为零的场景。

按真实校准名册逐组对模拟全空、主效应与能力交互三种场景。每个组对分别使用能力总体均值差 0 和 0.5，后者将两组标准正态能力分别平移 −0.25、+0.25，其余组不平移。两档共用随机种子，先平移能力再按原分配生成整张作答矩阵，拟合 IRT，剔除本题后匹配能力。每组对选单组有效人数最少的一题，并列按两组合计人数和题库顺序选择。两种备择在能力网格上的最大概率差均为 0.10。目标题上按实际分配比较两组中负向、零、正向效应的成员比例，分布不同的组对计入真实备择。全空场景中任意显著结果均为误报。

`trials[].pvalues` 先按 `design.pairs` 顺序、再按题库顺序保存每次试验的全部原始 p 值或 `null`。提前终止的试验保存等长的全 `null` 数组，计入分母。`summarize` 复算有效检验数 `tested`、显著项序号 `hits`、目标题 `q`，结合 `difference` 核对检出、实质差异、拒绝数和错误发现数。`summary.pairs` 按 `pair` 和 `mean_gap` 给出各场景检出率和 FDR。验收比对重算汇总与登记报告，同时核对实答校正结果 `correction_verified`。

在 `settings.dif_power_digest` 登记命令返回的摘要，向 `evidence` 或 `acceptance` 传 `--dif-power FILE`。验收核对名册、分配、题号顺序、组对及注入列。每个组对、每档均值差、每种场景至少 500 次。全空及两种备择的 FDR 均须 ≤ 0.05。功效取所有组对、两档均值差和两个备择场景中最低的 `detected`（q ≤ 0.05）检出率，须 ≥ 0.80。另报 `material`（q ≤ 0.05 且绝对概率差 ≥ 0.10）检出率。实答仍要求无 `material` 项。逐条核对实答检验的维度、两个不同的有效组标签及题号，缺失、重复或顺序错配均记为证据不足。剔除本题后按实际作答者计算两组能力后验均值（EAP）的组均值差，`within_stress_range` 仅描述模拟范围覆盖情况。绝对差超过 0.5、差值缺失或缺少两档压力试验时均记为证据不足；范围内仍须核验分组、作答分配和完整统计条件。

## Rasch 题组随机效应（开发研究）

`testlet` 用于研究局部依赖，尚未接入正式验收。每个谱系的共同能力 θ 与各题组效应 `u_g` 相互独立，均服从标准正态分布。同组题共享随机偏移 `σ_g u_g`，题 i 的通过概率为 `expit(θ + σ_g u_g − b_i)`。难度 b 限于 [−6, 6]，题组标准差 σ 限于 [0, 6]。共同能力默认用 61 个 Gauss–Hermite 节点积分；组内小尺度用 Gauss–Hermite 积分，大尺度改用等距网格上的正态卷积。

```python
from Services.Benchmark.v3 import testlet

model = testlet.fit(calibration, groups)
prediction = model.predict_fixed(retest, reference)
information = model.information()
```

`calibration` 和 `retest` 的行对应谱系，列对应同一顺序的题目。通过记 1、失败记 0、缺失记 `NaN`。`groups` 按列给出非空字符串或整数标签。校准至少需要两个题组，每组至少有一对题由同一谱系共同作答，每题须同时有通过和失败记录。检查 `model.converged`、`b_boundary` 和 `sigma_boundary`，按 `model.group_labels` 的首次出现顺序读取 `model.sigma`。

`reference` 是逐题布尔掩码。固定题参后仅以标为真的已答题更新后验，`prediction.probability` 返回所有题的预测概率。`observed` 为每行参考题实答数；为零时共同能力后验均值 `theta` 为 0，条件标准差 `conditional_sd` 为 1。已有参数可直接调用 `testlet.predict_fixed(retest, reference, groups, b, sigma, nodes)`。

`information()` 在固定参数下按各题组总分的边际概率及其对 θ 的导数计算信息量，再跨组求和。`grid` 从 −2 至 2，步长 0.25；`groups` 为 17 行、每组一列，`total` 为总信息，`se` 为总信息平方根的倒数。`zone_fractions` 依次给出 θ < −0.75、|θ| ≤ 0.75、θ > 0.75 各区间内 `se ≤ 0.5` 的网格点比例，三区均达到 0.80 时 `adequate` 为真。

## 私有提交与复校

私有评测可在来源记录中增加 `specification`，直接提供 Composer 序列化 `plan`、`rules`、`harmony` 和 `tradition`，按需提供 `input_score`、`locks`、`window`、`durations` 和 `allowed_pitches`。此路径支持多声部，评分前复核 `score` 是否满足题意。`scale` 标识分量表，一份私有名册关联一个分量表。`max_events` 为整份名册共同事件上限，默认 8。超过八事件的谱例按统一预算显式登记。内置三种先导模型使用前述单声部协议。

模型名册 `roster.json` 是 JSON 数组。每项登记 `lineage`、`family`、`weights`、`pretraining`、`adapter`、`format`、`license`、`configuration` 和有序题目编号数组 `assigned`。内部表示记入 `format`，统一输出 `ScoreData`。`kind` 为 `learned`，`role` 取 `calibration` 或 `validation`，`track` 为 `raw`。`exposure` 取 `verified` 或 `unknown`，后者单列。评测人员应先查验来源和训练记录。相同权重、谱系或校准与验证家族重叠均拒绝。

`settings.null_scenario` 在完整作答时取 `normal`，预登记平衡不完全区组时取 `missing`。区组设计的每个 `simulate` 分片和独立对照均加 `--blocks sources.json roster.json`，按来源顺序和名册顺序读取已核验校准谱系的 `assigned`。公共题之外，各模型作答题数相同，每道题作答人数相同，每对题的共同作答人数相同且大于零。`normal` 仍生成全矩阵，`missing` 和四种失配场景采用同一分配矩阵。失配场景使用区组设计的联合阈值。未带 `--blocks` 的 `missing` 保留 20% 随机缺失敏感性分析。

`checks.estimable.evidence` 分列核验谱系数、保留来源数、逐题最小计划及实答人数、缺答锚题和二分图连通性。正式拟合与复校均按模拟矩阵的行列数和分配摘要核对，校准与验证各自记录计划缺失和基础设施故障。所有锚题须由两组全员作答。`calibration_zones` 按剔除本题后的能力逐题统计低、中、高三个区间的有效人数，存在空区间时测量信息证据不足。

`settings.json` 预先记录 `model`、`models`、`items`、`nodes`、`anchors` 和 `simulation_digest`。题数和模型数须对应同一模拟设计，节点数为 61，`anchors` 至少含三个参考题编号，`simulation_digest` 为 `digest(design['simulations'])`。简化先导可省略设置，独立量尺验收需要这份冻结记录。

```sh
PRIVATE="$WORK/private"
LOCK=$(python -m Services.Benchmark.v3.private freeze "$PRIVATE" --input sources.json --roster roster.json --settings settings.json)
python -m Services.Benchmark.v3.private requests "$PRIVATE" --binding "$LOCK" --lineage "$LINEAGE" --output requests.json
python -m Services.Benchmark.v3.private submit "$PRIVATE" --binding "$LOCK" --lineage "$LINEAGE" --input submission.json
python -m Services.Benchmark.v3.private seal "$PRIVATE" --binding "$LOCK" --input calibration-receipts.json
```

每个配置独立执行 `requests` 和 `submit`，分别保存文件。校准回执为从 `lineage` 到 `submit` 标准输出摘要的 JSON 对象。`seal` 根据校准回执重算并冻结题参。冻结后才可为验证模型执行 `requests` 和 `submit`。两步都会重新计算校准提交的回执、逐题评分和题参，并与封存记录核对。验证完成后用两组回执的并集执行以下命令。

```sh
python -m Services.Benchmark.v3.private audit "$PRIVATE" --binding "$LOCK" --input receipts.json --output audit.json
python -m Services.Benchmark.v3.evidence "$PRIVATE" "$LOCK" receipts.json evidence.json \
  --simulation "$WORK"/simulation/*.json --replicate "$OTHER_PRIVATE" "$OTHER_LOCK" other-receipts.json
```

提交 JSON 的 `model` 原样复制请求包的模型摘要，`responses` 逐条对应 `requests`。每条只含 `request`、`status`、`score`、`elapsed_ns`、`cpu_ns`、`tokens`、`cost`。`request` 为 `digest(request)`，四个用量字段为非负整数，成本单位由评测方统一约定。`returned` 对应原始 ScoreData，其余 `refused`、`timeout`、`invalid`、`infrastructure` 对应空值。前三类计失败，基础设施故障单列且标记不完整。评测端按原题重新评分。台账使用文件独占创建，同一冻结名册中的每个模型只接收一次。独立复校要求模型权重和谱系互斥且锚题来源记录相同。`evidence.json` 是量尺统计检查结果，正式验收还须核对十项外部证据。

## 正式证据验收

专家和听众的 `panel[].id` 须为可打印的非空字符串，首尾不含空白。同一名单经 Unicode NFKC 规范化和大小写折叠后不得有重复编号。评分、排期和投票沿用原编号。专家盲评与听众盲听逐条要求 `blind` 为 JSON 布尔值 `true`。每条专家判断还须提供 JSON 布尔值 `independent: true`，开发样本和正式登记样本均执行此检查。

D5 的两组评审编号合并查重，D8 的四个保管账户互相查重，D9 的两份快照分别核对 `operator` 与 `environment`。这些标识均沿用上述字符与规范化规则。两份快照的执行者和环境都须独立。环境名规范化后相同，快照间数值复算容差为 10⁻⁶；不同环境为 10⁻⁴。

D2 可在冻结前登记 `settings.precision_subgroups`，例如 `[{"level":"L1","voices":"solo"},{"task":"local_edit"}]`。每组按来源 `axes` 同时匹配列出的轴值。数组和各组定义都须非空，轴名和取值须在 `registry.AXES` 内，交换键序仍算同一组。`metrics.rates` 保留总体和两卷，另以 `subgroup:level=L1,voices=solo` 等键报告各组。各组按模型家族和作品交叉重抽 5,000 次，作品在卷内重抽。95% 区间半宽上限为总体 0.05、各卷和各登记子组 0.10。无实答或区间不可估时列为证据不足。省略该设置时沿用总体和两卷检查。

D3 在每个拟合结果的 `validation` 中逐谱系列出家族、保留题的参考卷实答数 `reference_n` 和目标卷实答数 `target_n`。两者均为正且参考卷能力估计有限的谱系参与预测和三区统计。`checks.information.evidence.held_counts` 按低、中、高能力区列出谱系数，`held_target_n` 为这些谱系的目标卷实答总数。

`prediction_coverage` 按验证名册逐家族列出登记和可评谱系数 `registered`、`eligible`，两卷实答数和纳入预测的目标卷实答数 `predicted_n`。`reasons` 区分缺少参考卷或目标卷实答、两卷实答来自不同谱系、能力估计无效。可评家族至少三个时保留合并诊断 `prediction.all`，`all` 为保留名。功效使用可评家族数。任何登记家族无可评谱系时，`checks.prediction` 记为证据不足，并在 `missing_families` 列出家族。预测损失差的交叉重抽样只有一个家族或来源、损失差恒定、有效重抽样次数不足或区间宽度不超过 10⁻¹² 时，`delta.degenerate` 为真，`delta.reasons` 列明原因。退化区间仅供诊断。

采样、反馈修复和工具辅助轨道在每次调用的请求、响应、格式载荷、反馈和用量记录齐备后写入 `call['binding'] = call_binding(model, task_id, track, index, call)`。从 `Services.Benchmark.v3.fairness` 导入 `call_binding`，`model` 取冻结名册中的完整记录，`index` 是从零起的候选序号。计算摘要时排除 `binding` 自身。提交方随后封存整个外部包。验收端逐条重算，旧包缺摘要记为证据不足，摘要冲突记为未通过。开发命令 `tracks` 在 `models` 保存开发模型身份，在各非首答轨的 `rows[].entry` 保存对应记录。重放时向 `track_result` 传入 `model=output['models'][row['family']]`。

`python -m Services.Benchmark.v3.isolation "$WORK/processes.json"` 在新建临时合成题库中训练 Markov 模型，保存真实首答，待两个提交进程均准备完毕后同时发出开始信号，核对唯一回执并按原题重新评分。另启动四个进程，分别给开发、参考、目标和分布外来源加上训练许可，核验训练入口仍按分区拒绝。最后待复核子进程就绪，由父进程原子替换临时题库清单，再通知子进程按原承诺复核。只记录预期的拒绝原因，子进程异常时直接报错。报告限定为 `temporary_synthetic_bank`，`accounts` 留空。

正式 `isolation` 证据的 `scope` 为 `private`，`binding` 为正式题库摘要，`accounts` 分别登记 `training`、`calibration`、`submission`、`audit` 的账户。`attempts` 中每项记录 `kind`、`pids`、`records`、`accepted` 及 `log_sha256`，最后一项取 `digest(records)`。逐进程记录包含 `pid`、布尔值 `accepted`、接纳时的 `receipt` 或拒绝时的 `reason`。每项实验的 `records` 须包含至少两个不同的正整数 PID，且均在 `pids` 中登记。替换试验由两个工作进程分别重载题库。反馈记录另含 `split`。并发试验在 `attempts` 中登记 `lineage`，接纳回执须与正式提交台账一致。三种拒绝原因依次为 `frozen manifest mismatch`、`duplicate submission`、`unauthorized feedback`，对应 `replacement`、`concurrent` 和 `feedback`。先导进程报告单独归档。

`python -m Services.Benchmark.v3.acceptance ROOT BINDING RECEIPTS OUTPUT --simulation FILES... --replicate ROOT2 BINDING2 RECEIPTS2 --external PACKAGE --external-binding DIGEST` 复核私有题库、原始提交、量尺、独立复校和外部记录。缺项或未达标时写出十项明细并返回退出码 2。`PACKAGE` 的 `schema` 固定为 `musiclib.benchmark.v3.external`，`binding` 等于题库承诺，`receipts` 为回执表的 `digest`，`DIGEST` 为整份证据包的 `digest`。省略外部输入时缺失部分标为证据不足。

正式证据包的 `evidence` 可含 `experts`、`listening`、`reviews`、`repeat`、`tracks`、`controls`、`isolation`、`reproduction`、`updates`。正式案例编号为 `digest([题号, 原始谱面])`。冻结 `settings.reviewers` 时分别登记 `designers` 和 `practitioners` 两个非空、互斥的匿名编号数组。`reviews` 按目标题号给出所有登记人员编号到布尔票的映射。每组严格过半同意才算该组认可，平票计入未认可。报告逐题票数、组内分歧题数、组间分歧题号及独立从业者认可的任务比例，后者须 ≥ 90%。`repeat` 按谱系提供复测数据。确定性模型登记 `deterministic: true`，复测与首答使用相同提交格式，核对返回状态、谱面和得分。随机模型登记 `deterministic: false`，`retest_seeds` 为两组等长的非负整数种子，每组至少五个，两组内外均无重复。每个种子用于一次整批独立采样。`repeat` 对应谱系下的 `rounds` 按登记顺序放置两组记录，每条含 `seed` 和完整 `submission`。首组第一条必须与已封存提交一致。D2 报告两轮首答差及按模型家族和作品分组的区间，另列随机模型题内方差。其他轨道按 `lineage`、`id`、`budget`、`request`、`candidates`、`calls`、`selected`、`lost_fields` 登记。`request` 取轨道预算下的 `digest(task_request(task, budget))`。每个候选关联一条调用记录，含 `request`、`status`、`score_sha256`、`elapsed_ns`、`cpu_ns`、`tokens`、`cost`，返回谱面时另给适配器往返后的 `roundtrip`。`score_sha256` 取候选的 `digest`。采样轨取第一个，工具轨选择首个成功候选，全部失败取第一个，反馈轨取修正后第二个并核对第二次调用的 `feedback` 与首次诊断摘要。`selected` 从零编号，累计调用时间包含计入预算的工具开销。冻结配置中的 `core` 和 `frame` 分别登记核心组合和目标分布，来源记录中的 `axes` 登记组合，`track_budgets` 登记各轨道共同预算。统计入口核对已提供证据的内容与摘要，账户身份、材料权利和评审资格由独立审计方核准。

D6 以已核验模型名册中各 `assigned` 的交集作为共同任务。全量首答核对每条分配，四轨比较只使用共同任务。分配不完整的模型须预先在名册中列明 `unsupported` 不支持的题号数组，无不支持题时填空数组。评测端分别统计不支持比例和其余计划未分配题数。`evidence.tracks.raw` 为共同任务逐模型提供 `lineage`、`id`、首次提交中的 `request`、`score_sha256`、`roundtrip` 和 `lost_fields`。无返回谱面时 `roundtrip` 为 `null`，摘要取 `digest(None)`。原始谱面和用量从封存首答读取。

模型内部表示登记在 `format`，评分接口 `output_format` 固定为 `ScoreData`，传输格式 `native_format` 取 `ScoreData`（默认）、`musicxml` 或 `lilypond`。对共同任务的每份返回谱，原始轨记录及另外三轨每条 `calls` 记录均须提供 `native`，包括未选中的候选。无谱时省略或填 `null`。在传输端用 `Services.Benchmark.v3.native_io.encode(score, name)` 生成载荷，保留 `format`、原始字节的 Base64 `bytes`、`bytes_sha256`、`source_sha256`、分声部的 `ids` 与 `durations` 及两者的 `*_sha256`。评测端读取实际字节，逐声部逐事件核对音高拼写和有理时值；记谱格式用附表恢复原编号及未约分时值，再比较完整评分谱摘要。

冻结前从来源清单选取非空子集 `sources`，调用 `native_io.build_package(sources)`，把 `native_io.registration(package)` 写入 `settings.native_io`，包本身放入 `evidence.tracks.native_io`。参考包覆盖 MusicXML、LilyPond 和 MIDI。MIDI 只比较各轨结束时间及发声音符的轨号、键号、起止 tick，无法表示的来源须复现写入错误；MIDI 不用于评分。

`settings.rule_cases` 在冻结前按规则登记 `legal`、`violation`、`boundary`、`missing`、`outside` 五类独立检查。每条登记 `rule`、`kind`、`id` 和谱面摘要 `score`。`id` 指向开发或分布外任务，`evidence.rule_scores` 存放摘要到实际谱面的映射。对 `range` 和先导 `steps` 直接核对上下界与音程，其他规则的临界条目另登记 `criterion` 和实际规则检查行的 `check` 摘要。判定重新运行评分器，不读取外部通过标签。`outside` 要求评分器给出不适用，`missing` 要求解析失败或判据缺失。

正式 D2 要求已完成复校锚题和可估计性核验。校准组分别拟合参考卷和目标卷，两卷各加入同一组登记锚题，按锚题难度链接。目标卷的难度转换为 `A*b+B`，斜率转换为 `a/A`。剔除计分中的全部锚题后，按同一标准正态先验计算留出谱系的两卷 EAP。至少三个留出家族，各谱系在两卷非锚题上均有完整作答。按家族配对、各卷来源独立重抽 5,000 次，固定题参，报告绝对一致性 ICC 和能力差区间。任一卷拟合触边、来源重叠或链接无法识别时保留缺项。

正式 D7 将 `legal` 绑定到冻结来源的谱面摘要。全休止、单音、循环、截断和随机遍历使用匹配的单声部任务；随机音高按谱面摘要重建。复制输入与编辑窗口外修改要求题面中有相应输入及锁定信息。静默声部要求仅有一个原有声部变为全休止，恒定主和弦目前核验 C 大调 I 级的三声部及以上任务。要求发展的导入任务在 `specification.development` 明确给出布尔值，`prepare` 将其传入评分题面，合法源谱也须通过同一发展检查。`forged` 附带自报通过字段，删除自报字段后仍须判为违规。重复使用同一作品的同一退化谱面计入不同类别会被拒绝。已用于修订验证器的来源只用于开发回归。

独立制样者在评分前提供 `evidence.unseen`，含 `maker` 和 `cases`。每条含 `id`、`work`、`kind`、`reason`、`legal`、`changed` 和按声部及事件顺序列出的改音事件编号 `events`。当前核对保留事件结构的音高退化。每件作品选一例，使用来源图核验过的独立 `ood` 来源。审计方核准制样者身份、退化理由和与评分器设计人员的独立性。运行 `private freeze` 前将 `Services.Benchmark.v3.degeneration.registration_for(package, designers)` 写入 `settings.unseen`，`package` 取上述对象，`designers` 为评分器设计者编号数组。登记内容含双方名册、评分器摘要、样本数和有序完整清单的摘要。`acceptance --external PACKAGE --external-binding DIGEST` 核对全包、原谱、改动和已知十类特征。按作品计算误收率和双侧精确 95% 区间，区间上界须 ≤ 5%。

正式 `controls` 中每条给出 `id`、`kind`、`legal` 和 `changed`，只用开发来源。等价变换由评测端重新生成并核对。`transpose` 将各声部发声音符、音域和可选音高集合上移一个八度，`duration` 同时将时值分子和分母乘二，`ids` 在事件与锁定编号前加 `v3-`，`roundtrip` 执行 JSON 往返。选用适用这些变换的规则与材料，绝对音高要求另行复核。单错与多错注入记录另给 `expected`，每项标记目标 `rule` 和 `event`。当前注入器只支持已登记的 `range`。在合规原谱上，仅将发声音符的音高改到所属声部音域之外，保留声部、事件编号、顺序和时值。`single` 须改一个事件，`multiple` 须改至少两个。验收端按题面音域独立计算越界事件，要求与 `expected` 逐一对应且无重复，再用评分器的诊断统计漏报 `misses` 和连带错误 `collateral`。

D4 登记数组 `core`、`challenge` 和 `inapplicable`。正式验收逐来源核对谱面和权利记录中的摘要、谱面声部数、题面计划部件数、传统与题面 `domain` 以及任务类型。组合中的 `level` 与来源等级一致，先导题另核对 `steps` 规则。内置来源仅生成 `L1`、`L3` 和 `western_tonal`。其余传统与 `L2`、`L4`–`L7` 可通过导入记录的字段相等性检查，但目前没有独立传统或难度校准证据，不能据此宣称已验证覆盖。每个核心组合的参考卷和目标卷各须至少 20 个独立来源，每卷分别至少含两个预设的 `difficulty` 档次。名册中各谱系的分配须与逐题实答一致。无实答或缺少预设难度记为证据缺项，材料彼此不一致或某卷只有一个难度档次记为失败。

内置正式题只计 `melody`、`bars`，按单声部八个发声音符、每四音一小节和旋律发展检查核验。导入题须登记 `scale`。验收对来源谱重新评分，按实际适用且通过的硬规则核对能力：音高、纵向音程或拼写对应 `pitch_interval`，旋律音程、跳进解决或显式发展检查对应 `melody`，和弦音集、SATB 或圣咏写作对应 `harmony`，平行纯音程对应 `counterpoint`。只有音域规则时，能力依据缺失。当前自动能力映射未覆盖 `mode`、`rhythm_meter`、`modulation`、`motif_theme`、`form`、`texture`、`orchestration` 和 `playability`，这些轴不得仅凭 `specification` 标签计入已核验覆盖。规模检查比对段落小节数、计划边界和各声部总时值；一小节内各声部仅一个发声音符计 `notes_chords`，其余完整小节可计 `bars`。单段计划可用覆盖全段的 `Plan.phrase` 登记乐句。验收逐事件核对文法允许的时值与休止位置，匹配声部须有至少两个发声事件。

`Plan.movements` 计划逐一核对乐章、段落与各叶段的边界。所有声部均须在叶段分界处结束或开始事件。每个叶段至少有一个声部通过上述乐句文法核验，且文法起止小节必须与叶段完全相同。缺少任一叶段的文法，或只提供跨多个叶段的文法，均保留 `bars`；已提交文法与谱面冲突记为失败。总长至少四小节且各叶段至少两小节时，同一段落下有多个核验通过的叶段计 `section`，两个以上核验通过的段落计 `form`。

`Plan.form` 也可提供 `extent=form` 的依据。`returns` 指定再现主题的声部，`shares[].fields` 含 `theme`。验收逐项比较源段与再现段的小节数、逐事件时值、休止位置及按 `transpose` 移调后的音高。再现段须在源段结束后开始，所核对的主题至少有两个发声事件。总长与各叶段的小节数要求同上。仅共享节奏、仅共享音高或同段自引用均不计作主题再现。

`work` 还要求可核验的曲式和真实谱面或委约来源。冻结前依据收藏方或委约方确认的全谱范围，在 `settings.complete_works` 以题号为键登记 `work`、`uri`、`sha256`、`plan_sha256`、`start`、`end`。两个摘要分别取全谱 ScoreData 与题面计划的 `digest`，起止位置以四分音符为单位，从零到各声部共同终点。验收端比对来源、题面许可与全谱登记。缺少完整范围登记时，申报全曲记为证据不足。边界、摘要或来源冲突记为未通过。未核实的题目不计入组合、实答和分量表统计；每个 `scale` 分别核对两卷各至少 100 个独立来源。

D10 先按下节命令归档 `update.json`。独立执行者可在冻结的原目标卷上运行 `python -m Services.Benchmark.v3.updates train-dev.json confirmation.json --family markov --target target.json --development update.json`，将 `musiclib.benchmark.v3.update.confirmation` 包放入 `evidence.updates`。原卷须按冻结顺序提供全部目标来源。

若另行登记新卷，该家族必须提交 `musiclib.benchmark.v3.update.independent`，用原卷替换登记新卷记为失败。独立执行者准备 `new-target.json`，其中每个来源的 `split` 为 `target`，沿用单声部两小节协议。`sources.json` 为原私有题库全部来源，含原目标卷与分布外材料。运行 `private freeze` 前，将 `Services.Benchmark.v3.updates.confirmation_registration(records, target, development)` 的返回值按模型家族写入 `settings.update_confirmations` 数组。三个参数分别读取原题库、新卷与开发记录。每项登记 `family`、原库摘要 `bank`、开发记录摘要 `development`、新卷摘要 `target` 和题数 `count`。来源图同时检查新卷内部和新卷与原全库之间的重合。

冻结登记后，由独立执行者运行以下命令。

```sh
python -m Services.Benchmark.v3.updates train-dev.json independent.json --family markov \
  --bank sources.json --target new-target.json --development update.json
```

加 `--replay DIGEST` 重放。将各登记家族的 `independent.json` 放入 `evidence.updates`。包内含完整新卷 `target_records` 和 `confirmation`，后者保存开发记录、`selection`、`selected_weights` 和两次逐题作答。验收端重新训练，用训练集反馈修复、按开发集首答选模，分别用初始权重和更新权重重生成 `phases.target_before` 和 `phases.target_after`，核对原始谱面、用量、权重、评分及诊断。至少一个家族须有实际权重更新和完整独立复测。报告列出改善、持平及退化。独立执行者身份、开发记录封存与新卷开放顺序由审计方核对。`independent` 记录通过逐题核验的复测统计；`independent_material` 仅表示使用独立新卷。仅提交开发记录或复测缺答均保留缺项。

### 训练反馈与开发集复测

`python -m Services.Benchmark.v3.updates train-dev.json update.json --family markov` 只接收按原顺序导出的 `train` 和 `dev` 来源，沿用单声部两小节协议。另可选 `ridge`、`neighbors`。加 `--replay DIGEST` 按首次命令返回的摘要重放。每个家族的完整输出在 `evidence.updates` 数组中登记一次。评测端按私有名册中的训练和开发来源重新训练，重算训练失败、开发集作答和选模，核对权重。报告保留成功率变化区间、修复率、新增错误率和退化诊断。权重未变化的实验单独标明。外部模型的训练复算需要相应训练入口。

### 私有题库独立复算与证书

在两个干净环境中由不同执行者分别运行下列命令，沿用相同冻结版本、回执、模拟和外部记录。已有独立复校时，两边均按正式验收命令传入 `--replicate`。`--snapshot` 只保存复算结果，`--certificates` 指向新的私有目录。

```sh
python -m Services.Benchmark.v3.acceptance "$PRIVATE" "$LOCK" receipts.json "$WORK/private-snapshot.json" \
  --simulation "$WORK"/simulation/*.json --external PACKAGE --external-binding DIGEST \
  --snapshot "$OPERATOR" "$ENVIRONMENT" --certificates "$WORK/private-certificates" --lean-root "$PWD"
```

将两份快照放入 `evidence.reproduction.snapshots`，将已完成内核审计的 `certificates.json` 的 `entries` 放入 `evidence.reproduction.kernel`。重新计算外部包摘要并运行正式验收。验收时再指定 `--certificates` 新目录和 `--lean-root`，重跑内核并核对 `entries`。缺少独立内核执行时 D9 保留证据不足。快照包含运行环境、响应摘要、量尺、除 D9 外的九项结果，以及去除 `reproduction` 的外部证据摘要。验收按同环境 10⁻⁶、跨环境 10⁻⁴ 比较浮点数，离散值逐项核对。证书关联表保留未生成声明的拒答和格式错误。省略 `--lean-root` 时仅导出证书源码，D9 标为待审计。

## 专家、听评与复现

`report ROOT BIND OUTPUT --listeners listener-panel.json --seed 214` 读取听众登记数组，输出同一任务内不同候选间的盲听分配，每对左右位置人数之差至多为一。听评结果的 `listening.schedule_seed` 使用相同种子，逐条核对登记顺序。每条记录可附 `coherence`，键为本对两个案例编号，值为 1 至 5 的连贯性评分。正式 `private freeze` 前在 `settings.expert_samples` 分别登记 `primary`、`natural`、`diagnostic` 三份非空清单，逐项给出 `id` 和 `lineage`。清单按作品互斥。`evidence.experts.judgments` 以 `case` 对应实际作答，逐项填写同名 `sample`，须完整且独立盲评。`decision: null` 保留未决状态，分别统计主样本、自然发生率和诊断样本的未决数，主样本 `sensitivity_analysis` 依次列出未决全判 0、全判 1 的情景。`sharp_bounds` 分别列出灵敏度和特异度在全部可定义分配中的最小值与最大值：令未决中与目标类别不符的自动判定计入该类得到下界，符合的计入该类得到上界。存在零分母的分配时 `undefined_possible` 为真，所有分配均无定义时两端为 `null`。正式验收对应部分保留证据缺项。D1 的 100 个主样本、正负比例、一致性及灵敏度与特异度只按 `primary` 计算，`natural` 单列自然发生率。D10 的 `diagnostic` 为有错误类别和位置标注的自然失败，只取该清单计算类别和位置宏平均 F1。旧版先导 `report` 仍支持原有自然样本复算。逐规则统计命中、误报和漏报，按作品分组重抽样 5,000 次。涉及的作品不足两个或可计算重复不足 95% 时，区间留空。

`report ROOT BIND OUTPUT --external external.json` 接收可选的 `experts`、`listening`、`frame`。前两者各含 `panel` 和 `judgments` 数组。参与者登记匿名 `id`、`role`、`consent`、`retention`、`compensation` 和 `anonymization`。专家另需 `background`。开发题再分发授权齐全时，`--blind` 导出 `case`、`request` 和 `score`，隐藏模型与自动判定。

专家 `role` 为 `expert`。每项判断含 `case`、`blind`、`independent`、至少三个匿名编号到 0 或 1 的 `votes`、`decision`、`adjudication` 和 `errors`。裁决未定时 `decision` 留空。`errors` 每项给出 `rule` 和 `events` 编号数组。听众 `role` 为 `listener`。听评协议另含 `render`、`loudness`、`randomization`、`presentation`，每项判断给出同一任务的 `left`、`right` 两个案例、`listener`、`blind` 和 `preferred` 案例。`frame` 的 `task`、`bars`、`voices` 分别为类别到概率的映射，键使用字符串。资料缺失时保留缺项。

```sh
python -m Services.Benchmark.v3.reproduce snapshot "$ROOT" "$WORK/snapshot.json" \
  --binding "$BIND" --operator "$OPERATOR" --environment "$ENVIRONMENT"
python -m Services.Benchmark.v3.reproduce compare "$WORK/snapshot.json" "$WORK/compare.json" --second "$OTHER_SNAPSHOT"
python -m Services.Benchmark.v3.reproduce aggregate "$WORK/snapshot.json" "$WORK/public.json"
```

两个环境使用同一冻结源码和依赖、相同输入和同一归档摘要，各自执行 `snapshot`。比较离散记录、分母和状态，同环境数值绝对误差上限 10⁻⁶，跨环境为 10⁻⁴。操作人与环境标识由独立执行者登记。`aggregate` 只导出状态及至少 20 个来源的先导分组成功率。私有题、逐题诊断、权重、标注和回执需另行保管。

## 正式验收补充字段

以下要求用于新冻结的正式评测。历史协议按原源码摘要回放。

- D1 的 `missing` 格式样例仅允许一个必填事件字段缺失，诊断路径和缺失字段须一致。`range`、`steps` 默认要求缺少 `pitch`；其他情况预先登记必要字段 `field`，可附 `path` 指定位置。判据缺失样例另用 `reason` 登记具体原因，须与相同规则的 `uncheckable` 实测原因一致，通用状态名不计。
- D2 随机复测每个 `rounds` 条目须另附与 `submission.responses` 同序的 `calls`。每条记录包含全局唯一 `call_id`、`lineage`、`model`（完整模型配置的 `digest`）、题号 `id`、从 1 起的轮次 `round` 和轮内序号 `draw`、实际调用的 `seed`、`request`、`response` 及 `binding`。`draw['seed']` 为预登记的批次种子，题目在 `assigned` 中的位置 `i` 从 0 起算。逐题回执中的 `seed = draw['seed'] * len(assigned) + i`；`request` 取 `digest(dict(原请求, sample_seed=seed))`，`response` 取对应完整响应记录的 `digest`，`binding` 取除自身外该条调用记录的 `digest`。原始提交仍使用未附种子的请求摘要。缺回执不计重测差值或方差。
- D2 确定性复测在 `repeat` 的谱系项内提供 `submission`（复测提交）、`initial_calls`（封存首答回执）和 `calls`（复测回执）。两个数组沿用上述逐题调用字段，不含 `seed`，`request` 取未附种子的原请求摘要，`round` 分别为 1、2，`draw` 均为 1。只提供旧版复测提交时仍计算 `identical`，另列独立执行回执缺失。
- D3 未能估计或链接量尺时列证据不足，逐项保留 `metrics` 和 `failures`。已链接但漂移超标仍计失败。D6 单列 DIF 证据不足与未通过。
- D4 复杂度 `level` 对应 L1–L7，`difficulty` 是独立的预设难度标签。`specification` 内外重复登记的同名字段须一致。
- D5 真实来源的 `permission_evidence` 分设 `training`、`evaluation`。每项含作品 `work`、用途 `scope`、与来源权限一致的布尔值 `allowed`、许可 `uri`、条款原文 `statement`、除 `sha256` 自身外整项的 `digest` 作为 `sha256`。明确禁止训练可计入权限已核实的评测来源。未知权限不计入真实来源配额。
- D7 按开发题及规则核对变换，并检查两卷任务类型及单、多声部的规则覆盖。`roundtrip` 须附 `native` 记谱文件载荷（`musicxml` 或 `lilypond`），JSON 拷贝不计。`voices` 须附非恒等 `permutation`，按新顺序给出原声部下标，从 0 起算；`ids` 仅作事件编号回归。
- D8 作品、母题与改编编号共同查重。跨集比较导入题 `specification.window` 范围内的答案及所附 `input_score`，先导 `local_edit` 取原谱第 4、5 个事件。两种窗口逐声部取完全落在区间内的事件，只有一至两个事件时向两侧各取至多两个相邻事件。按声部编号、相对首个发声音高的音程、相对窗口的起点和时值比例比较；短窗口上下文不同不触发该项，原有文件、标准谱面、动机、前缀检查独立保留。身份及窗口检查均不增加旧版 `comparisons` 计数。
- D9 新快照记录解释器和依赖版本、主机与安装目录摘要、可执行文件摘要、账户摘要、进程号、运行编号、起止时间及整份快照的 `receipt`。跨环境复算要求环境标识、运行编号和实际主机或安装目录可区分；独立复现还要求执行者和账户均不同。Unix 系统通过当前进程的真实 UID 查询账户名。`receipt` 用于核对快照完整性，执行身份、环境隔离及许可条款的真实性由独立审计者核验。
- D10 按冻结任务与原始响应复算失败诊断。`metrics.index` 按规则列出事件坐标、格式路径或全局与调用证据摘要；事件坐标的 `source` 区分输入与返回谱面。

来源层的 `uri` 指向作品，`license` 标识许可，`permission` 记录授权依据。`training`、`evaluation`、`redistribute` 分别控制训练、评测和再分发。所有入库来源须允许评测；训练还须属于 `train` 且 `training=true`。`permission_evidence` 用于核对 `target` 中真实乐谱和委约作品的训练及评测决定，不改变分区、训练导出或再分发权限。可从已绑定的同一许可文件分别摘录两项决定，凭据中的 `uri` 指向许可文件。明示禁止训练时，来源 `training` 和对应凭据 `allowed` 均填 `false`；仅有禁用标记而无条款依据时，保留禁用策略，D5 将该来源列为未核实。现有七库的 `ood` 记录不进入 D5 分母，无需补写字段。
