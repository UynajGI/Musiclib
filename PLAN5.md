# Musiclib 阶段 53 计划（第五版）

阶段 53 的 15 组问题已全部验收。本页按编号列出声明和证明文件，并保留[原始命题](#命题与边界)、[验收条件](#每项验收条件)、[实施次序](#推进次序)与[范围界线](#范围界线)。逐项条件和反例见[理论手册](THEORY.md#阶段-53-的证明结果)，证明依赖见[第五版蓝图](Blueprint/src/p5.tex)。

53.4 在紧 Hausdorff 群上证明三阶相关重构：从相关相等恢复左平移时，仅要求第一个函数的傅里叶矩阵处处可逆；左平移保持三阶相关无需谱条件。

2026-12-14，以下两个提交均在 218 通过 `lake build Musiclib`、`scripts/audit_axioms.lean` 和重新渲染[蓝图](Blueprint/src/p5.tex)后的 `scripts/check_blueprint.lean`。检查范围为全库，完成组数按下表的数学命题计算。

| 提交 | 阶段进度 | 构建任务 | 正式模块 | 审计声明 | 蓝图引用 |
| --- | --- | ---: | ---: | ---: | ---: |
| `2a65932` | 14/15 | 4424 | 379 | 29372 | 3168 |
| `04a4383` | 15/15 | 4433 | 388 | 29599 | 3191 |

| 阶段项 | 主题 | 现有入口 | 完成记录 |
| --- | --- | --- | --- |
| 53.1 | 任意回跳的展开终止与原事件定位 | [JumpRules](Core/JumpRules.lean) | 已完成：`no_infinite`、`read_output`、`reaches_exit` |
| 53.2 | 循环音阶嵌入的整数提升与谱对应 | [CyclicEmbedding](Math/Tuning/CyclicEmbedding.lean) | 已完成：`projects_lift`、`spectrum_eq`、`original_examples` |
| 53.3 | 良构性、共同音程词与 Myhill 判据 | [生成链](Math/Tuning/GeneratorSpectrum.lean) · [共同词](Math/Tuning/IntervalWord.lean) | 已完成：`myhill_of_wellFormed_coprime`、`SameWord.myhill_iff`、`SameWord.wellFormed_iff` |
| 53.4 | 紧群函数的三阶相关重构 | [原命题与平移不变性](Math/SetTheory/CompactTriple.lean) · [重构](Math/SetTheory/CompactEvaluation.lean) | 已完成：`reconstruction` 证明 `Reconstruction`，与 `translate_preserves` 合为 `correlation_eq_iff_translate` |
| 53.5 | 有限交换群的频谱铺砌判据 | [AbelianTiling](Math/SetTheory/AbelianTiling.lean) | 已完成：`inversion`、`spectral_tiling` |
| 53.6 | 地址预层与时间窗解释的积比较 | [AddressWindows](Math/Topos/AddressWindows.lean) | 已完成：`comparison_iso`、`identifier_pair`、`projections`、`simple_pair` |
| 53.7 | 只在坐标同构下相容的局部下降 | [OrbitDescent](Math/Topos/OrbitDescent.lean) | 已完成：`glue_iff`、`normalized_iff`、`different_orbits` |
| 53.8 | 无保留音的删除与替换匹配判据 | [NoKeep](Syntax/Phrase/NoKeep.lean) | 已完成：`deletion_iff`、`replacement_iff`、`counted_iff` |
| 53.9 | 相邻花唱组之间的声调方向 | [MelismaTone](Syntax/Phrase/MelismaTone.lean) | 已完成：`adjacent_iff`、`distinct_observations` |
| 53.10 | 第三类 nota cambiata 五音许可 | [Cambiata](Syntax/Counterpoint/Cambiata.lean) | 已完成：`no_weak`、`no_treatment`、`two_directions` |
| 53.11 | 工尺借读与古琴合法指法的联合存在性 | [GongcheQin](Syntax/EastAsia/GongcheQin.lean) | 已完成：`solutions_iff`、`loan_conflict` |
| 53.12 | 卡纳提克上下行禁边与母表选择 | [CarnaticEdges](Math/Global/CarnaticEdges.lean) | 已完成：`allowedMothers_iff`、`direction_matters` |
| 53.13 | 合并领答击点下的唯一延迟判据 | [MergedResponse](Syntax/Traditions/MergedResponse.lean) | 已完成：`unique_merged`、`masked` |
| 53.14 | 连续三音指法评分与状态转移等价 | [状态转移](Syntax/Instruments/PositionChange.lean) · [三音窗](Syntax/Instruments/ThreeNoteWindows.lean) | 已完成：`scores_eq`、`zipped_eq`、`zipped_sum`、`two_windows` |
| 53.15 | 小数半音移调及音域对应 | [DecimalTransposition](Syntax/Instruments/DecimalTransposition.lean) | 已完成：`rangeEquiv`、`sound_integral`、`written_integral`、`band_integral` |

## 命题与边界

以下保留各项的原问题、输入范围及证据要求。

### 记谱与数学结构

1. **53.1** 给定谱段、初态、轮次和出口规则，所有转换（含无声转换）严格降低同一良基量。排除从初态出发的无限合法轨迹；逐个输出用 `Passage.read` 从原位置读回。要证明最大轨迹止于出口，还需非出口可继续。
2. **53.2** 取 `k ≥ 2, n > 0`，给定单射 `σ : ℤ/k → ℤ/n`，保持且反映三元循环序。选起点后构造严格递增整数列 `p`，满足 `p(j+k)=p(j)+n`。对每个 `0 ≤ i < k`，证明顺向距离 `δ(σ(u),σ(u+i))` 遍历 `u` 得到的集合等于 `span s j i` 遍历 `j` 得到的集合。模四的 `[0,1]` 与模六的 `[0,1,2]` 均须投影检验[定义 5.5](PLAN4-Chapters23-29.md#L113)。
3. **53.3** 两个同音数音阶按同一位置起读，以相邻步长的大小次序编号。若编号词相同，分别证明 Myhill 性质和良构性双向传递。另判定 `k ≥ 2` 时良构且 `gcd(k,n)=1` 能否推出 Myhill 性质。互素条件取原周期。
4. **53.4** [Kakarala 定理 2](PLAN4-Chapters23-29.md#L198)：紧群上 `r,s ∈ L¹(G,ℂ)`，`a(f)(u,v)=∫ conj(f(g)) f(gu) f(gv) dg`。若对每个不可约酉表示 `D`，矩阵 `∫ r(g) D(g)† dg` 可逆，且 `a(r)=a(s)` 在积 Haar 测度下几乎处处成立，求同一个 `x` 使 `s(g)=r(xg)` 几乎处处成立。反向单独证明，不加谱条件。
5. **53.5** 任意有限交换群 `G` 上每个元素恰有一个 `A × B` 中的有序和表示，当且仅当两集基数积为群阶，且每个非平凡特征处两指示函数的 Fourier 系数乘积为零。采用计数测度，包含非循环群。
6. **53.6** 固定地址 `A` 和时间空间 `X`。把预层 `F` 送到取值于 `F(A)` 的全函数层，给出两对子形式。核对二元积典范比较映射是否可逆，并检验标识与两投影的复合。见[49.3](PLAN4-Chapters45-50.md#L403)。
7. **53.7** 固定一个与窗口限制交换的群作用。二窗覆盖上的两份作品在交窗同轨时，判断严格相容代表是否存在，以及任意两组代表粘合后是否全局同轨。检验统一音级置换下三拍 `C–E–G` 与 `G–E–G` 的差异。

### 乐句、配写与演奏

1. **53.8** 对任意变换，纯删除 `m` 次匹配当且仅当起点不超过目标末端、窗长为零、`m` 等于源长且不超过预算。若无保留且含替换，删除、插入、替换次数为 `e,i,r`，要求窗合法、`e+r` 为源长、`i+r` 为窗长、`e+i+r` 不超过预算；逐个替换检验变换后的源音与对应目标音不相同。
2. **53.9** 从保序满射的相邻非空纤维取首首、末末、末首三种音高差，分别与独立语音输入比较升、平、降。见[组间观察](PLAN4-Chapters30-38.md#L37)。
3. **53.10** [第三类五音许可](PLAN4-Chapters30-38.md#L74)从强拍至下一强拍。同向级进、跳进三度，再反向两次级进；两个方向均核。第一、三、五音协和，第二音不协和。证明第二音后跳进与现有 `Weak` 的级进冲突。
4. **53.11** [整段借读](PLAN4-Chapters39-44.md#L469)固定参照音、调律、音区、频率比映射、调弦、初始指位及转接规则。全篇对同字选同一借字和读音，再按原顺序判断合法指法列是否存在。检验逐音可行但同字冲突的情形。
5. **53.12** 上下行禁边分表。命中母表且各列所有相邻有向边均许可，当且仅当有守禁的 `Daughter` 实现这两列。两列之间不加边。
6. **53.13** 已知领句 `P`、许可延迟 `D` 和合并观察 `U`。要求 `P ⊆ U`，再数 `D` 中使回答包含 `U ∖ P` 且不超出 `U` 的延迟。证明计数为一与唯一解等价，检查同起音被合并的歧义。
7. **53.14** 按 [Parncutt 等规则 4](Syntax/Instruments/Sources.md#钢琴与弦乐)，证明任意音高与指号列上完整三音窗与保留前两音及其指号的状态转移逐项同分，进而总分相同。少于三音时没有计分项。
8. **53.15** 将 [MusicXML 小数半音](PLAN4-Chapters45-50.md#L401)精确嵌入有理数，保留整数自然音级坐标和八度移调。证明正逆移调互逆、书写与实音闭音域双射，并与原整数接口比较。

## 每项验收条件

每项须同时满足以下条件：

1. 将原问题改写为 Lean 可表达的定义、定理或反例，注明量词、输入域、等价关系及必要假设。
2. 复用现有数学对象；有接口缺口时，先补一个有音乐解释且能独立复用的定义。
3. 对原断言完成双向证明，或给出反例并精确刻画成立范围。仅证明一个方向时明确拆成子目标，不把整项标为完成。
4. 在远端 218 或 GitHub Actions 编译，并由 CI 审计全部传递公理。标准传递公理限 `propext`、`Classical.choice`、`Quot.sound`。
5. 更新对应模块来源说明、本表进度与[全库理论手册](THEORY.md)，保留原计划、来源和未解决部分。

## 推进次序

- **A 记谱与离散数学：53.1–53.5。** 先处理有限状态语义、循环整数提升和有限交换群结果，再判断三阶相关的紧群推广需要补充哪些调和分析定义。
- **B 局部结构与句法规则：53.6–53.10。** 定义比较函子及等变粘合；随后处理编辑匹配、跨音节观察和第三类对位例外。
- **C 乐谱规则与演奏接口：53.11–53.15。** 联合两类演奏约束、给方向禁边加约束，形式化合并观察的可辨识条件，再核指法代价和小数半音坐标。

实施时，各组拆分为独立声明，同一接口由一名维护者负责。各批次在远程环境集成和验证；原命题出现反例时，按修正后的成立范围登记。后续研究沿用这些定义，例如 53.10 的 `no_weak` 定位第三类五音型与旧规则的冲突，[54.3](Syntax/Counterpoint/CambiataPassage.lean) 在整段检查中限定例外位置。其余后续结果见[阶段 54 验收记录](PLAN6.md#验收记录)。

## 范围界线

本阶段只覆盖 53.1 至 53.15。原始命题见[记谱与数学结构](THEORY.md#记谱与数学结构)和[乐句、配写与演奏](THEORY.md#乐句配写与演奏)。[模型条件](THEORY.md#模型条件)中的十类扩展、原典校勘、听者实验、原谱采集和独立人工审阅均不在本阶段范围内。阶段 12–22 原有七项非理论停止事项继续保持原状态。
