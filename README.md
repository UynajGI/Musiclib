# Musiclib

Musiclib 是用 Lean 4 编写的乐理形式化库，收录多种乐理体系中的定义、定理、反例和谱例。钢琴上的 C♯4 和 D♭4 对应同一个键，谱上的 C4 → C♯4 是增一度，C4 → D♭4 是小二度。[书写音高](Core/Pitch.lean)同时记录字母、升降和八度，比较键号时才舍去拼写。

[理论索引](PLAN4-Index.md) · [文献与证明范围](PLAN4-Sources.md#本版清单) · [蓝图导读](Blueprint/README.md) · [在线蓝图](https://uynajgi.github.io/Musiclib/) · [服务手册](Services/README.md) · [构建与复核](#构建与复核)

## 从一段四部终止开始

两份谱的女高音都唱 B4 → C5，男低音都唱 G2 → C3。只读外声部，两份都满足示例中完全正格终止的条件。把内声部也算进去，第一份的女低音从 F4 下行到 E4，第二份从 F4 上行到 G4。后者违反了题目所用的属七和弦七音解决规则。

构建后，在项目中的 Lean 文件里直接导入 [Musiclib](Musiclib.lean) 即可比较两份谱。

```lean
import Musiclib
open Musiclib.Syntax.Harmony Musiclib.Syntax.Harmony.Examples

#eval cadenceTask.accepts authentic
#eval cadenceTask.accepts wrongSeventh
#check inner_parts_matter
#check seventh_diagnosis
```

两个求值结果依次为 `true`、`false`。[题目与证明](Syntax/EnsembleChecks.lean)中的 `inner_parts_matter` 比较外声部与整谱的判定，`seventh_diagnosis` 给出第二份谱的全部七音违规，只有 F4 → G4 一处。[和声规则与谱例来源](Syntax/Harmony/Sources.md)说明所选写作规范。

## 按问题查理论

总入口依次导入 [Core](Core.lean)、[Math](Math.lean) 和 [Syntax](Syntax.lean)。只需要某个模块时，可以按路径导入。例如 `import Core.Frequency` 对应 [Core/Frequency.lean](Core/Frequency.lean)，定义位于 `Musiclib.Core`。服务另有入口。

| 研究对象 | 例子与条件 | 阅读位置 |
| --- | --- | --- |
| 记谱与时间 | 有理时值能精确表示三连音。顺次拼接多声部片段时，短轨补休止再进入下一段。 | [时值与乐谱](Core/Time.lean) · [逐轨解释](Core/AlgebraicScore.lean) |
| 集合、变换与和弦空间 | 十二音级的 4096 个子集按移调与倒影分成 224 类，含空集和全集。衡量声部移动还需指定八度和配对方式。 | [集合计数](Math/SetTheory/Forte.lean) · [三和弦变换](Math/NeoRiemannian/Duality.lean) · [最短进行](Math/Geometry/VoiceLeading.lean) |
| 律制、音阶与节奏 | 比较等分律要指定误差权重。循环节奏的均匀分布与多声部卡农的逐拍唯一覆盖是两个问题。 | [调律](Math/Tuning/WeightedRanges.lean) · [卡农分类](Math/Rhythm/Classification.lean) · [节拍](Math/Meter/Sources.md) |
| 和声、旋律与结构 | 从给定的音符顺序查动机和模仿，再检查各层归约是否对应同一时刻的原谱事件。 | [旋律与曲式](Syntax/Phrase/Sources.md) · [复调](Syntax/Polyphony/Sources.md) · [层次分析](Syntax/Analysis/Sources.md) |
| 谱本与演奏传统 | 先指定谱字表、调弦和版本，再比较音高、节奏位置与段落次序。 | [律制资料](Math/Global/Sources.md) · [东亚谱本](Syntax/EastAsia/Sources.md) · [旋法与合奏](Syntax/Traditions/Sources.md) |
| 声音、演奏与听觉 | 在有限谐波谱、正振幅、频带充分窄等条件下，指定谐波之比给出粗糙度的严格局部极小。 | [窄带定理](Math/Acoustics/Sethares.lean) · [声学](Math/Sound/Sources.md) · [配器与演奏](Syntax/Instruments/Sources.md) · [期待](Math/Expectation/Sources.md) |
| 现代写作与媒体 | 比较参数重排、风格条件、主题出现和画面同步所用的时间单位。 | [数学模型](Math/Modern/Sources.md) · [风格与媒体](Syntax/Styles/Sources.md) |
| 形式语义与跨理论比较 | 从局部音列拼接作品，或从观察结果反推原谱。不同分析合并后，最可能的读法可能改变。 | [形式与坐标](Math/Topos/Sources.md) · [跨理论](Syntax/Bridges/Sources.md) · [整谱选择](Syntax/TheorySources.md) |

## 怎样核对一条结论

以[音阶构造 25.1](PLAN4-Index.md#25-音阶构造调式与历史记谱)为例。固定相隔的音级数，从不同起音量出实际音程。若对每种非零且不足一周的级距都恰好得到两种大小，音阶就满足库内的 Myhill 性质。

| 查阅对象 | 例子 | 依据 |
| --- | --- | --- |
| 已证明的方向 | 对至少含两个音的循环音阶，Myhill 性质推出良构性。 | [定理 `wellFormed_of_myhill`](Math/Tuning/Myhill.lean) |
| 反例 | 在六等分的一周内选取位置 0、1、2。一级距有 1、4 两种大小，二级距有 2、5 两种大小。音阶含 3 个音，3 与 6 有公因数 3。 | [反例 `noncoprime_myhill`](Math/Tuning/Myhill.lean) |
| 待证方向 | 加上音阶音数与原周期互素的假设，能否从良构性推出 Myhill 性质？ | [原文、假设与依赖](PLAN4-Chapters23-29.md#最小待证陈述与依赖) |

原谱的判定也依赖选取的规则。可对读[巴赫四声部片段](Syntax/BachSATB.lean)和[单声部归约](Syntax/Schenker.lean)，或比较[同一处平行五度在两套规则下的结果](Services/Validation/README.md#r003-的两个规则集)。[命题索引](PLAN4-Index.md)可按研究对象查四册对照表和跨理论比较。

## 运行谱例与复核材料

| 用途 | 输入与输出 |
| --- | --- |
| [交换与刻谱](Services/IO/README.md) · [对位检查](Services/Validation/README.md) | 从带拼写与休止的乐谱导出文件，或指定两个声部与规则集，查违规时刻、事件号和罚分。 |
| [配写声部](Services/Synthesis/README.md) | 给出旋律与有限候选域，复核可行解。有限模板另可证明域内最优或无解。 |
| [合成与测量](Services/Audio/README.md) · [演奏视频](Services/Media/README.md) | 从频谱和时间曲线生成 WAV，或核对主题起音与播放帧。 |
| [原谱与语料](Services/Corpus/README.md) | 按[巴赫原谱位置](Services/Corpus/audit/README.md#原谱边界索引)查规则命中，按[版本与标注](Services/Corpus/audit/world/README.md)对读各地谱本、演奏和录音。 |
| [论文命题](Services/Formalization/README.md) | 从引文定位到形式命题，分别查内核回放与署名审阅。七个示例的人工审阅均为 `pending`。 |

## 构建与复核

[工具链](lean-toolchain)与 [Mathlib 配置](lakefile.toml)固定为 4.34.0。安装 elan 后，在构建环境的仓库根目录运行以下命令。默认目标构建数学库，`sorry` 警告按错误处理。

```sh
lake build
lake env lean --run scripts/audit_axioms.lean Core.Pitch Core.Time
```

第二条命令只审计列出的两个模块。首次构建可先[按导入列表获取 Mathlib 缓存](scripts/README.md#按导入列表获取-mathlib-缓存)，导入列表由 [mathlib_imports.py](scripts/mathlib_imports.py) 提取。[蓝图构建](Blueprint/README.md#本地构建)另需渲染网页并核对声明名。[服务手册](Services/README.md)列出外部依赖、原件与测试命令。[CI 工作流](.github/workflows/ci.yml)列出整库检查和发布条件。

## 范围与版本

| 研究阶段 | 归档内容 |
| --- | --- |
| [0–5](PLAN.md) | 记谱对象、音级集合、变换、对位与原谱审计。 |
| [6–11](Blueprint/README.md#声音变换与演奏) | 声学、变换网络、曲式、各地传统、演奏与预期，见蓝图第 7–12 章。 |
| [12–22](PLAN3.md#验收范围与记录) | 约定的理论部分完成 13/13，原计划验收 25/32。七项非理论工作已停止。 |
| [23–52](PLAN4.md) | 验收 130/130 项：121 项分支理论研究，5 项跨理论比较，4 项文献核对。 |

验收比例只统计各阶段选定的任务。查阅具体理论时，请对照[原著范围、模型条件与待证问题](PLAN4-Sources.md#本版清单)。[正式源码验收](PLAN4.md#第二十五批与文献验收)和[修订稿验证](Blueprint/README.md#读一个条目核对一个证明)分别记录。
