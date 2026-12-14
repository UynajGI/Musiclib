# Musiclib

Musiclib 用 Lean 4 定义乐谱、证明乐理命题，并在具体作品上检查分析和写作规则。库中既有任意阶节奏卡农的分类，也有只适用于指定谱本、律制或声部配置的结论。每条结论的适用范围由声明中的类型、量词和假设确定。

[全库理论与证明范围](THEORY.md) · [阶段 54 的证明结果](THEORY.md#阶段-54-的证明结果) · [蓝图导读](Blueprint/README.md) · [在线蓝图](https://uynajgi.github.io/Musiclib/) · [七项服务](Services/README.md) · [构建与复核](#构建与复核)

| 查阅目的 | 手册 | 源码入口 |
| --- | --- | --- |
| 表示音高、时值、声部、延音和反复，追溯原事件 | [记谱与演奏次序](Core/README.md) | [Core](Core.lean) |
| 查音集分类、律制、几何、节奏、声学、演奏、认知与形式语义的定义和证明 | [数学模型与定理](Math/README.md) | [Math](Math.lean) |
| 对照和声、复调、曲式、风格与谱本，检查同一份谱的不同分析 | [音乐句法与作品分析](Syntax/README.md) | [Syntax](Syntax.lean) |
| 查文献版本、语料来源、反例或独立审阅记录 | [来源与证据](THEORY.md#来源与证据) | [证明蓝图](Blueprint/src/content.tex) · [复核脚本](scripts/README.md) |

例如钢琴上的 C♯4 和 D♭4 对应同一个键，谱上的 C4 → C♯4 是增一度，C4 → D♭4 是小二度。[书写音高](Core/Pitch.lean)保留字母、升降和八度。导出 MIDI 后可以核对键号和起止时刻；要核对这两个音程的名称，还需回读带拼写的谱面。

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

[总入口](Musiclib.lean)导入三组正式模块。下表按问题跨目录选读，三份手册按主题列出各组的全部源码。只用一个模块时可按文件路径导入，例如 `import Core.Frequency` 对应 [Core/Frequency.lean](Core/Frequency.lean)，定义位于 `Musiclib.Core`。服务另行构建。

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

**先核对假设。** 以音阶为例，固定相隔的音级数，从不同起音量出实际音程。若对每种非零且不足一周的级距都恰好得到两种大小，音阶就满足库内的 Myhill 性质。[最大均匀性](Math/Tuning/Scale.lean)要求同一特定级距下的跨度彼此相差至多一，允许只有一个值。

| 查阅对象 | 例子 | 依据 |
| --- | --- | --- |
| 已证明的方向 | 对至少含两个音的循环音阶，Myhill 性质推出良构性。 | [定理 `wellFormed_of_myhill`](Math/Tuning/Myhill.lean) |
| 反例 | 在六等分的一周内选取位置 0、1、2。一级距有 1、4 两种大小，二级距有 2、5 两种大小。音阶含 3 个音，3 与 6 有公因数 3。 | [反例 `noncoprime_myhill`](Math/Tuning/Myhill.lean) |
| 逆向的充分条件 | 音数至少为二且与原周期互素时，良构性推出 Myhill 性质。互素条件排除了全等步长的情形。 | [定理 `myhill_of_wellFormed_coprime`](Math/Tuning/GeneratorSpectrum.lean) |

**再核对观察对象。** [巴赫四声部片段](Syntax/BachSATB.lean)要求在四条声部中找回同时发声的事件，[单声部归约](Syntax/Schenker.lean)只处理一条旋律。即使原谱不变，[同一处平行五度](Services/Validation/README.md#r003-的两个规则集)也会因规则集不同而分别得到软罚分或硬违规。查原谱位置时用[语料审计](Services/Corpus/audit/README.md)，查四部判据时用[句法手册](Syntax/README.md)。

**最后核对结论的单位。** [Vuza 最小阶](Math/Rhythm/Minimum.lean)和[全阶分类](Math/Rhythm/Classification.lean)回答存在性问题。[探测音预测](Math/Expectation/Probes.lean)对指定评分表计算误差；[逐听者与作品留出](Services/Corpus/README.md#听者刺激和作品留出)另列实验、分组和样本量。其他分支的[模型条件](THEORY.md#模型条件)和[已知反例](THEORY.md#已知反例)可分别查询。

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

下列归档保存研究目标和验收证据。按理论查阅请从[全库理论与证明范围](THEORY.md)进入；按网页章号查阅请从[蓝图目录](Blueprint/README.md)进入。

| 研究阶段 | 归档内容 |
| --- | --- |
| [0–5](PLAN.md) | 记谱对象、音级集合、变换、对位与原谱审计。 |
| [6–11](PLAN2-Review.md) | 声学、变换网络、曲式、各地传统、演奏与预期，见[蓝图第 7–12 章](Blueprint/README.md#声音变换与演奏)。 |
| [12–22](PLAN3.md#验收范围与记录) | 约定的理论部分完成 13/13，原计划验收 25/32。七项非理论工作已停止。 |
| [23–52](PLAN4.md) | 验收 130/130 项：121 项分支理论研究，5 项跨理论比较，4 项文献核对。 |
| [53](PLAN5.md) | 15 组理论问题的原命题、成立条件、反例及逐项验证记录。 |
| [54](PLAN6.md) | 调性和声与复调、申克分析与 GTTM、各地音乐传统的生成与识别。[验收记录](PLAN6.md#验收记录)按提交列出。 |

各阶段按自己的任务编号计数。阶段 23–52 的[编号索引](PLAN4-Index.md)、[原著对照](PLAN4-Sources.md#本版清单)与[源码验收](PLAN4.md#第二十五批与文献验收)仅涉及该阶段。查整库声明的验证方法，见[公理审计](scripts/README.md#检查定理用了哪些公理)与[蓝图引用检查](Blueprint/README.md#读一个条目核对一个证明)。
