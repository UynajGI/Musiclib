# Math 模块与 API 索引

[全库理论与证明范围](../THEORY.md) · [聚合导入 `Math.lean`](../Math.lean) · [记谱对象](../Core/README.md) · [句法与作品](../Syntax/README.md) · [蓝图](../Blueprint/README.md)

`Math.lean` 是一组数学模块的聚合导入文件，并非所有 `Math/**/*.lean` 文件的完整 barrel。按需使用时导入表中给出的单个模块路径；各声明的完整类型、参数和定理陈述以 Lean 源码为准。模块 namespace 采用源码中的 `namespace` 声明，不能从目录名推断。

## 模块族与依赖

| 模块族 | 源码目录 | 主要 namespace | 核心用途 | 常见依赖 |
| --- | --- | --- | --- | --- |
| 音级集合论 | [`SetTheory`](SetTheory/) | `Musiclib.Math.SetTheory` | 音级集合、群作用、音程向量、组合性、傅里叶相关与铺砌 | `Core.Pitch`、Mathlib 的有限群/傅里叶工具 |
| 新里曼与变换 | [`NeoRiemannian`](NeoRiemannian/)、[`Transformational`](Transformational/) | `Musiclib.Math.NeoRiemannian`、`Musiclib.Transformational` | 三和弦作用、GIS、K-net、音列变换与多参数序列 | `SetTheory.Basic`、有限群作用、quiver |
| 调律与音阶 | [`Tuning`](Tuning/) | `Musiclib.Math.Tuning`、`Musiclib.Math.Tuning.Scale` | 素数限律、音分、等分律、音阶均匀性、调式和区间词 | `Core.Frequency`、`SetTheory.Basic`、自然数与实数分析 |
| 各地律制 | [`Global`](Global/) | `Musiclib.Global.*` | 希腊、中国、印度、阿拉伯与甘美兰音列的形式化实例 | `Tuning`、`Core.Pitch`、部分声学模型 |
| 节奏与节拍 | [`Rhythm`](Rhythm/)、[`Meter`](Meter/) | `Musiclib.Math.Rhythm`、`Musiclib.Meter` | 循环节奏、铺砌、拍号、分组、层、切分和节拍不协和 | `Core.Time`、部分 `Global.Indian` 与 `Transformational.TotalSerialism` |
| 和弦空间 | [`Geometry`](Geometry/) | `Musiclib.Math.Geometry.VoiceLeading` | 和弦空间、声部进行、路径、轨道距离和局部图册 | Mathlib 拓扑、有限匹配与群作用 |
| 声学 | [`Acoustics`](Acoustics/)、[`Sound`](Sound/) | `Musiclib.Acoustics.*`、`Musiclib.Sound.*` | 频谱、粗糙度、波动模态、传播、房间响应、听觉与音流 | `Core.Frequency`、`Core.Pitch`、声学数学库 |
| 演奏与信号 | [`Performance`](Performance/)、[`Modern`](Modern/) | `Musiclib.Performance.*`、`Musiclib.Modern.*` | 速度映射、演奏变换、序列、谱量化、随机过程和离散信号 | `Core.Time`、`Transformational`、`Acoustics`、`Expectation` |
| 认知与期待 | [`Cognition`](Cognition/)、[`Expectation`](Expectation/) | `Musiclib.Cognition.*`、`Musiclib.Expectation.*` | 调性距离、信息量、旋律期待、语料估计、预测与时间窗声群 | `Core.Pitch`、`Core.Time`、概率论及内部认知模块 |
| 地址与局部作品 | [`Topos`](Topos/) | `Musiclib.Math.Topos.*` | 具名对象、地址变换、时间窗层、递归和下降 | `Core.Pitch`、范畴论、函子与 sheaf 模块 |

## 按 API 选择导入

### 集合、音程与变换网络

| 源模块 | namespace / 主要声明 | 用途与依赖 | 导入 |
| --- | --- | --- | --- |
| `SetTheory/Basic` | `Musiclib.Math.SetTheory`；`T/I` 作用、音程向量、`IntervalVectorInvariant` | 十二音级集合基本操作；多数集合分类模块从此建立 | `Math.SetTheory.Basic` |
| `SetTheory/Forte`, `Cardinality`, `Orbits`, `Orders`, `Numbering` | 集合类计数、作用轨道和编号 | 分类、规范代表及编号对应；依赖有限集合与 `Basic` | `Math.SetTheory.Forte` 等单模块路径 |
| `SetTheory/HexachordalCombinatoriality` | 六音组合性判定 | 比较互补六音及序列配对；被十二音序列模块复用 | `Math.SetTheory.HexachordalCombinatoriality` |
| `SetTheory/Fourier`, `Triple`, `Compact*` | 有限群三阶相关、交换群铺砌、紧群重构 | 频谱条件下的相关反演；紧群证明按 `CompactMoments`、`CompactPairing`、`CompactTests`、`CompactSpectrum`、`CompactBijection`、`CompactTransport`、`CompactEvaluation`、`CompactSeparation`、`CompactUniqueness` 分层 | `Math.SetTheory.Fourier` 等 |
| `NeoRiemannian/*` | `Musiclib.Math.NeoRiemannian`；P/L/R、共同音、距离、对偶性、Tonnetz | 大小三和弦变换与音网；基础 API 可从 `Math.NeoRiemannian.Basic` 导入 | `Math.NeoRiemannian.*` |
| `Transformational/GIS`, `KNet`, `Holonomy`, `Spanning`, `Nets` | `Musiclib.Transformational.GIS`、`Musiclib.Transformational.KNet`；`gis_iff_simply_transitive`、路径标签和闭路复合 | 从局部边标签推导全图赋值；K-net 后续模块依赖前一层 KNet/holonomy | `Math.Transformational.GIS` / `Math.Transformational.KNet` |
| `Transformational/Serialism`, `AllIntervals`, `TotalSerialism`, `Messiaen` | `Musiclib.Transformational.Serialism`；`rowAction`、`forms` 与多参数 `Plan` | 十二音行变换、全音程行、多参数序列及有限移位 | `Math.Transformational.Serialism` |

### 调律、音阶与地区音列

| 源模块 | namespace / 主要声明 | 用途与依赖 | 导入 |
| --- | --- | --- | --- |
| `Tuning/Basic`, `FiveLimit`, `JustScale` | `Musiclib.Math.Tuning`；比值与素数指数坐标 | 有理频率比、五限音程和纯律音阶；`FiveLimit` 建立于 `Basic` | `Math.Tuning.Basic` / `Math.Tuning.FiveLimit` |
| `Tuning/Commas`, `Temperament`, `Fifths` | 调律映射、音差和五度闭合 | 比较相生路径与等音处理；调律映射依赖五限坐标 | `Math.Tuning.Commas` |
| `Tuning/EqualTemperament`, `Approximation`, `WeightedRanges` | 等分律、最近步、误差与权重范围 | 比较纯音程和等分格点；后两者建立在等分或 comma 模型上 | `Math.Tuning.EqualTemperament` |
| `Tuning/Scale`, `CyclicEmbedding`, `GeneratorSpectrum`, `IntervalWord`, `Myhill`, `Comparison`, `Modes`, `TwelveTone` | `Musiclib.Math.Tuning.Scale`；循环嵌入、间隔词、Myhill 与最大均匀性 | 周期音阶结构与调式比较；Myhill、Modes 等依赖 Comparison/音阶基础 | `Math.Tuning.Scale` 或具体模块 |
| `Global/Greek`, `Chinese`, `Indian`, `Maqam`, `Gamelan` | `Musiclib.Global.*`；地区音列与节律模型 | 将文献或实测表编码为有限列和约束；依赖各自 imports 的 Tuning、Core 或 Acoustics | `Math.Global.Greek` 等 |
| `Global/Lu`, `Zheng`, `ZhuMeasure`, `ZhuCents`, `Carnatic`, `CarnaticEdges` | `Musiclib.Global.Chinese.*`、`Musiclib.Global.Carnatic` | 律名、宫调、朱载堉数值复算、母表及有向禁边 | `Math.Global.Lu` 等 |

来源定位、版本和取值约定见[各地律制 Sources](Global/Sources.md)。

### 循环节奏、拍号与层

| 源模块 | namespace / 主要声明 | 用途与依赖 | 导入 |
| --- | --- | --- | --- |
| `Rhythm/Basic`, `Bjorklund`, `Uniform`, `ScaleRotation` | `Musiclib.Math.Rhythm`；循环击点和最大均匀集合 | 均匀节奏、生成节奏与旋转 | `Math.Rhythm.Basic` |
| `Rhythm/MetricalPeriods`, `TilingOrbits`, `Replacement`, `Vuza`, `Minimum`, `Classification` | 周期、铺砌与 Vuza 卡农 | 精确覆盖、阶数下界/存在判据；分类与构造模块依赖前置周期结果 | `Math.Rhythm.Vuza` 等 |
| `Meter/Grid`, `Grouping`, `Subdivision` | `Musiclib.Meter`、`Musiclib.Meter.Signature`、`Musiclib.Meter.BeatGroups` | 拍号、拍位、分组与共同细分；`Grid` 直接依赖 `Core.Time` | `Math.Meter.Grid` |
| `Meter/Layers`, `LayerFamily` | `Musiclib.Meter` | 两层和多层相位、共同周期；`Layers` 依赖 `Grid`、`Global.Indian` 和 `Transformational.TotalSerialism` | `Math.Meter.Layers` |
| `Meter/Analysis`, `Syncopation`, `Dissonance` | `Musiclib.Meter`、`Musiclib.Meter.Accent` | 乐谱事件与网格对齐、切分和层间不协和；Syncopation 依赖 `Core.Ties` 和 Dissonance | `Math.Meter.Analysis` |

来源定位与拍号、起音和周期约定见[Meter Sources](Meter/Sources.md)。

### 和弦几何、声学与演奏

| 源模块 | namespace / 主要声明 | 用途与依赖 | 导入 |
| --- | --- | --- | --- |
| `Geometry/VoiceLeading`, `Matching`, `Geodesics`, `Paths`, `Pinned`, `Entries` | `Musiclib.Math.Geometry.VoiceLeading` | 圆周音高空间中的匹配、最短声部移动和允许固定/增删声部的路径；匹配模块使用 Hall 定理 | `Math.Geometry.VoiceLeading` 或所需子模块 |
| `Geometry/Shapes`, `OrbitDistance`, `Symmetries`, `Dyad`, `Stabilizer`, `Atlas`, `Basic` | `Musiclib.Math.Geometry.VoiceLeading.*` | 对称商、稳定子、二音边界和局部图册；依赖声部进行空间及群作用 | `Math.Geometry.Basic` 或具体模块 |
| `Acoustics/Roughness`, `Sethares`, `Criteria`, `Tails`, `Spectralism` | `Musiclib.Acoustics.*` | 谐波谱粗糙度、局部极小、尾部估计、判据与谱变换 | `Math.Acoustics.Roughness` 等 |
| `Sound/Modes`, `Waves`, `Orthogonality`, `Expansion`, `Stiffness`, `Oscillator`, `Resonance`, `VirtualPitch` | `Musiclib.Sound.*`、`Musiclib.Sound.Waves` | 弦/气柱、模态、傅里叶展开、刚度、振子、共振与缺失基频 | `Math.Sound.Modes` 等 |
| `Sound/Room`, `Propagation`, `Levels`, `Spatial`, `Scene` | `Musiclib.Sound.*` | 卷积、混响、传播、声级、双耳位置与场景 | `Math.Sound.Room` 或所需模型 |
| `Sound/Hearing`, `Masking`, `Timbre`, `Gain`, `Identification`, `Streams` | `Musiclib.Sound.*` | 听觉带宽、掩蔽、音色、包络、辨识与音流 | `Math.Sound.Hearing` |
| `Performance/Tempo`, `Groove`, `Breakpoints`, `Transform`, `Sampling`, `VectorField`, `Trajectories` | `Musiclib.Performance.*` | 谱时到演奏时映射、摇摆、变换顺序及连续轨迹 | `Math.Performance.*` |
| `Modern/Rows`, `Spectral`, `Chance`, `Tape` | `Musiclib.Modern`、`Musiclib.Modern.Tape` | 序列重排、谱量化/采样、有限随机过程及离散信号算子 | Rows → `Transformational.TotalSerialism`/`Tuning.FiveLimit`；Spectral/Tape → `Acoustics.Spectralism`；Chance → `Expectation.Xenakis` |

来源定位、量纲和测量条件见[Sound Sources](Sound/Sources.md)与[Modern Sources](Modern/Sources.md)。

### 认知、预测与局部作品

| 源模块 | namespace / 主要声明 | 用途与依赖 | 导入 |
| --- | --- | --- | --- |
| `Cognition/TPS`, `ModeLayers` | `Musiclib.Cognition.TPS` | 调性状态距离、可见层与观察分离性 | `Math.Cognition.TPS`；ModeLayers 建立在 TPS 上 |
| `Cognition/InfoTheory`, `Conditioning`, `Processing`, `Projection`, `Ensemble` | `Musiclib.Cognition.*` | 离散分布的信息量、条件化、合并/投影与集成 | 从 `Math.Cognition.InfoTheory` 起按需导入 |
| `Expectation/Implication`, `Rescaling`, `Segmentation`, `Response`, `Probes` | `Musiclib.Expectation.*` | 旋律期待评分、尺度变换、分段、延迟与探测音剖面 | Implication → Core.Pitch；Rescaling → Implication；Probes → TPS/Ensemble |
| `Expectation/Corpus`, `Xenakis`, `Integration`, `MarkedClock` | `Musiclib.Expectation.*`、嵌套 `Xenakis` | 语料计数/条件概率、泊松时钟、叠加和带音龄计数 | Corpus → Core.Time/InfoTheory；Xenakis → Corpus；Integration → Xenakis/TPS/Ensemble；MarkedClock → Xenakis |
| `Expectation/Prediction`, `ContextKeys`, `Derivations`, `FibreWeights`, `Inference` | `Musiclib.Expectation.Prediction.*` | 上下文模型、推导概率、纤维权重与推断 | Prediction 复用 Integration；同族模块依赖 Prediction/Processing |
| `Topos/Basic`, `Denotator`, `ModuleAddress`, `EmptyAddress` | `Musiclib.Math.Topos.*` | 具名形式、地址、半线性映射和空地址 | ModuleAddress → Denotator/Core.Pitch；EmptyAddress → ModuleAddress |
| `Topos/TimeSite`, `Forms`, `Coordination`, `CoordinationImage`, `Diagram`, `Descent` | `Musiclib.Math.Topos.*` | 时间窗层、相容族、标识像、程序图和下降 | Forms → TimeSite；Coordination → Forms/ModuleAddress；Diagram → CoordinationImage/Power；Descent → Forms |
| `Topos/Power`, `TerminalPower`, `Recursion`, `AddressWindows`, `OrbitDescent` | `Musiclib.Math.Topos.*` | 幂对象、递归解、地址窗口积及群作用下降 | Power → Denotator；TerminalPower → Forms；Recursion → Diagram；AddressWindows → Diagram；OrbitDescent → Descent |
| `Observation` | `Musiclib.Observation` | 观察映射存在唯一解码的充要条件 | `Math.Observation`；用于跨模型可辨识性 |

来源定位与文献版本见[Expectation Sources](Expectation/Sources.md)和[Topos Sources](Topos/Sources.md)。

## 入口与来源

- 聚合导入文件：[Math.lean](../Math.lean)。源码中未被该文件导入的模块仍可通过其单模块路径直接导入。
- Core 的音高、时间、事件及频率基元：[Core API](../Core/README.md)。
- 乐谱句法及其落地规则：[Syntax API](../Syntax/README.md)。
- 各模块的定理陈述应以对应 `.lean` 文件为准；地区律制、声学测量、心理实验、形式文献和现代作曲来源分别见上表的 `Sources.md` 页面。
