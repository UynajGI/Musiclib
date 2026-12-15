# 数学模型与定理

[全部导入](../Math.lean) · [记谱对象](../Core/README.md) · [句法与作品](../Syntax/README.md) · [证明蓝图](../Blueprint/README.md)

`import Math` 导入数学库。只查特定声明时，按源文件路径导入模块，按声明所在的命名空间引用它。例如：

```lean
import Math.Tuning.Scale
import Math.Meter.Grid

#check Musiclib.Math.Tuning.Scale.myhill_iff_coprime
#check Musiclib.Meter.Signature
```

[音阶定理](Tuning/Scale.lean)要求 `2 ≤ k` 和 `MaximallyEven s`；在这两个前提下，`Myhill s` 与 `k.Coprime N` 等价。[拍号结构](Meter/Grid.lean)的命名空间是 `Musiclib.Meter`，与导入路径 `Math.Meter.Grid` 不同。

| 研究对象 | 主要命名空间（省略 `Musiclib.`） | 模块索引 |
| --- | --- | --- |
| 音级集合、三和弦、变换网络与音列 | `Math.SetTheory`、`Math.NeoRiemannian`、`Transformational` | [集合与变换](#集合与变换) |
| 频率比、调律映射与调式 | `Math.Tuning`、`Global` | [律制与音阶](#律制与音阶) · [各地律制](#各地律制) |
| 循环击点、节奏卡农与拍位 | `Math.Rhythm`、`Meter` | [节奏与节拍](#节奏与节拍) |
| 声部配对与和弦距离 | `Math.Geometry.VoiceLeading` | [和弦空间](#和弦空间) |
| 频谱、波动、声场与听觉线索 | `Acoustics`、`Sound` | [声学与听觉](#声学与听觉) |
| 演奏时间、序列与信号处理 | `Performance`、`Modern` | [演奏与信号](#演奏与信号) · [现代技法](#现代技法) |
| 调性层级、事件预测与随机声群 | `Cognition`、`Expectation` | [认知与概率](#认知与概率) |
| 有址坐标、局部作品与可辨识性 | `Math.Topos`、`Math.Observation` | [地址与局部作品](#地址与局部作品) |

## 集合与变换

### Musiclib.Math.SetTheory

[Basic](SetTheory/Basic.lean) 以 `Core.Pitch` 的十二音级为底集。`PcSet` 记录成员，`TI` 表示移调与倒影，`intervalVector` 记录六类音程的计数。`IntervalVectorInvariant` 证明同轨集合的向量相同，`ZRelationExists` 给出向量相同而不同轨的两集。`HexachordComplementTheorem` 比较六音集与其补集；要比较两条音列的前六位，导入 [Math.SetTheory.HexachordalCombinatoriality](SetTheory/HexachordalCombinatoriality.lean)。

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.SetTheory.Forte](SetTheory/Forte.lean) · [Cardinality](SetTheory/Cardinality.lean) | `ForteClassCount` 对全部 4096 个子集按移调与倒影取商，得 224 类，含空集和全集。`Cardinality.burnside` 按基数限制不动点计数。 |
| [Math.SetTheory.Numbering](SetTheory/Numbering.lean) | [Orbits](SetTheory/Orbits.lean) 指定群作用，[Orders](SetTheory/Orders.lean) 定义代表元次序。`catalog` 将次序与同基数分类结合，`z_pair` 比较一对 Z 关系集合。 |
| [Math.SetTheory.Triple](SetTheory/Triple.lean) | 依赖 [Fourier](SetTheory/Fourier.lean) 的指示函数 `pulse`。正阶循环群上，若第一集合的各阶傅里叶系数都非零，`triple_iff_translate` 给出三阶相关相等与相差平移的等价。 |
| [Math.SetTheory.AbelianTiling](SetTheory/AbelianTiling.lean) | `inversion` 恢复表示次数。`spectral_tiling` 在有限交换群上把唯一分解化为基数之积等于群阶，且非平凡特征处的系数乘积均为零。 |
| [Math.SetTheory.CompactEvaluation](SetTheory/CompactEvaluation.lean) | `CompactTriple.correlation_eq_iff_translate` 将三阶相关几乎处处相等与函数相差同一左平移（几乎处处）联系起来。 |

紧群证明从 [CompactTriple](SetTheory/CompactTriple.lean) 的相关核与傅里叶矩阵开始。[CompactMoments](SetTheory/CompactMoments.lean) 和 [CompactPairing](SetTheory/CompactPairing.lean) 提取积分、内积和三阶矩；[CompactTests](SetTheory/CompactTests.lean) 限制到有限维右平移不变空间构成的测试代数。[CompactSpectrum](SetTheory/CompactSpectrum.lean) 与 [CompactBijection](SetTheory/CompactBijection.lean) 给出卷积算子的双射性。[CompactTransport](SetTheory/CompactTransport.lean) 比较两个算子，利用 [CompactSeparation](SetTheory/CompactSeparation.lean) 和 [CompactUniqueness](SetTheory/CompactUniqueness.lean) 从共同取值点恢复平移量。

**来源与条件。** [第 26、29 章文献对照](../PLAN4-Chapters23-29.md)列出 Kakarala 的重构问题及 Kolountzakis 与 Matolcsi 的铺砌判据。紧群结论要求群为紧 Hausdorff 群、两函数均可积、第一函数在每个不可约酉表示处的傅里叶矩阵可逆。集合编号取决于库内次序；与某一印刷目录比较时还须固定版本。

### Musiclib.Math.NeoRiemannian

[Basic](NeoRiemannian/Basic.lean) 将 `Triad` 映到音级集合。导入 [Math.NeoRiemannian.Duality](NeoRiemannian/Duality.lean) 可用 `Triad.dualCentralizers` 比较两组置换的中央化子。[CommonTones](NeoRiemannian/CommonTones.lean) 检查 P、L、R 各自保留的两个音；[Distance](NeoRiemannian/Distance.lean) 的 `Tonnetz.shortest_path` 计算生成元距离。[Invariants](NeoRiemannian/Invariants.lean) 另处理带标记的置换。

[Math.NeoRiemannian.Lattice](NeoRiemannian/Lattice.lean) 依赖 [Realization](NeoRiemannian/Realization.lean) 与 [Tonnetz](NeoRiemannian/Tonnetz.lean)。`faceCounts` 统计三角面，`lattice_kernel` 给出音级标记的周期格，`flipFace_projects` 把格上的翻面投到音网。

**来源与条件。** [第 27 章](../PLAN4-Chapters23-29.md)对照新里曼理论。中央化子和 24 个三角面的结论取十二音级上的 12 个大三和弦与 12 个小三和弦，距离按所选生成元的步数计。

### Musiclib.Transformational

[Math.Transformational.GIS](Transformational/GIS.lean) 复用三和弦及循环节奏。`gis_iff_simply_transitive` 将广义音程系统与单传递右作用对应。[KNet](Transformational/KNet.lean) 定义有向路径标签；[Holonomy](Transformational/Holonomy.lean) 检查闭路复合；[Spanning](Transformational/Spanning.lean) 的 `KNet.Labels.Tree.exists_iff` 用根点和生成树检验能否给全图赋音。[Nets](Transformational/Nets.lean) 有自环及平行边算例。

[Math.Transformational.Messiaen](Transformational/Messiaen.lean) 对具有非零移调周期的音集按移调取商，`nontrivial_count` 在去掉空集与全集后得 15 类，`historical_distinct` 区分其中的七种调式。保留次序时，[Serialism](Transformational/Serialism.lean) 从六音组合性模块引入音列，[AllIntervals](Transformational/AllIntervals.lean) 检查相邻音程是否齐全，[TotalSerialism](Transformational/TotalSerialism.lean) 将位置置换分配给独立参数。

**来源与条件。** [变换网络文献](../PLAN4-Chapters23-29.md)与[序列及相位模型](Modern/Sources.md)分别说明群作用方向和行变换。网络可解性取决于所有边的标签；音集分类会遗忘音列的次序。

## 律制与音阶

`Musiclib.Math.Tuning` 把频率比、整数格上的调律映射和循环音阶分开表示。计算纯律音程用 [Math.Tuning.Basic](Tuning/Basic.lean) 的 `Ratio`；判断一个有序音阶的音程分布用 [Math.Tuning.Scale](Tuning/Scale.lean) 的 `Cyclic`、`span`。

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.Tuning.Temperament](Tuning/Temperament.lean) | [FiveLimit](Tuning/FiveLimit.lean) 用 `Exponents` 和 `steps` 表示五限格及步数映射。`quotient_torsion_free_iff` 联系子群饱和性与商群无挠性，`doubled_comma` 比较音差与其倍数。 |
| [Math.Tuning.Fifths](Tuning/Fifths.lean) | [EqualTemperament](Tuning/EqualTemperament.lean) 引入频率和等分步数；[Commas](Tuning/Commas.lean) 换算音分。`closes_iff` 检查五度圈的总偏差，`drift_free_iff` 复用网络闭路条件。纯律五声音阶见 [JustScale](Tuning/JustScale.lean)。 |
| [Math.Tuning.Approximation](Tuning/Approximation.lean) · [WeightedRanges](Tuning/WeightedRanges.lean) | `Closest` 允许最近步并列；`weighted_ranges` 比较纯五度和纯大三度的加权平方误差。 |
| [Math.Tuning.IntervalWord](Tuning/IntervalWord.lean) | [CyclicEmbedding](Tuning/CyclicEmbedding.lean) 的 `spectrum_eq` 联系循环距离和整数跨度。[GeneratorSpectrum](Tuning/GeneratorSpectrum.lean) 的 `wellFormed_iff_uniform_or_myhill` 证明良构等价于各相邻步长相等或满足 Myhill 性质。`SameWord` 比较对齐起点后步长间的大小和相等关系。 |
| [Math.Tuning.Modes](Tuning/Modes.lean) · [TwelveTone](Tuning/TwelveTone.lean) | 前者依赖 [Comparison](Tuning/Comparison.lean)、节奏周期及有限移位，区分调式旋转与移调。后者给出十二音级中七音和五音最大均匀集合各自唯一的移调类。 |

**来源与条件。** [第 24、25 章](../PLAN4-Chapters23-29.md)对照调律与音阶定义。生成链判据要求音数 `k ≥ 2`。对周期 `N` 的最大均匀音阶，`Scale.myhill_iff_coprime` 在 `k ≥ 2` 时给出 Myhill 性质与 `k`、`N` 互素的等价；[Myhill](Tuning/Myhill.lean) 的 `noncoprime_myhill` 给出放宽最大均匀条件后的反例。比较等分律误差时须指定权重和参加比较的阶数。

## 各地律制

`Musiclib.Global` 的子命名空间按各自的音级表计算音程或调式。[Math.Global.Greek](Global/Greek.lean) 与 [Indian](Global/Indian.lean) 复用正频率比；[Chinese](Global/Chinese.lean) 与 [Lu](Global/Lu.lean) 计算五度相生和新法密率；[Zheng](Global/Zheng.lean) 限制正音主音；[ZhuMeasure](Global/ZhuMeasure.lean) 和 [ZhuCents](Global/ZhuCents.lean) 分别处理截位与音分误差。

[Math.Global.CarnaticEdges](Global/CarnaticEdges.lean) 在 [Carnatic](Global/Carnatic.lean) 的母表归属条件上增加分方向的禁行音对。`allowedMothers_iff` 刻画可用母表。[Maqam](Global/Maqam.lean) 用 `Mode.join` 拼接格点音列；[Gamelan](Global/Gamelan.lean) 分开处理实测调律与声部互补。

**来源与条件。** [各地律表与谱本](Global/Sources.md)列出律名、原点、排列方向、上行与下行、测量单位及版本。相同音级集合可以指定不同的主音或不同的方向限制。

## 节奏与节拍

### Musiclib.Math.Rhythm

[Math.Rhythm.Basic](Rhythm/Basic.lean) 借用循环音阶的最大均匀性描述击点。[Bjorklund](Rhythm/Bjorklund.lean) 的 `word_maximallyEven` 从分组输出证明该性质。[MetricalPeriods](Rhythm/MetricalPeriods.lean) 计算周期，[ScaleRotation](Rhythm/ScaleRotation.lean) 比较取整公式与分组结果的循环切点。

[Math.Rhythm.Vuza](Rhythm/Vuza.lean) 的 `Tiling` 要求每个拍位恰有一种 `a + b` 表示，两个加数分别取自节奏和进入时刻集合。`canon72` 给出两个非平凡且均无非零平移周期的因子。[TilingOrbits](Rhythm/TilingOrbits.lean) 比较仿射轨道；[Replacement](Rhythm/Replacement.lean) 检查替换后的覆盖与周期。

| 导入模块与结论 | 证明依赖 |
| --- | --- |
| [Math.Rhythm.Minimum](Rhythm/Minimum.lean) 的 `least_vuza_order` 给出最小阶 72 | [Clique](Rhythm/Clique.lean) 验证搜索，[SmallOrder](Rhythm/SmallOrder.lean) 检查候选因子，[Palettes](Rhythm/Palettes.lean) 组合排除证书。 |
| [Math.Rhythm.Classification](Rhythm/Classification.lean) 的 `exists_vuza_iff_not_goodShape` 给出存在判据 | [GoodOrders](Rhythm/GoodOrders.lean) 定义六类阶数；[Dilation](Rhythm/Dilation.lean)、[Rank](Rhythm/Rank.lean)、[PrimeFactor](Rhythm/PrimeFactor.lean)、[Slices](Rhythm/Slices.lean)、[StandardPeriods](Rhythm/StandardPeriods.lean)、[Uniform](Rhythm/Uniform.lean)、[FourFactors](Rhythm/FourFactors.lean)、[Mixed](Rhythm/Mixed.lean) 分析周期因子。 |
| [Math.Rhythm.DeBruijn](Rhythm/DeBruijn.lean) 的 `exists_vuza_of_not_goodShape` 构造其余阶数的实例 | [CompositeBlocks](Rhythm/CompositeBlocks.lean) 分块，[Switching](Rhythm/Switching.lean) 与 [CosetSwitch](Rhythm/CosetSwitch.lean) 交换行列及陪集，[CyclicLayers](Rhythm/CyclicLayers.lean) 实现循环群坐标。 |

**来源与条件。** [第 29 章](../PLAN4-Chapters23-29.md)列出循环铺砌文献。分类针对 `n > 1` 的有限循环群。六类阶数中的每个精确铺砌至少有一个周期因子；小阶排除还可按[脚本说明](../scripts/README.md)复核证书。

### Musiclib.Meter

[Math.Meter.Grid](Meter/Grid.lean) 在 `Core.Time` 上定义 `Signature` 和 `Plan`。[Grouping](Meter/Grouping.lean) 与 [Subdivision](Meter/Subdivision.lean) 比较拍组和共同细分；[Layers](Meter/Layers.lean) 与 [LayerFamily](Meter/LayerFamily.lean) 由相位、周期求共同击点。[Analysis](Meter/Analysis.lean) 从声部事件生成跨小节片段和起音位置；[Dissonance](Meter/Dissonance.lean) 分类等距起音层；[Syncopation](Meter/Syncopation.lean) 引入延音，区分 `Accent.held` 和 `Accent.silent`。

**来源与条件。** [节拍模型](Meter/Sources.md)列出拍位等级及事件规则。一个音从弱拍持续越过强拍时，该强拍有声音而无新起音。将同样六个八分音符分为三组二拍或两组三拍，会改变分组边界和重音位置。

## 和弦空间

`Musiclib.Math.Geometry.VoiceLeading` 用 `Voicing` 保留声部指派，用 `Chord` 表示按重排得到的等价类。[Math.Geometry.VoiceLeading](Geometry/VoiceLeading.lean) 定义 `minDist` 和 `chordDist`；`attained_voice_leading` 连接音级匹配与八度提升。[Math.Geometry.Basic](Geometry/Basic.lean) 汇集测地线和局部几何。

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.Geometry.Matching](Geometry/Matching.lean) · [Geodesics](Geometry/Geodesics.lean) | `minDist_iff_hall` 在最大移动距离与非负上限下给出 Hall 匹配条件。`geodesic` 构造常速路径，`tritone_arcs` 比较等长弧。 |
| [Math.Geometry.Paths](Geometry/Paths.lean) · [Pinned](Geometry/Pinned.lean) · [Entries](Geometry/Entries.lean) | `pinned_iff` 处理指定端点的声部配对；`Entries.single` 比较单声部直接移动与先退出再进入的代价。 |
| [Math.Geometry.Atlas](Geometry/Atlas.lean) · [Dyad](Geometry/Dyad.lean) | [Stabilizer](Geometry/Stabilizer.lean) 描述重合音的稳定子，`chord_atlas` 给出局部商坐标。`unison_iff_boundary` 刻画两音空间的同音边界。 |
| [Math.Geometry.Symmetries](Geometry/Symmetries.lean) | [Shapes](Geometry/Shapes.lean) 选择允许的变换，[OrbitDistance](Geometry/OrbitDistance.lean) 在轨道上优化，`extra_symmetry` 检查附加对称。 |

**来源与条件。** [第 28 章](../PLAN4-Chapters23-29.md)列出和弦空间及度量的文献。交换两个声部保留音级多重集；若声部身份固定，允许的配对会减少。比较距离前还要确定按总移动量或最大单声部移动量计费。

## 声学与听觉

`Musiclib.Acoustics` 从 `Core.Frequency` 构造带振幅的分音和频谱。[Math.Acoustics.Roughness](Acoustics/Roughness.lean) 的 `curve` 对两个谱的分音对累加；[Sethares](Acoustics/Sethares.lean) 的 `harmonic_ratio_minimum` 分析局部极小。[Criteria](Acoustics/Criteria.lean) 引入听觉带宽并区分评价指标，[Tails](Acoustics/Tails.lean) 估计截尾误差，[Spectralism](Acoustics/Spectralism.lean) 构造调制频率。

`Musiclib.Sound` 描述振动、传输和测量。各模块的直接依赖及量纲见[声音模型](Sound/Sources.md)。

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.Sound.Waves](Sound/Waves.lean) · [Expansion](Sound/Expansion.lean) | [Modes](Sound/Modes.lean) 指定弦与管的边界；[Orthogonality](Sound/Orthogonality.lean) 检查正交性，`sine_expansion` 给出展开及能量等式。[Stiffness](Sound/Stiffness.lean) 和 [Oscillator](Sound/Oscillator.lean) 分析刚度、阻尼及耦合。 |
| [Math.Sound.Levels](Sound/Levels.lean) · [Propagation](Sound/Propagation.lean) | `PressureWindow.additive_iff` 核对交叉项。[Room](Sound/Room.lean) 计算卷积和衰减；[Scene](Sound/Scene.lean) 定义路径与方向响应；[Spatial](Sound/Spatial.lean) 比较双耳时间差和能量比。 |
| [Math.Sound.Hearing](Sound/Hearing.lean) · [Masking](Sound/Masking.lean) | `bandPower` 按通带求和，[Timbre](Sound/Timbre.lean) 提取音色特征，[Gain](Sound/Gain.lean) 分析增益下的变化。`no_static_decoder` 比较时间掩蔽与静态输入。 |
| [Math.Sound.Identification](Sound/Identification.lean) · [Streams](Sound/Streams.lean) | [VirtualPitch](Sound/VirtualPitch.lean) 计算最大公约频率，[Resonance](Sound/Resonance.lean) 检查谐波阶数限制；`onset_collision` 和 `crossing` 分别检验起音辨识及音流配对的歧义。 |

**来源与条件。** [粗糙度模型](../PLAN2-Review.md)的局部极小结论取指定核、有限非空正振幅谐波谱及充分窄的频带，位置为谱中两个谐波编号之比。`wide_band_counterexample` 和 `unaligned_counterexample` 分别检查带宽和对齐条件。实测输入与误差见[音频服务](../Services/Audio/README.md)。

## 演奏与信号

`Musiclib.Performance` 比较谱时和实奏时间。[Math.Performance.Tempo](Performance/Tempo.lean) 的 `Tempo` 给出时间映射，`rubato_sections` 比较映射导数与 1。[Groove](Performance/Groove.lean) 将 2∶1 摇摆中的半拍移至 2/3 拍，[Breakpoints](Performance/Breakpoints.lean) 处理分段折点。[VectorField](Performance/VectorField.lean) 在 `Core.Time` 上构造 `EventSpace`。[Math.Performance.Sampling](Performance/Sampling.lean) 依赖 [Trajectories](Performance/Trajectories.lean) 和 [Transform](Performance/Transform.lean)，`crescendo_shift` 检查按当前起音取样的渐强与移时的次序。

**来源与条件。** [第 47 章](../PLAN4-Chapters45-50.md)对照演奏解释。在 `Tempo` 的正则条件下，若区间总时长保持且延迟非常数，则区间内部既有导数大于 1 的时段，也有导数小于 1 的时段。`global_solution` 的全局唯一轨迹要求向量场对状态一致 Lipschitz、对时间连续并且有统一范数上界。

## 现代技法

`Musiclib.Modern` 在参数位置、循环相位和离散采样点上定义操作。[Math.Modern.Rows](Modern/Rows.lean) 复用多参数序列与五限模块，`first_sync` 求两个相位的首次共同回归。[Spectral](Modern/Spectral.lean) 与 [Tape](Modern/Tape.lean) 依赖 `Math.Acoustics.Spectralism`，分别给出复指数的 `alias_iff` 和反馈的 `Tape.stable`。[Chance](Modern/Chance.lean) 引入声群计数，`Form.termination` 用正权路径刻画有限随机曲段的终止性。

**来源与条件。** [现代技法模型](Modern/Sources.md)逐项列出分组规则、采样率、反馈增益与概率。复指数采样频率的等价按采样率取模；正延迟反馈的稳定界要求系数绝对值小于一。

## 认知与概率

### Musiclib.Cognition

[Math.Cognition.TPS](Cognition/TPS.lean) 以音级集合构造调性层级，`tps_triangle_inequality` 证明 `delta` 的三角不等式。[ModeLayers](Cognition/ModeLayers.lean) 的 `separates_modes_iff` 检查保留的层能否区分标签。

[Math.Cognition.InfoTheory](Cognition/InfoTheory.lean) 定义有限 `Distribution`、`surprisal`、`entropy` 和上下文回退。`entropy_eq_zero_iff` 刻画零熵分布。[Projection](Cognition/Projection.lean) 按观察值合并概率；[Processing](Cognition/Processing.lean) 比较合并前后的信息量。[Ensemble](Cognition/Ensemble.lean) 在正温度下由能量构造分布；[Conditioning](Cognition/Conditioning.lean) 通过 `Math.Expectation.Inference` 引入条件信息量的链式法则。

**来源与条件。** [调性层级与探测音](Expectation/Sources.md#探测音评分与调性层级)区分两类数据：`TPS.State` 取十二大调各七个自然三和弦，共 84 个带语境的状态；探测音剖面取相对主音的十二项汇总评分。信息量按比特计，零概率事件的惊奇度为正无穷，在熵中的贡献为零。

### Musiclib.Expectation

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.Expectation.Implication](Expectation/Implication.lean) · [Rescaling](Expectation/Rescaling.lean) | `Narmour.assess` 对两个有向音程取五项特征；`profile_ratio` 研究保持整数半音的缩放。[Segmentation](Expectation/Segmentation.lean) 另用音高差、起音间隔和休止分段。 |
| [Math.Expectation.Corpus](Expectation/Corpus.lean) · [Response](Expectation/Response.lean) · [Probes](Expectation/Probes.lean) | `collect` 按作品收集上下文，`estimate` 区分无样本与零频率。`resolution` 计算到达延迟；`audit` 按固定候选参数检查探测音误差。 |
| [Math.Expectation.Prediction](Expectation/Prediction.lean) · [ContextKeys](Expectation/ContextKeys.lean) | 从 [Integration](Expectation/Integration.lean) 的多视角预测出发，`key_predict` 比较上下文键，`Grammar` 记录继续与终止概率。 |
| [Math.Expectation.Derivations](Expectation/Derivations.lean) · [Inference](Expectation/Inference.lean) · [FibreWeights](Expectation/FibreWeights.lean) | `Grammar.normalized_iff` 检查有限推导的总质量，`mode_image_iff` 检查投影是否保持众数，`cooling_projection` 给出温度趋零时的投影分布。 |
| [Math.Expectation.Xenakis](Expectation/Xenakis.lean) · [MarkedClock](Expectation/MarkedClock.lean) | `cell_total` 按起音计数，`Clock.expectations` 比较窗内起音数、窗尾发声音数及无序音对数，`unordered_means` 另在固定总数下比较音龄模型。 |

**来源与条件。** [预期与声群模型](Expectation/Sources.md)给出特征量化、上下文截断、推导映射和独立性条件。多条推导可产生同一乐谱，乐谱概率须对这些推导求和。听者及作品留出数据见[语料服务](../Services/Corpus/README.md)。

## 地址与局部作品

### Musiclib.Math.Topos

[Math.Topos.Basic](Topos/Basic.lean) 汇集标识与协调图，并记录 Mazzola 的定义版本。以下模块分别处理地址、形式、递归和局部作品。

| 导入模块 | 主要声明与依赖 |
| --- | --- |
| [Math.Topos.EmptyAddress](Topos/EmptyAddress.lean) | [Denotator](Topos/Denotator.lean) 记录名称和有址坐标；[ModuleAddress](Topos/ModuleAddress.lean) 用半线性仿射映射变址。`Indexed.distinct` 区分点函数相同而标量同态不同的箭头。 |
| [Math.Topos.Diagram](Topos/Diagram.lean) | [Coordination](Topos/Coordination.lean) 的 `Identifier.mono_iff` 将单态射化为逐地址单射。[CoordinationImage](Topos/CoordinationImage.lean) 检查相容族是否落在标识像中。`Body.frameIso` 比较框架版本。 |
| [Math.Topos.TerminalPower](Topos/TerminalPower.lean) · [Power](Topos/Power.lean) | [TimeSite](Topos/TimeSite.lean) 定义时间开窗与音级层；[Forms](Topos/Forms.lean) 组合形式。`internalThree` 和 `rawTwo` 比较内部幂和逐点幂层化后的全局截面。 |
| [Math.Topos.Recursion](Topos/Recursion.lean) | `Program.wellFounded_unique` 根据条目依赖求解；`initialAlgebra` 与 `terminalCoalgebra` 分别使用迭代链的余极限及对偶构造。 |
| [Math.Topos.AddressWindows](Topos/AddressWindows.lean) · [OrbitDescent](Topos/OrbitDescent.lean) | `comparison_iso` 表示固定地址求值后的时间窗解释保持二元积。[Descent](Topos/Descent.lean) 的 `unique_class` 在固定坐标下允许改名。`CoordinateAction.glue_iff` 在两窗覆盖下刻画轨道代表的粘合。 |

**来源与条件。** [地址与形式的原著对照](Topos/Sources.md)区分小地址范畴上的预层、时间窗上的层及相容的群作用。两窗交叠处同轨给出粘合的存在性；两个粘合结果是否同轨还取决于固定一窗后另一窗代表之间的稳定子作用。

### Musiclib.Math.Observation

[Math.Observation](Observation.lean) 的 `unique_factor_iff` 对观察 `q` 与属性 `P` 给出判据：在 `q` 的值域上存在唯一解码函数，当且仅当 `q x = q y` 总能推出 `P x = P y`。模块依赖 `Core.Pitch`，`enharmonic_loss` 用等音拼写展示信息损失。

**应用条件。** 更改观察函数会改变哪些输入无法区分。[声音辨识](Sound/Identification.lean)比较频率、方向和起音观察，[跨理论比较](../Syntax/Bridges/Sources.md)列出同谱读法的应用。
