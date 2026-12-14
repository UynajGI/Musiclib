# 数学模型与定理

[全库理论与证明范围](../THEORY.md) · [导入入口](../Math.lean) · [记谱对象](../Core/README.md) · [句法与作品](../Syntax/README.md) · [蓝图](../Blueprint/README.md)

同一个七音集合可以用来问三个问题：移调以后是否仍属同一类，从指定主音出发会得到哪种调式，按指定律制演奏时各级的频率比是多少。第一问只需集合，第二问还要起点与次序，第三问要给出调律映射。以下按问题列出源码。例如 `Tuning/Scale.lean` 的导入名为 `Math.Tuning.Scale`。

| 研究对象 | 阅读位置 |
| --- | --- |
| 音级集合、三和弦与变换网络 | [集合与变换](#集合与变换) · [和弦空间](#和弦空间) |
| 音程、调式、律表与节拍 | [律制与音阶](#律制与音阶) · [各地律制](#各地律制) · [节奏与节拍](#节奏与节拍) |
| 发声、感知与演奏 | [声学与听觉](#声学与听觉) · [演奏与信号](#演奏与信号) |
| 预测、结构与观察 | [认知与概率](#认知与概率) · [地址与局部作品](#地址与局部作品) |

## 集合与变换

**集合分类。** [Basic](SetTheory/Basic.lean) 定义移调、倒影、有向计数和六栏音程向量。`IntervalVectorInvariant` 说明变换保计数，`ZRelationExists` 给出反向推理失败的例子。`HexachordComplementTheorem` 比较一个六音集合及其补集；两条音列能否用前六音拼成全集，另见[六音组合性](SetTheory/HexachordalCombinatoriality.lean)。

| 问题 | 条件与结论 | 模块 |
| --- | --- | --- |
| 有多少集合类？ | `ForteClassCount` 在十二音级的全部 4096 个子集上以移调和倒影取商，得 224 类，含空集和全集。按集合大小细分时须相应限制不动点计数。 | [Forte](SetTheory/Forte.lean) · [Cardinality](SetTheory/Cardinality.lean) |
| 如何给轨道选代表？ | 区分作用群、规范次序与同基数编号。Z 关系需同时核对计数相同和轨道不同；与印刷表逐项对号另需版本。 | [Orbits](SetTheory/Orbits.lean) · [Orders](SetTheory/Orders.lean) · [Numbering](SetTheory/Numbering.lean) |
| 怎样从相关函数恢复集合？ | 正阶循环群上，若第一个集合的指示函数各频率的傅里叶系数均非零，`triple_iff_translate` 证明三阶相关相等当且仅当两集合相差平移。另查零谱点、相位延拓与同相关例。 | [Fourier](SetTheory/Fourier.lean) · [Triple](SetTheory/Triple.lean) |
| 紧群上的左平移会改变什么？ | 左平移保持三阶相关，`r(xg)` 的傅里叶矩阵为 `F_r(D) D(x)`。对紧 Hausdorff 群上的复可积函数 `r,s`，若 `r` 的每个不可约酉傅里叶矩阵都可逆，三阶相关几乎处处相等就能恢复同一个左平移量。 | [平移](SetTheory/CompactTriple.lean) · [重构](SetTheory/CompactEvaluation.lean) · [Kakarala 原式](../PLAN4-Chapters23-29.md#L198) |
| 有限交换群如何检验铺砌？ | 两集基数之积为群阶，且非平凡特征处系数乘积均为零，恰好等价于每个元素唯一分解。`inversion` 逐点恢复表示次数。 | [AbelianTiling](SetTheory/AbelianTiling.lean) · [Kolountzakis 与 Matolcsi](../PLAN4-Chapters23-29.md#L308) |

**紧群重构。** [三阶核的积分](SetTheory/CompactMoments.lean)确定公共积分，[连续测试函数的配对](SetTheory/CompactPairing.lean)确定卷积像的内积和三阶矩。在[有限维右平移不变空间构成的测试代数](SetTheory/CompactTests.lean)上，[谱非奇异性](SetTheory/CompactSpectrum.lean)与内积等式给出[两个卷积算子的双射性](SetTheory/CompactBijection.lean)。[两个算子的复合](SetTheory/CompactTransport.lean)将 `M_r h` 送到 `M_s h`，并保持内积、乘法和单位元。由[共同取值点](SetTheory/CompactEvaluation.lean)得到对所有测试函数都成立的 `M_s h(1)=M_r h(y)`；再由[分点性](SetTheory/CompactSeparation.lean)和[测试积分唯一性](SetTheory/CompactUniqueness.lean)推出 `s(g)=r(y⁻¹g)` 几乎处处成立。

**三和弦与音网。** [大小三和弦](NeoRiemannian/Basic.lean)上，P、L、R 是保留两个共同音的三种对合。[共同音](NeoRiemannian/CommonTones.lean)与[生成元距离](NeoRiemannian/Distance.lean)分别问一步保留哪些音、到目标至少需要几步。[对偶性](NeoRiemannian/Duality.lean)刻画这组作用与移调、倒影在 24 个三和弦置换中的中央化子关系；[不变量](NeoRiemannian/Invariants.lean)另有标记条件。由[音网](NeoRiemannian/Tonnetz.lean)到[周期格](NeoRiemannian/Lattice.lean)再到[几何实现](NeoRiemannian/Realization.lean)，可核对十二音版本的 24 个三角面及其环面拓扑。

**变换网络与音列。** [GIS](Transformational/GIS.lean) 的 `gis_iff_simply_transitive` 把从起点按音程唯一抵达终点与单传递右作用联系起来。[K-net](Transformational/KNet.lean) 按有向路径合成边标签。已知各边能否找到全图赋音，要检查[根点条件](Transformational/Nets.lean)、[生成树](Transformational/Spanning.lean)和[闭路复合](Transformational/Holonomy.lean)，包括自环和平行边。

[有限移位](Transformational/Messiaen.lean)按非零移调周期筛选音集，按移调取商得 17 类，去掉空集和全集后为 15 类。梅西安七种调式各占一类。保留次序后，分别查[序列矩阵](Transformational/Serialism.lean)、[全音程序列](Transformational/AllIntervals.lean)和[多参数序列](Transformational/TotalSerialism.lean)。

## 律制与音阶

| 输入 | 可以核对的量 | 模块 |
| --- | --- | --- |
| 正有理频率比、允许的素因子 | 限律的整数格坐标、五限音程、八度归一与音阶实例。 | [Basic](Tuning/Basic.lean) · [FiveLimit](Tuning/FiveLimit.lean) · [JustScale](Tuning/JustScale.lean) |
| 两条相生路径、调律映射 | 比较毕达哥拉斯音差和普通音差的音分界；检查映射消去哪些音差，以及各五度的偏差是否闭合。 | [Commas](Tuning/Commas.lean) · [Temperament](Tuning/Temperament.lean) · [Fifths](Tuning/Fifths.lean) |
| 等分数、目标音程与权重 | 最近步和并列最优由误差定义决定。比较纯五度及纯大三度的加权平方误差时，先固定权重和参加比较的阶数。 | [EqualTemperament](Tuning/EqualTemperament.lean) · [Approximation](Tuning/Approximation.lean) · [WeightedRanges](Tuning/WeightedRanges.lean) |
| 周期、递增音级与选定起点 | 比较各级距的实际跨度，按间隔词的循环移位讨论调式。十二音中的七音和五音最大均匀集合分别只有一个移调类。 | [Scale](Tuning/Scale.lean) · [Modes](Tuning/Modes.lean) · [TwelveTone](Tuning/TwelveTone.lean) |

**循环序与音程谱。** [CyclicEmbedding](Tuning/CyclicEmbedding.lean) 从保持且反映循环序的单射出发，选定起音后按周数加上周期。`spectrum_eq` 将原循环的顺向距离与严格递增整数列的跨度联系起来。`original_examples` 核对模四与模六两例，原定义见[第 25.1 节](../PLAN4-Chapters23-29.md#L113)。

**良构、最大均匀和 Myhill 性质。** 对含 `k ≥ 2` 个音、周期为 `n` 的循环音阶，[生成链判据](Tuning/GeneratorSpectrum.lean)给出良构当且仅当相邻步长全相等或满足 Myhill 性质。若 `gcd(k,n)=1`，前一种情形被排除。[共同音程词](Tuning/IntervalWord.lean)要求对齐起点且保留相邻步长间的所有大小、相等关系；此时两种性质分别双向传递。最大均匀的附加条件下，`myhill_iff_coprime` 给出 Myhill 性质与互素等价。[Myhill](Tuning/Myhill.lean) 的 `noncoprime_myhill` 给出一般情形下的反例；[Comparison](Tuning/Comparison.lean) 比较小基数与满集。

## 各地律制

比较两张表时先固定原点、排列方向、一个周期的单位及是否折回八度。输入条件和文献版本见[律表说明](Global/Sources.md)。

- [希腊四音列](Global/Greek.lean)核对两个四音列的接续。后续谱本的终止音与变音许可见[历史记谱](../Syntax/README.md#历史记谱与各地传统)。
- [中国律学](Global/Chinese.lean)从五度连生和折回八度计算比值。[律名与读法](Global/Lu.lean)和[宫调表](Global/Zheng.lean)区分同名、同音集与同主音。朱载堉应钟倍律的[位权与误差](Global/ZhuMeasure.lean)、[音分换算](Global/ZhuCents.lean)可与[原数](../PLAN4-Zhu.md)对读。
- [印度音级与 Tihai](Global/Indian.lean)区分落在某轮首拍和恰在下一轮首拍。[卡纳提克母表](Global/Carnatic.lean)以给定上下行列寻找母表，`mothers_iff` 说明何时存在相应的派生音阶。[方向禁边](Global/CarnaticEdges.lean)分别检查两列的相邻音，`allowedMothers_iff` 给出守禁派生音阶的存在判据。
- [Maqam](Global/Maqam.lean)比较不同分割下的音列拼接；[甘美兰](Global/Gamelan.lean)分别处理调律表和互补声部。逐句及合奏的时间条件见[各地演奏](../Syntax/Traditions/Sources.md)。

## 节奏与节拍

**均匀分布和周期。** [Basic](Rhythm/Basic.lean) 把循环击点与最大均匀集合对应。[Bjorklund](Rhythm/Bjorklund.lean) 从实际分组输出找使节奏与取整公式相符的循环切点。比较时还要区分[音阶旋转](Rhythm/ScaleRotation.lean)、[最小周期](Rhythm/MetricalPeriods.lean)和[仿射轨道](Rhythm/TilingOrbits.lean)。[替换](Rhythm/Replacement.lean)检查复合后的覆盖与周期。

**Vuza 卡农。** 在循环群中取节奏 `A` 和进入时刻 `B`，要求每个拍位恰有一种 `a+b` 表示，两个因子均非平凡且均无非零平移周期。[Vuza](Rhythm/Vuza.lean) 给出 72 阶实例；[Minimum](Rhythm/Minimum.lean) 的 `least_vuza_order` 排除所有更小正阶。[Classification](Rhythm/Classification.lean) 的 `exists_vuza_iff_not_goodShape` 对每个 `n > 1` 给出存在判据。六个算术族内的任一精确铺砌至少有一个周期因子。

| 想复查的证明 | 中间步骤 |
| --- | --- |
| 小阶排除证书 | [候选检查](Rhythm/SmallOrder.lean) · [搜索正确性](Rhythm/Clique.lean) · [批量排除](Rhythm/Palettes.lean) · [生成与复核](../scripts/README.md#核对节奏卡农证书) |
| 为什么这些阶数必有周期因子 | [差与伸缩](Rhythm/Dilation.lean) · [切片](Rhythm/Slices.lean) · [均匀性](Rhythm/Uniform.lean) · [标准周期](Rhythm/StandardPeriods.lean) · [素数幂](Rhythm/GoodOrders.lean) · [素因子](Rhythm/PrimeFactor.lean) · [秩与陪集](Rhythm/Rank.lean) · [混合情形](Rhythm/Mixed.lean) · [四因子](Rhythm/FourFactors.lean) |
| 怎样在其余阶数构造两个非周期因子 | [合数分块](Rhythm/CompositeBlocks.lean) · [行列交换](Rhythm/Switching.lean) · [陪集交换](Rhythm/CosetSwitch.lean) · [混合进位坐标](Rhythm/CyclicLayers.lean) · [构造定理](Rhythm/DeBruijn.lean) |

**节拍结构。** 同样六个八分音符可以按三组二拍或两组三拍分组。[网格](Meter/Grid.lean)、[分组](Meter/Grouping.lean)和[共同细分](Meter/Subdivision.lean)给出比较单位；[两层](Meter/Layers.lean)与[多层](Meter/LayerFamily.lean)比较相位和回归周期。实际起音、延音及和声变化见[分析](Meter/Analysis.lean)，重音错位见[切分](Meter/Syncopation.lean)与[节拍不协和](Meter/Dissonance.lean)。[来源说明](Meter/Sources.md)列出层的等距和起音条件。

## 和弦空间

把同一和弦的两个音交换声部，所得音级多重集不变。计算演奏者实际移动时，指派给各声部的音可能已经改变。先从[基本对象](Geometry/Basic.lean)、[轨道距离](Geometry/OrbitDistance.lean)、[形状](Geometry/Shapes.lean)和[对称性](Geometry/Symmetries.lean)确认允许忽略的差别。

- 固定声部数，按圆周距离比较各个配对。[声部进行](Geometry/VoiceLeading.lean)给出最短匹配和八度提升；[测地线](Geometry/Geodesics.lean)给出常速路径。限制每个声部移动上界时，[匹配](Geometry/Matching.lean)把可行性化为 Hall 条件。
- 指定哪些声部必须相连，查[固定配对](Geometry/Pinned.lean)和[连续路径](Geometry/Paths.lean)。允许声部进出，查[增删代价](Geometry/Entries.lean)：单声部时比较直接移动和退出再进入的总代价。
- 两音空间的同音边界见[莫比乌斯带](Geometry/Dyad.lean)。多个音级重合时按[稳定子](Geometry/Stabilizer.lean)构造局部商，再核对[图册](Geometry/Atlas.lean)中重叠坐标的相容性。和声写作另需[声部规则](../Syntax/Harmony/Sources.md)。

## 声学与听觉

**频谱与粗糙度。** [Roughness](Acoustics/Roughness.lean) 将两谱的分音对逐项累加。对指定核、有限非空正振幅谐波谱和充分窄的频带，[Sethares](Acoustics/Sethares.lean) 的 `harmonic_ratio_minimum` 给出谱内指定谐波比处的严格局部极小。`wide_band_counterexample` 和 `unaligned_counterexample` 分别检验频带和重合条件。另有[截尾估计](Acoustics/Tails.lean)、[多个指标的比较](Acoustics/Criteria.lean)及[频谱变换](Acoustics/Spectralism.lean)。

| 从哪个量出发 | 模型与证据 |
| --- | --- |
| 边界条件与振型 | [波动](Sound/Waves.lean) · [模态](Sound/Modes.lean) · [正交性](Sound/Orthogonality.lean) · [展开](Sound/Expansion.lean) · [弦刚度](Sound/Stiffness.lean) · [振子](Sound/Oscillator.lean) · [共振](Sound/Resonance.lean) |
| 压强、声级、距离与反射 | [声级换算](Sound/Levels.lean) · [传播](Sound/Propagation.lean) · [房间衰减](Sound/Room.lean) · [空间线索](Sound/Spatial.lean) · [听觉场景](Sound/Scene.lean) |
| 起音、频带、响度与音流 | [增益](Sound/Gain.lean) · [音色距离](Sound/Timbre.lean) · [起音辨识](Sound/Identification.lean) · [听觉尺度](Sound/Hearing.lean) · [缺失基频](Sound/VirtualPitch.lean) · [掩蔽](Sound/Masking.lean) · [音流](Sound/Streams.lean) |

声压相加时需核对交叉项；从反射尾部估算余量需增益界；从记录直接读混响时间需观察到过阈位置。具体量纲和适用条件见[声学资料](Sound/Sources.md)，实测数据及误差见[音频服务](../Services/Audio/README.md)。

## 演奏与信号

[Tempo](Performance/Tempo.lean) 比较谱时与实奏时间。在可微、时间严格向前的模型中，保持区间总时长且延迟非常数时必有加速和减速。[Groove](Performance/Groove.lean) 的 2∶1 摇摆把半拍移至 2/3 拍；[折点](Performance/Breakpoints.lean)单独处理分段映射。若按当前起音计算渐强，改变先后次序会改变结果，见[变换组合](Performance/Transform.lean)、[采样](Performance/Sampling.lean)与[向量场](Performance/VectorField.lean)。[连续轨迹](Performance/Trajectories.lean)的存在性另用连续性和 Lipschitz 条件。

现代写作中的[参数排列](Modern/Rows.lean)、[有限随机过程](Modern/Chance.lean)、[频谱采样](Modern/Spectral.lean)和[磁带算子](Modern/Tape.lean)分别指定步长、概率、采样率及反馈增益。频率混叠与反馈稳定性的假设见[模型来源](Modern/Sources.md)。

## 认知与概率

| 问题 | 已证结果或模型输入 | 模块 |
| --- | --- | --- |
| 两个和弦在调性上相距多远？ | 十二大调各七个自然三和弦构成 84 个带语境的状态，在给定分层上满足三角不等式。改用多调式需重核分层和零距离条件。 | [TPS](Cognition/TPS.lean) · [ModeLayers](Cognition/ModeLayers.lean) |
| 未见事件怎样计分？ | 概率零时惊奇度为正无穷，熵贡献为零；`entropy_eq_zero_iff` 刻画零熵。条件化、合并观察值或投影后，按新分布核算信息量。 | [InfoTheory](Cognition/InfoTheory.lean) · [Conditioning](Cognition/Conditioning.lean) · [Processing](Cognition/Processing.lean) · [Projection](Cognition/Projection.lean) · [Ensemble](Cognition/Ensemble.lean) |
| 哪些特征参与预测？ | 分段、上下文和音程倾向会改变候选；刺激的惊奇度、报告时延和偏好是不同量。 | [Implication](Expectation/Implication.lean) · [Segmentation](Expectation/Segmentation.lean) · [Response](Expectation/Response.lean) · [Probes](Expectation/Probes.lean) |
| 哪些概率可以相加？ | 要先确定作品边界、上下文键和推导到乐谱的映射。同谱的推导概率需相加，单条最可能推导与最可能乐谱可给出不同结果。 | [Corpus](Expectation/Corpus.lean) · [ContextKeys](Expectation/ContextKeys.lean) · [Prediction](Expectation/Prediction.lean) · [Derivations](Expectation/Derivations.lean) · [FibreWeights](Expectation/FibreWeights.lean) · [Inference](Expectation/Inference.lean) |
| 时间窗里有多少声音？ | 窗口起音数、指定时刻的占用数和无序音对数分别计量。`unordered_means` 用带时长标记的随机时钟，需核对强度、独立性和是否给定总数。 | [Integration](Expectation/Integration.lean) · [Xenakis](Expectation/Xenakis.lean) · [MarkedClock](Expectation/MarkedClock.lean) · [Rescaling](Expectation/Rescaling.lean) |

[预期模型来源](Expectation/Sources.md)列出特征选择和计数单位。[语料服务](../Services/Corpus/README.md#听者刺激和作品留出)按作品、听者及实验列出预测结果。

## 地址与局部作品

1. [Basic](Topos/Basic.lean) 对照 Mazzola 的原著版本。[Denotator](Topos/Denotator.lean) 处理有址坐标，[ModuleAddress](Topos/ModuleAddress.lean) 处理半线性仿射变址。[EmptyAddress](Topos/EmptyAddress.lean) 区分相同空函数背后的标量同态。
2. [Coordination](Topos/Coordination.lean) 的 `Identifier.mono_iff` 将单态射化为逐地址单射。相容族能否来自原对象还要查[标识像](Topos/CoordinationImage.lean)。[Diagram](Topos/Diagram.lean) 的 `Body.frameIso` 比较同一地址范畴上的框架版本。
3. [TimeSite](Topos/TimeSite.lean) 以时间开窗限制音级赋值。[Forms](Topos/Forms.lean) 组合形式，[Descent](Topos/Descent.lean) 的 `unique_class` 在固定坐标下处理改名。[Power](Topos/Power.lean) 和 [TerminalPower](Topos/TerminalPower.lean) 区分内部幂与逐点构造。[Recursion](Topos/Recursion.lean) 分别检查良基递归和函子保持链极限或余极限的条件。见[原定义与适用范围](Topos/Sources.md)。

4. [AddressWindows](Topos/AddressWindows.lean) 证明固定地址求值后的时间窗解释保持二元积。[OrbitDescent](Topos/OrbitDescent.lean) 区分交窗同轨、严格相合与全局同轨，给出两窗覆盖的存在判据和全局同轨的稳定子判据。

跨领域的共同问题是：从观察 `q` 能否恢复属性 `P`？[Observation](Observation.lean) 的 `unique_factor_iff` 说明，在 `q` 的值域上存在唯一解码函数，当且仅当 `q x = q y` 总能推出 `P x = P y`。应用到同谱读法和声音辨识，见[跨理论比较](../Syntax/Bridges/Sources.md)。
