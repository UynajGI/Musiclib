# 声音、演奏、认知与形式语义的证据对照（45–50）

本册是第四版任务 45–50 的模型与证据附录，共保留 29 项。先按[第四版索引](PLAN4-Index.md#声音与解释)查编号，再从[声学与听觉](Math/README.md#声学与听觉)、[认知与概率](Math/README.md#认知与概率)或[地址与局部作品](Math/README.md#地址与局部作品)进入当前定义。涉及实测输入时，沿[音频服务](Services/Audio/README.md)或[媒体服务](Services/Media/README.md)核对单位和观测条件。 [第四版总表](PLAN4.md) · [来源总表](PLAN4-Sources.md) · [理论范围](THEORY.md) · [服务手册](Services/README.md)

下表区分频率测量、乐谱事件、概率分布与听者解释，各条按原单位和观察条件核对。后续证明见[53.6–53.7](THEORY.md#记谱与数学结构)的地址比较与局部下降，以及[53.14–53.15](THEORY.md#乐句配写与演奏)的三音指法评分与有理半音移调。

按集成提交 `c543f94` 核对 [52.1–3 的要求](PLAN4.md)、[来源对照](PLAN4-Sources.md)和[逐号索引](PLAN4-Index.md)，共 29 项。泊松计数按 `799e101`、形式语义按 `528affc` 补核；再按 `1ab71c8` 复核声明与依赖。正式声明按 [Musiclib](Musiclib.lean) 经 [Math](Math.lean)、[Syntax](Syntax.lean) 导入的模块定位。此处按命题登记覆盖范围，计划勾选和构建验收另计。

| 编号 | 输入 | 结论所依赖的选择 |
| --- | --- | --- |
| 45–46 | 弦或气柱、分音谱、听觉刺激 | 边界条件、频带宽度、是否保留起音 |
| 47–48 | 乐器与谱时、调性语境、事件计数 | 演奏限制、分布支持、是否固定总数 |
| 49–50 | 地址、局部坐标、媒体事件与解释 | 变址方向、可观察量、外加的评分与时间规则 |

原文的定义、公式与实验描述按版本定位。只有摘要、书目、目录或转引时另作标记。未载的题名、页码或学派归属保留缺项。由定义推出的双向判据、反例及例中参数归于库内模型。

## 45　音乐声学、共振与音色

采用线性振动、物理声学和信号分析。分项出处见[声学资料](Math/Sound/Sources.md)及[原式和版本](PLAN4-Sources.md)。

<a id="source-45-1"></a>

### 45.1　弦与气柱、刚度、阻尼、耦合

**来源。** OpenStax《University Physics》§16.4、§16.7（弦上波速、驻波和共振）与《College Physics》1e §17.5（气柱驻波）分属两书。均匀小振幅柔弦取 $c=\sqrt{T/\mu}$；两端固定的弦和两端开口的等截面管基频为 $c/(2L)$，一端封闭为 $c/(4L)$，后者仅奇次，忽略端部修正。Smith《Physical Audio Signal Processing》Modal Expansion 用 $A e^{-dt}\cos(2\pi ft+\varphi)$ 表示自由衰减模态。

1. **方程与展开。** [Modes](Math/Sound/Modes.lean) 取正长和正波速；对每个自然数序号，[Waves](Math/Sound/Waves.lean) `fixed`、`open_pipe`、`stopped_pipe` 验证波动方程，弦端位移、开端声压为零，闭端声压空间导数为零。[Orthogonality](Math/Sound/Orthogonality.lean) `full_orthogonal`、`half_orthogonal` 的两模态乘积在 $[0,L]$ 积分，同阶 $L/2$，异阶 0。
2. **完备性。** [Expansion](Math/Sound/Expansion.lean) `pair_values` 将正负阶指数配对为正弦或余弦。周期 $2L$ 取系数反对称子空间；周期 $4L$ 取系数对称且偶阶为零的子空间。对其中每个复信号，`sine_expansion`、`stopped_expansion` 分别给正阶、正奇阶级数在归一 Haar $L^2$ 中收敛到原元，平方积分等于对应 $2|\widehat f_n|^2$ 之和。依据 Mathlib v4.34.0 `hasSum_fourier_series_L2`、`hasSum_sq_fourierCoeff`；相等按几乎处处计。此处能量指信号平方积分。
3. **刚度。** Rigaud、David、Daudet（2013）§II.A 式 (1)–(3)：圆弦 $F_0=c/(2L)$，$B=\pi^3Ed^4/(64TL^2)$，$f_n=nF_0\sqrt{1+Bn^2}$；另核 Shah、Välimäki（2020）第 3 页分音式和 Miranda Valiente、Squicciarini、Thompson（2022）§2.A 简支正弦模态与角频率。$E,d,T,\mu$ 依次为杨氏模量、直径、张力、线密度。[Stiffness](Math/Sound/Stiffness.lean) `pinned`、`stiff_string`、`round_string` 取两端位移和二阶空间导数为零，$B_4=\pi Ed^4/(64\mu)\ge0$，推出 $B=\pi^2B_4/(c^2L^2)$。对 $n=k+1$，相对柔弦严格升频当且仅当 $B_4>0$。`first_partial`、`ratio_to_first` 区分参考频率与首分音：$B>0$ 时 $f_1>F_0$，用首分音作分母须再除以 $\sqrt{1+B}$。
4. **阻尼。** Lelas、Pezer（2025）作者稿式 (1)–(3)：$ma=-bv-kq$、$E=(kq^2+mv^2)/2$、$E′=-bv^2$。令 $m>0,d=b/(2m),\lambda=k/m$。[Oscillator](Math/Sound/Oscillator.lean) `energy_deriv`、`strict_iff` 对任意实 $\lambda$ 的解给 $(v^2+\lambda q^2)′=-4dv^2$；机械能解释另取 $\lambda\ge0$。$d\ge0$ 时非增，导数为负恰需 $d>0$ 且当时 $v\ne0$；转折点速度为零即不严格。`damped_mode` 中 $\lambda=(2\pi f)^2+d^2$。
5. **耦合。** 库内[双振子](Math/Sound/Scene.lean)取相同单位质量、相同自身刚度 $a$ 和非负连接刚度 $b$。`normal_iff`、`mode_values` 给非零模态存在当且仅当特征值是 $a$ 或 $a+2b$；`split_iff` 给分裂当且仅当 $b>0$。零耦合时可有单侧模态。

<a id="source-45-2"></a>

### 45.2　最大公约频率与容差

**来源。** 《Auditory Neuroscience》第 3 章 *Periodicity and Pitch Perception* 讨论谐波的公约频率、音高和高阶谐波知觉偏差。[VirtualPitch](Math/Sound/VirtualPitch.lean) `fundamental_of_spacing` 以出现相邻谐波作充分条件。精确整数倍、忽略振幅差异及逐分音绝对容差为库内规定。

**方向与反例。** [Resonance](Math/Sound/Resonance.lean) `gcd_fundamental`、`order_fundamental`：任取正 $f$、非空有限正整数阶集 $N$ 和正振幅，$g=\gcd(N)f$ 使所有 $nf$ 为其整数倍，每个其他正公约频率都不超过 $g$。`missing_iff`：$g$ 缺失恰当 $\gcd(N)\notin N$。`order_examples` 中 `{2,3}`、`{2,4}`、`{6,10,15}` 的公因数最大值为 1、2、1；末组每对均有非平凡因子，也无相邻阶。

`exact_compatibility`：容差零与精确拟合等价。[tolerance_interval](Math/Sound/Resonance.lean#L137) 对正整数阶 $n$ 将绝对误差界化成 $g$ 属于闭区间 $[(x-\varepsilon)/n,(x+\varepsilon)/n]$ 的等价条件。`bounded_compatibility`：固定 $g\ge l>0$，相容恰当每个分音 $x$ 都有 $1\le n\le\lfloor(x+\varepsilon)/l\rfloor$ 满足 $|x-ng|\le\varepsilon$。`small_compatible`：$0<g\le\varepsilon$ 均相容。`mistuned_100Hz`：对 200、300 Hz，101 Hz 在 3 Hz 容差下入选，在零容差下排除。

<a id="source-45-3"></a>

### 45.3　声压、强度和音色描述量

**来源。** Smith 的 Modal Expansion 见 45.1。Peeters 等（2011）*The Timbre Toolbox* §III.B、§III.B.2 第 2907–2908 页式 (7)、(8) 以归一权重给质心和谱展宽；MathWorks *Spectral Descriptors* 分列幅度谱、功率谱。Csound Journal *Csound Envelopes* 及分段示例提供包络背景；Barthet 等（2010）*From Clarinet Control to Timbre Perception* 仅有起音区间书目。

**方向与反例。** [Levels](Math/Sound/Levels.lean) `modal_linearity` 固定模态频率、阻尼、相位后对系数线性；`opposite_phase` 相差 $\pi$ 完全抵消。对同向行波取共同正阻抗 $Z$、面积 $S>0$ 和非空等步长窗，能量为 $S\Delta t\sum p_i^2/Z$，除以窗长得功率，再除面积得强度。`PressureWindow.mean_square`、`superposition`、`additive_iff` 给交叉项 $2\sum p_iq_i/(NZ)$；两源强度直接可加当且仅当乘积和为零。`opposite_sources` 以常压 1、−1 得零强度。`level_equivalence`：正均方根压力比的 20 倍常用对数等于强度比的 10 倍常用对数。

[Timbre](Math/Sound/Timbre.lean) `centroid_scale` 与 [Gain](Math/Sound/Gain.lean) `centroid_gain`、`variance_scale`、`bandwidth_gain`、`bandwidth_scale`、`descriptors_gain` 用均方根振幅平方归一，分音映射单射。统一正增益保质心、带宽及给定描述向量；频率乘正数 $r$ 使质心、带宽乘 $r$，方差乘 $r^2$。`Envelope.rise_invariant` 处理正增益和时移；库内线性 ADSR 用 10% 到 90% 的上升时间，等于起音段的 80%。谱权重模型略去相位交叉项。

<a id="source-45-4"></a>

### 45.4　传播、卷积和混响

**来源。** Fletcher、Rossing《The Physics of Musical Instruments》第 2 版（1998）为物理背景；Leishman、Strong（2017）测量乐器方向辐射。Allen、Berkley（1979）*Image method for efficiently simulating small-room acoustics* 及 Joyce（1975）*Sabine’s reverberation time and ergodic auditoriums* 见房间书目。Schroeder（1965）*New Method of Measuring Reverberation Time* 与测量综述对应[有限响应](Math/Sound/Room.lean)的反向平方和，窗内首次能量比不高于 $10^{-6}$ 对应 −60 dB；只有空尾段过阈时 `rt60` 返回 `none`。

**方向与反例。** [Scene](Math/Sound/Scene.lean) `spreading` 在各向同性球面场中距离加倍、强度变为四分之一。[Propagation](Math/Sound/Propagation.lean) `arrivals` 将任意有限路径的延迟压力和写为因果离散卷积，距离为正整数，反射系数绝对值至多一，逐路径方向声压比非负。`same_direction` 给同方向特例；`cancellation` 取距离 2、反射系数 1 和 −1/2，方向比 1 和 2 时抵消，两路单位方向比时余 1/4。`reflection_tail` 在输入绝对值至多 $M$、第 $i$ 路绝对增益至多 $Ar^i$、$0\le r<1$ 时给收敛及保留前 $n$ 路的统一尾界 $AMr^n/(1-r)$。

扩散场忽略空气吸收，弱吸收近似给 $\lambda=cS\alpha/(4V)$，$c,S,V>0$。`reaches`、`unique_time`：$\alpha>0$ 时 $e^{-\lambda t}=10^{-6}$ 的唯一时间为 $6\ln(10)/\lambda$；`shorter_iff` 在同一房间比较，时间更短恰当吸声更大。`finite_decay_iff` 在 $[0,1]$ 中以严格正吸声刻画有限过阈，零吸声能量恒为 1。

## 46　协和性、心理声学与听觉组织

分列 Sethares 的分音粗糙度、音级类模板、听觉功率谱模型和听觉场景分析。参见[分音核与文献核对](PLAN4-Sources.md)、[听觉模型](Math/Sound/Sources.md)。

<a id="source-46-1"></a>

### 46.1　分音重合与严格局部极小

**来源。** Sethares（1993）第 1218 页图 1 前核到两个同频纯音这一项。另列的「频谱与音阶」只作背景。由[蓝图](Blueprint/src/content.tex)记录的核，置 $u=d|g-f|/(s_1\min(f,g)+s_2)$，单对贡献为 $ab(e^{-b_1u}-e^{-b_2u})$，同频时为零。双谱求和含异频项。

**方向。** [Sethares](Math/Acoustics/Sethares.lean) `crossCurve` 把第二谱的频率统一乘 $r$。对任意两个正频正幅有限谱和 $r>0$，若至少一对满足 $f=rg$，取 `narrow` 族 $b_1=1,b_2=2,s_1=s_2=1,d=k>0$。记所有重合对的 $abg/(f+1)$ 之和为 $W$。`cross_derivatives` 给对所有充分大的 $k$，左右导数满足 $D_-<-kW/2<0<kW/2<D_+$；`cross_alignment_minimum` 推出该点严格局部极小。此为逐谱逐比率的充分条件。

**反例。** `wide_band_counterexample` 取频率、振幅对 `(1,1),(3,2)` 与 `(1,1)`，$r=1,k=\log(4/3)$，有重合仍非严格局部极小。`unaligned_counterexample` 取两个 `(1,1)`，$r=3$ 无重合，所有 $k>\log 2$ 均非严格局部极小。两例的证明均用右导数为负排除严格局部极小。

<a id="source-46-2"></a>

### 46.2　四种音程判据

**来源。** Parncutt 等（2018）§3.2.4 图 5 列粗糙度模型；§3.2.5 图 6(a) 为音级类谐和度模板，`000010` 计入音程类 5 的 2:3 与 3:4，`000120` 再纳入大三度。Cousineau 等（2012）图 1B 前区分粗糙度与合成谱对单音谐波列的相似性。

**方向与反例。** [Criteria](Math/Acoustics/Criteria.lean) 对任意有限双谱、固定带参、自然数阶 $m,n$、正目标 $t$ 和 $0<a\le b$，以 Hz 计频率。`cross_continuous`、`finite_optima` 保证在 $[a,b]$ 上粗糙度有最小值、库内谐和度 $\sum AB\exp(-(mf-nrg)^2)$ 有最大值、$|\log r-\log t|$ 有最小值。$A,B$ 是两分音振幅。`common_iff`：$f,rf$ 同时走正整数周的周期存在当且仅当 $r$ 为正有理数；必要性取周数比，充分性按分母给周期。`shortest_iff`、`octave_comparison`：同源纯音在 $[1,2]$ 上依次以粗糙度、二比一模板、纯五度误差、共同周期最短为准，最优集分别为 `{1}`、`{2}`、`{3/2}`、`{1,2}`。

[Tails](Math/Acoustics/Tails.lean) 对两列正振幅各自可和、每项核值介于零和振幅积之间的情形，`rectangular_tail`、`rough_tail`、`harmonic_tail` 给与比率无关的矩形截断误差界 $AB-A_mB_n$，此处 $A,B$ 表总振幅，带下标者为前缀和；有序索引保留重复分音。

<a id="source-46-3"></a>

### 46.3　频带、压缩与掩蔽

**来源。** Moore（2008）*Basic auditory processes involved in the analysis of speech sounds* §2(a) 取长期功率谱，忽略掩蔽声短期波动；等效矩形带在峰值传输相同时通过同量白噪声功率。临界带宽近似来自 Zwicker、Terhardt（1980），系数对照 Völk（2015）式 (1)；等效矩形带宽对照 Glasberg、Moore（1990）式 (3)。Jesteadt、Bacon、Lehman（1982）只作同频正弦前向掩蔽书目。

**方向。** [Hearing](Math/Sound/Hearing.lean) 与 [Scene](Math/Sound/Scene.lean) 取含边界矩形带，带内均方根振幅平方和为 $P$。令静听功率 $Q\ge0$、比例 $c>0$、探测功率 $p$；库内掩蔽条件为 $Q<p\le Q+cP/(1+|\tau|d)$。延迟为零还原同时掩蔽，探测音较晚和较早分别用正前向、后向速率 $d$。[Masking](Math/Sound/Masking.lean) `bandPower_pos_iff`、`bandPower_strict_iff`：正功率恰需带内有分音，扩带严格增功率恰需纳入新分音。`compressed_iff`：各阈值和探测功率同时取平方根保持判定；`wider`、`masked_simultaneously`、`louder_masker` 给扩带、同时与单独增强掩蔽音的条件。`temporal_gain`：两声共同正增益 $g$ 等价于把 $Q$ 换成 $Q/g^2$。

**反例。** `fixed_threshold` 取 $Q=3/4,c=1/2$，两个同频单位幅度纯音均放大两倍后失去掩蔽。`asymmetry`、`no_static_decoder` 固定静听阈 0、系数 1/2、前后速率 1、3 和带宽 100，同谱、同探测音在延迟 −1 和 1 下得到相反判定。因此不存在只读频谱与探测音而对所有延迟都判对的函数。

<a id="source-46-4"></a>

### 46.4　音高、方位、共起音与音流

**来源。** 45.2 的音高资料；Shinn-Cunningham、Santarelli、Kopco（2000）摘要的远源混淆锥及 §I 第 1628–1629 页式 (2) 的固定路程差等时差面；Hukin、Darwin（1995）Discussion 首段比较实验 2、3，起音不同步的效应随音高匹配与元音辨认任务而变。Middlebrooks、Green（1991）*Sound Localization By Human Listeners* 和 Bregman（1990）*Auditory Scene Analysis* 作背景。

1. [Identification](Math/Sound/Identification.lean) `greatest_decodes`：限最大公约基频的源，可在实际频率支集上唯一解码。`octave_ambiguity`：只要求整数倍拟合时，任一源都可改为低八度；200、300 Hz 也符合 50 Hz。
2. `directions_iff`：水平远场两接收器时差 $d\sin\theta/c$ 与外给双耳级差的联合观察在方向域上单射，恰需所有同正弦异角对具有不同级差。`frontal` 给前方区间特例；`front_back` 取等响应的 0 和 $\pi$，`left_right` 在交换双耳且舍弃符号时混淆左右。
3. `onset_partition`：假定每个源有单一起音时刻，共起音划分与同源关系相同，当且仅当起音时间在实际源集上单射。`onset_collision` 给不同源同时进入的反例。
4. [Streams](Math/Sound/Streams.lean) `solutions`、`unique_iff`：两声部两帧保留重数，任给连接条件且已有一种可行连接，轨迹多重集唯一恰需另一连接不可行或一帧两音相同。[coherent_iff](Math/Sound/Streams.lean#L73) 另取 `Scene.coherent` 作为连接条件，假设两条原连接均可行且每帧两项观察不同，此时唯一恰需两条交叉连接中至少一条不可行。`crossing` 中 C4、G4 至 D4、F4 以每步五半音为限有两解，改为两半音时唯一。

## 47　乐器、配器、织体与演奏解释

[乐器资料](Syntax/Instruments/Sources.md)按键盘工效学、乐器演奏法、配器和计算演奏模型区分来源。谱时以四分音符为单位，音符按声部号和事件编号区分，发声区间左闭右开。未特别标明的音域、耗气、权重和速率为库内参数。

<a id="source-47-1"></a>

### 47.1　指序和演奏路径

**一般判据。** [Paths](Syntax/Instruments/Paths.lean) 的 `trace_iff`、`complete_iff` 对任意状态空间、非空动作类型及无重复音符标识的列表，证明存在通过末端检验的完整[分层路径](Syntax/Polyphony/Windows.lean)当且仅当存在逐音合法的动作方案。正向按音符标识恢复动作，反向逐层沿方案转移。`both_iff` 要求同一方案同时满足两个状态机；`blocks_iff` 还原逐音检验和展开列表的成对约束。

| 来源、术语及章节 | 形式化和检验 |
| --- | --- |
| Parncutt 等（1997）*An Ergonomic Model of Keyboard Fingering for Melodic Fragments*，Enumeration of all possible fingerings 及表 1，右手相邻指对 `MinPrac`、`MaxPrac`；倒序变换半音差符号。Spans Between Next-to-Consecutive Notes 的规则 4 涉及三音。 | [Fingerings](Syntax/Instruments/Fingerings.lean) `mem_rows`、`nodup`、`path` 给相邻可行指序的穷举和无重复。`unrestricted` 对 $n\ge1$ 个音仅禁相邻同指计 $5\cdot4^{n-1}$；`major_triad` 核对原例 C4、E4、G4，跨度 4、3，按十组指对从 80 种筛至 24 种；指号 1–5 映为 0–4，`[4,0,1]` 淘汰。 |
| MusicXML 4.0 `fingering` 允许长音中换指，`pedal` 标记踏板；Lehtonen 等（2007）讨论踏板对衰减与共振的影响。 | [Keyboard](Syntax/Instruments/Keyboard.lean) `Compatible` 对同手同时持键检查次序、跨度，换指拆成两段。[Playing](Syntax/Instruments/Playing.lean) `pedal_path` 在单次正长踩踏区间内把松键延至抬起，以给定截止作检验。 |
| Radisavljevic、Driessen（2004）*Path Difference Learning for Guitar Fingering Problem* 的多指板位置；维也纳交响乐音源库 *Violin* 的 Change of string and change of position、Bowing、Double stops。 | [Strings](Syntax/Instruments/Strings.lean) 要求乐器弦数为正，调弦和换把时间由外部给定，重叠音共用把位。弓弦按音分计误差，相接弓位连续，休止可重放弓。[Playing](Syntax/Instruments/Playing.lean#L53) 的 `fret_path`、`bow_path` 分别证明存在合法方案与对应状态机有完整路径等价。该模块的 `hand_path` 另取打击乐每手音域和恢复时间，用三次击奏比较同手与交替。 |
| Bouhuys（1964）比较管乐演奏者肺容量与呼吸模式；MusicXML 4.0 `breath-mark` 标记换气。Miller 等（1994）为西方歌剧男声换声区书目；Hayes（2009）*Textsetting as constraint conflict* 讨论歌词与节奏。 | [Vocal](Syntax/Instruments/Vocal.lean) `wind_path`、`vocal_path` 把音区、耗气、换声及末端歌词条件接入路径判据。库内连续换声须有一相邻音在换声区；一音一音节，同词重读音节有更高节拍与演唱重音和。 |

**补气的两个方向。** [Air](Syntax/Instruments/Air.lean) `full_iff` 取非负有理容量、初始满气、逐音耗气非负。任一可行选择下，在全部允许点补满只会增加余气，故据此切出的每段耗气不超容量；反之各段合格便按全部允许点补满。[Breath](Syntax/Instruments/Breath.lean) 定义 `run`。[Schedule.run_iff](Syntax/Instruments/Air.lean#L105) 在合法时间安排、正耗气率和补气间隔条件下，对任意获准补气选择把 `run` 与逐步供气条件互推。`refill_iff` 对整个声部把可行选择的存在性与分段上界互推。C4、C5 间休止一拍各段耗气 2，略去补气则共 4。容量 1、代价 3 与 −2 时段总和合格，首音已超支。

<a id="source-47-2"></a>

### 47.2　谱写、实音和织体分配

**来源。** MusicXML 4.0 `musicxml.xsd` 第 6358–6380 行：`transpose` 是从记谱到实音的加数，`diatonic`、`chromatic` 不含 `octave-change`；2950–2954 行 `double` 和 `above` 指示八度倍奏及方向；1817–1822 行 `semitones` 容许小数。维也纳交响乐音源库 *Clarinet in B♭* 的 Notation、Range、Sound production 给下移大二度、实音 D3 至 B♭6 及音区。Adler《The Study of Orchestration》第 4 版（2016）作奏法术语依据，例中单簧管音域收窄为半音坐标 50–82。

**移调。** [Transposition](Syntax/Instruments/Transposition.lean) `rangeEquiv`、`concert_iff`、`octave_change` 以整数拼写坐标加 $(d+7o,c+12o)$，在实音闭音域内正逆往返；`doubles_iff` 要求两席都有效且目标谱等于倍奏实音逆移调，八度方向为正负一。`decode_iff` 对任意域内实音拼写到正频率的表，按已实现频率唯一还原记谱音当且仅当表单射。`piccolo` 例 D4 发 D5，C4 越界；`enharmonic` 中升 C4 与降 D4 只按键号调弦时同频；`unequal_thirds` 中两个书面大三度 C4–E4、G4–B4 分别为 5/4、81/64。

**织体。** Brady、Hamm《Open Music Theory》*Texture* 讨论声部节奏协调和独立。[Texture](Syntax/Instruments/Texture.lean) 将两声部都变音且互在对方音内起音作为复调判据，同节奏另查起止一一相配、首声部变化及同时异高。[Allocation](Syntax/Instruments/Allocation.lean) `mark`、`forget`、`reassemble`、`multiplicity`、`sections_iff` 按主旋律、低音、内声部以及乐器和奏法分组，重组逐个保留标记音符重数；`elapsed`、`split_ensemble`、`sustained_frame` 以等长休止替代未分派音。`Example.same_frames`、`Example.different_entries` 将下部 C4 两拍接 D4 一拍、上部 G4 一拍接 A4 两拍的长音各拆为两个同音。任意非负有理时刻的实音多重集相同，起音从 4 个变 6 个，复调改为同节奏。

<a id="source-47-3"></a>

### 47.3　全程平衡与掩蔽

**来源。** Sandell（1995）讨论同时发声乐器的频谱因素与融合感。[Ensemble](Syntax/Instruments/Ensemble.lean) 的 `Part.level`、`mix`、`Balanced` 和[听觉功率阈值](Math/Sound/Hearing.lean)为库内两种尺度。

**方向与反例。** [Orchestration](Syntax/Instruments/Orchestration.lean) `latest_onset`、`balanced_iff`：对任意主声部、伴奏列、频带和自然数余量，各轨按时顺排且同轨无重叠，每音内权重为常自然数。全程主音等级至少等于伴奏和加余量，必在主音起点及其间伴奏起点成立；反向取不晚于观察时刻的最近起音，此后至该时刻伴奏只会退出。[clear_throughout](Syntax/Instruments/Orchestration.lean#L211) 固定主声部中的一个音，假设 `Balanced lead back band 1` 且该音每个活跃时刻满足 `Calibration`：探测功率超过静听阈，主等级等于超出量除以掩蔽系数，伴奏等级等于带内掩蔽功率，由此推出该音活跃期间无掩蔽。余量大于一时可先按 `balanced_iff` 降至一。`crescendo_missed` 取主音 1、伴奏 $2t$，起点合格，$t=3/4$ 时失败。

<a id="source-47-4"></a>

### 47.4　拍格、变速与事件次序

**来源。** Datseris 等式 (1) 以每拍 960 tick、基准拍对齐节拍器近似，从离拍位置算比率再作逐曲平均；Honing、de Haas（2008）摘要记录比率随总体速度变化。Cancino-Chacón 等（2018）综述分列速度、时刻、力度、音准、运音，起音间隔取相邻起点之差。

**拍格。** [Transform](Math/Performance/Transform.lean) 的 [ticks](Math/Performance/Transform.lean#L98) 对非负整数位置 $p$ 取 $x=(p\bmod960)/960$，比率为 $x/(1-x)$；[Groove](Math/Performance/Groove.lean) 的 `splitPoint` 与 [ratio](Math/Performance/Transform.lean#L91) 用 $r/(1+r)$ 逆算，摇摆比取 1 至 3。[Breakpoints](Math/Performance/Breakpoints.lean) `Grid.realizes`、`Grid.map_marks`、`Grid.single`、`Grid.warp_comp` 对同一整数拍格、开单位区间内严格递增的三列等长有限折点，以分段仿射方式实现 $W(b,c)\circ W(a,b)=W(a,c)$。`Grid.warp_inverse`、`Grid.warp_strict`、`Grid.beat` 给逆、严格保序及整拍固定。`two_marks` 取 $1/2,3/4$ 送到 $2/3,5/6$。

**事件。** [VectorField](Math/Performance/VectorField.lean) `timing` 将两端一同映射。[Transform](Math/Performance/Transform.lean#L16) 的 `phrase_end`：保留句末恰需固定原终点；`simultaneous`、`reattack_iff` 在单射下双向保持同时起音与同音重奏。给定同音重奏且前音时长为正，`gate_reattack`：改变两音时长后仍重奏 ⇔ 前音参数为零，即时长倍率为一。`gate_end` 对严格递增 $w$ 与正时长事件给出先变速再改时长仍保留原终点 $b$ 的充要条件：起点为 $a$ 时，倍率为 $(b-w(a))/(w(b)-w(a))$。`timing_commute_iff` 将全事件交换归结为时间函数交换。对起点 $a$、时长 $d$、倍率 $s=e^t$，`gate_order` 给交换恰需 $w(a+sd)-w(a)=s(w(a+d)-w(a))$，`crescendo_order` 给线性渐强交换恰需斜率为零或起点固定。`short_triplet`：一拍减半再摇摆为 2/3 拍，反序为 1/2 拍；`rubato_swing` 用固定半拍、提前 2/3 拍的周期变速给不交换例。

<a id="source-47-5"></a>

### 47.5　连续轨迹和离散采样

**来源。** Mathlib v4.34.0 的 *PicardLindelof* 第 79–88 行、*ExistUnique* 第 70、156、278、340 行给局部存在及不同定义域上的唯一性；`Set.EqOn.closure`、`Metric.mem_closure_iff_infDist_zero` 提供闭包和距离判据。四个实坐标及按谱写起音取样来自库内演奏模型。

**方向。** [Trajectories](Math/Performance/Trajectories.lean) `positive_local`：自治场在正时长初值点为 $C^1$，任意初始时刻附近有时长保持正的解。`global_solution` 对逐状态关于时间连续、逐时刻关于状态满足统一 Lipschitz 条件且范数全局有界的场，证明每个四维初态 $x$ 都有唯一全时轨迹 $\gamma:\mathbb R\to\mathrm{EventSpace}$ 满足 $\gamma(0)=x$ 和运动方程。`same_sample`：同一统一 Lipschitz 场的两全时解有一次共同采样即相同。`commute_iff`：给定全时自治流及全局 Lipschitz 生成场 $u$，处处可微变换 $g$ 与所有流时交换，当且仅当处处 $Dg(x)u(x)=u(g(x))$。显式渐强和时长缩放无全局范数上界，两者交换；`crescendo_shift` 给渐强和起音平移交换恰需至少一参数为零。

**采样反例。** [Sampling](Math/Performance/Sampling.lean) `ambiguous_iff`：对任意连续自由轨迹及实数采样集，存在保时长、采样相同的另一连续轨迹恰需采样集不稠密。稠密时连续延拓唯一；反向用到非空采样集的距离，空集用常数。[smooth_alternative](Math/Performance/Sampling.lean#L60) 对光滑轨迹和有限采样集 $S$ 给出光滑且保持时长的新轨迹，两轨迹恰在 $S$ 上相等，所加力度扰动为 $\prod_{a\in S}(t-a)^2$。`score_iff` 将整谱相等与逐事件起音采样相等互推。`same_score` 在全部谱写起音上构造上述扰动，证明演奏采样结果不变。`two_notes` 取 C4、E4 起音 0、2，力度 0、4，第 1 拍扰动值为 1。

## 48　调性认知、旋律期待和概率模型

固定一段音乐的起音总数，会改变分窗计数之间的依赖关系。48.6 的无条件分布和给定总数后的条件分布分别登记。

依据[分支来源](Math/Expectation/Sources.md)、[统计乐理蓝图](Blueprint/src/p4prob.tex)及[补充证明](Blueprint/src/p4stat3.tex)。分别采用调性空间、暗示与实现、统计学习、信息论及随机音乐的术语。

<a id="source-48-1"></a>

### 48.1　调性平移和混合调式

**来源。** Lerdahl、Krumhansl（2007）提供调性空间与张力的背景；现有记录未列原文逐式定义。Krumhansl、Kessler（1982）*Psychological Review* 89(4)，334–368 页，探测音实验请听者评价十二个单音与先行音阶、和弦或终止式的契合程度；[Probes](Math/Expectation/Probes.lean) 用 music21 10.5.2 `KrumhanslSchmuckler.getWeights` 汇总表。实验评分与以下距离分别登记。

**方向。** [TPS](Math/Cognition/TPS.lean) 取十二个五度位置、各七级；距离为两坐标圆周距离加各层新增音级数，同音吸引力取零，异音按强度比除以圆周距离平方。任意 $k\in\mathbb Z/12$ 同加到五度坐标，音级同加 $7k$，`layer_shift`、`delta_shift`、`attraction_shift`、`tension_shift` 分别给层的平移和距离、吸引力、整棵层级树张力不变。`gap_triangle` 无需等势；`gap_symm`、`gap_zero` 在对应层基数相同下给对称性和零距恰为记录相同。`Observation.pseudo`、`separates_iff` 给伪度量，分离所有标签当且仅当观察映射单射。

**删层反例。** [ModeLayers](Math/Cognition/ModeLayers.lean) `mixed_zero_iff` 对大调、自然小调、和声小调及任意统一选定的可见层，给零距恰需状态相同且可见层逐层相同。原层势为 1、2、3、7、12。`separates_modes_iff`、`mixedMetric`：保留七音层由 `scale_injective` 分离所有标签；去掉此层时，同一原点主和弦的两小调距离由一降至零。

<a id="source-48-2"></a>

### 48.2　暗示与实现、旋律分段

**来源。** Narmour《The Analysis and Cognition of Basic Melodic Structures: The Implication-Realization Model》（芝加哥大学出版社，1990）给理论背景；实际五项量化采用 Schellenberg、Adachi、Purdy、McKinnon（2002）*Expectancy in Melody: Tests of Children and Adults* 表 1、2 及相邻正文。前两音构成开放音程，第三音为候选实现。首段至多五半音预期同向且相似，至少七半音预期改向且缩小，六半音的前两项未定。相似阈值同向三、改向二；转入同音反复计改向，音区回归须严格反向，距首音 0、1、2 半音得 3、2、1 分。邻近性随第二段增大而减分，闭合度累计改向和缩小。

**方向。** [Implication](Math/Expectation/Implication.lean) `assess_transpose`、`profile_neg` 保持五项评分。`profile_scale`、[Rescaling](Math/Expectation/Rescaling.lean) `profile_ratio` 比较正整数及任意正实倍率，前后均须为有向整数半音。`enlargement` 在倍率至少一时给放大后相似推出原先相似、原先缩小推出放大后缩小，音区回归与邻近性不增、闭合度不减。`ratio_three_halves` 把 $(4,-2)$ 放大为 $(6,-3)$，前两项转为未定。

**分段与反例。** `preferences` 对非空有限候选和任意有限列自然数偏好给总分最大者，其他候选最优恰需与之同分。`FourNotes.local_failure` 取 60、62、63、65，以相邻音程大小计分，中间切点另加两分，禁相邻切点并存。只取中间得 3，增删或移动一处均不能提高，两端合取为 4。此规则独立于 Cambouropoulos（2001）*The Local Boundary Detection Model* §2.1 图 1；后者对应 [Segmentation](Math/Expectation/Segmentation.lean) 的音高、起音间隔、休止三曲线及权重 1/4、1/2、1/4，`isolated_peak`、`flatten_phrases` 检验孤峰和重拼。

<a id="source-48-3"></a>

### 48.3　有限熵、条件化和观察支集

**来源。** Shannon（1948）§6 的熵定义。库内取有限字母表和比特单位，$H=-\sum p\log_2 p$，零概率项对熵贡献零。以下三个观察均定义在同一有限概率源上。

1. [InfoTheory](Math/Cognition/InfoTheory.lean) `entropy_max_iff`：非空字母表上 $H\le\log_2|A|$，等号恰在均匀律。[Projection](Math/Cognition/Projection.lean) `entropy_chain` 分原熵为观察熵和条件熵。[Conditioning](Math/Cognition/Conditioning.lean) `given_chain`、`conditional_chain` 给 $H(X,Y)=H(Y)+H(X\mid Y)$ 和 $H(X,Y\mid Z)=H(X\mid Y,Z)+H(Y\mid Z)$；`given_nonneg`、`given_zero_iff` 以正概率点上同 $Y$ 必同 $X$ 刻画条件熵为零。`given_refinement`：任意确定性合并 $Y$ 均不减少条件熵。
2. [Processing](Math/Cognition/Processing.lean) `mutual_nonneg`、`mutualInfo_eq_zero_iff` 给互信息非负且恰在独立时为零。`mutual_processing`、`mutual_processing_eq`：合并一个观察不会增大互信息，保持等号恰需用原边缘乘积律的纤维条件权重恢复联合质量。
3. [Inference](Math/Expectation/Inference.lean) `surprise_top_iff`、`kl_top_iff`：惊奇度无穷恰为事件概率零；相对熵无穷恰为存在源正、模型零的点。[kl_processing](Math/Cognition/Processing.lean#L75) 对任意两律给出观察后相对熵不增。[kl_processing_iff](Math/Expectation/Inference.lean#L24) 刻画等号：支集覆盖时等号恰需按模型纤维条件权重恢复源律；有遗漏时等号恰需合并后仍有正源质量、零模型质量的输出。`lossless_iff`：给定观察后源的条件熵为零 ⇔ 观察在源支集上单射。
4. `listening_information`：中央 C 到 E4、D4、D5 的音程区分三例；删除音区合并后两音，只记时长是否超过一拍也有碰撞，两种观察与原变量的互信息都严格低于原熵。

<a id="source-48-4"></a>

### 48.4　有限吉布斯系综和分析树投影

**来源与定义。** [Ensemble](Math/Cognition/Ensemble.lean) 采用库内有限 Gibbs 模型。非空有限允许集上代价为固定实值，温度 $T>0$，允许权重 $e^{-E/T}$，其余为零，配分函数 $Z$ 为总权。对正支集合法的任意分布 $q$，自由能为平均代价减 $T\ln(2)H(q)$。

**方向与反例。** `free_energy_minimum`、`minimum_iff` 给下界 $-T\ln Z$，等号恰为归一权重律；`zero_temperature` 给 $T\downarrow0$ 时每个最低代价解各得 $1/d$，$d$ 为并列数，其余为零。树和谱各有非空许可集、代价可不同、正温度相同。[FibreWeights](Math/Expectation/FibreWeights.lean) `support_iff`：谱获正质量恰需有合法树。`projection_iff`：记每谱树权和 $W_y$、直接谱权 $w_y$，则两律相等恰需逐谱 $W_y Z_S=w_y Z_T$，其中 $S,T$ 下标指谱与树。`cooling_projection` 给降温极限为该谱所含全局最优树数占比。

代价、许可只由谱决定时，`Model.projection_iff` 化为各允许谱的分析树数相等。`unequal_readings` 比较等代价两谱各一棵、两棵树。`melody_reversal` 取温度一、代价为质量的负自然对数，最优单树的 $5/12$ 低于两种分析合并所得的 $4/12+3/12$。

<a id="source-48-5"></a>

### 48.5　上下文回退、混合和概率语法

**来源。** Pearce、Wiggins（2006）*Expectation in Melody: The Influence of Context and Learning*，*Music Perception* 23(5)，377–405 页，讨论 n 元组频数和可变阶上下文；Pearce（2018）综述音乐统计学习。库内 [Corpus](Math/Expectation/Corpus.lean) `collect`、`estimate`、`train` 按曲重置、重叠计数，不平滑，无后继与有后继但事件未出现分别为 `none`、`some 0`。

**方向。** [Prediction](Math/Expectation/Prediction.lean) `backoff_source`、`markov` 对有限字母表、有界阶数给截断后缀相同则预测相同且总质量为一。回退从最大阶与历史长度的较小者逐阶下降；[ContextKeys](Math/Expectation/ContextKeys.lean) `longest`、`key_predict` 给最高命中阶及对应后缀，高阶均未命中时零阶取先验。`bounds`、`upper_iff`：凸混合在正权分量的共同上下界内，达到共同上界恰需所有正权分量均取该值。`independent_given`：给定全部视角的阶数和后缀，下一事件与历史编号条件独立；用联合质量乘积等式涵盖条件质量为零。

**终止与反例。** [Derivations](Math/Expectation/Derivations.lean) `Grammar.sum_paths`、`normalized_iff` 允许任意状态类型和任意初态，要求规则有限、逐步转移权重归一。长度 $n+1$ 的规则序列只在末步首次终止时计权；按长度分组后累计终止质量等于一减剩余存活质量。因此所有有限派生总质量一当且仅当存活质量趋零。`musical_rules` 给单音 60 和 60、62、64 两种括号，质量同 48.4，单树与表层的最概然选择不同。

<a id="source-48-6"></a>

### 48.6　泊松起音、独立时长与叠加

**来源。** Xenakis《Formalized Music: Thought and Mathematics in Composition》修订版（Pendragon Press，1992）第 1 章 *Free Stochastic Music*，*Achorripsis* 用七音色、二十八时间单位共 196 格，每格平均事件数 0.6。Last、Penrose《Lectures on the Poisson Process》（2017）给一般测度空间上的泊松过程背景。以下窗口、编号、时长和期望推导见[连续过程蓝图](Blueprint/src/p4clock.tex)。

1. **有限事件。** [Xenakis](Math/Expectation/Xenakis.lean) `cell_total`、`weighted_density` 用左闭右开的有理窗按起音计数，相邻正长窗按长度加权。[Integration](Math/Expectation/Integration.lean) `texture` 例在时刻一有三个发声音、三对音，$[1,2)$ 只有两个新起音，延续音可跨窗。
2. **连续窗口。** [MarkedClock](Math/Expectation/MarkedClock.lean) 取有限 $\lambda\ge0$、$a,T\ge0$ 及 $(a,a+T]$，起音数服从参数 $\lambda T$ 的泊松律，计数可加、不交窗独立。[Clock.conditional_split](Math/Expectation/MarkedClock.lean#L63) 对总长度为正的相邻两窗给带总数概率因子的二项分割。`Clock.rank_counts`、`Clock.enumerate` 以有理后缀长度下确界构造可测音龄 $Y_i$。对每个固定 $s\in[0,T]$，几乎处处音龄小于 $s$ 的编号数等于末尾长 $s$ 的起音数 $N_s$。`Clock.distinct_mean` 给去除同音自配的 $\mathbb E[N_sN_t-N_{\min(s,t)}]=\lambda^2 st$。
3. **窗尾观察。** 任取满足上述计数条件的可测编号，另在独立概率空间取独立同分布时长 $L_i\sim D$。只计本窗起音，$0\le Y_i<T$ 且 $Y_i<L_i$ 才发声；音乐解释取正时长，实值非正时长贡献零。`Enumeration.expectations`、`Clock.expectations` 给起音数、发声音数、无序音对数期望 $\lambda T,m,m^2/2$，$m=\lambda\int_0^T D((y,\infty))\,dy$。`Clock.boundary` 在空窗或零强度时三项均为零。
4. **条件化。** [Unordered](Math/Expectation/MarkedClock.lean#L85) 固定 $n$，取 $(0,T]$ 上的均匀音龄与服从 $D$ 的正时长，所有音龄和时长联合独立。[Enumeration](Math/Expectation/MarkedClock.lean#L363) 的实际音龄取 $[0,T)$。实际时钟用 `given_suffix`、`given_distinct`、`label_survival`、`given_means`：$T>0$ 且 $P(N=n)>0$ 时，独立均匀置换编号后单个及不同两编号的存活概率为 $p$、$p^2$，$p=T^{-1}\int_0^T D((y,\infty))\,dy$。发声音数与无序音对数的条件均值为 $np$、$n(n-1)p^2/2$。[unordered_means](Math/Expectation/MarkedClock.lean#L1306) 在同一正窗长、正条件质量及同一时长律下，将这两项条件均值分别与 `Unordered` 的均值对应。`Enumeration.marked_total` 按总数求和，零质量项贡献零。无条件证明无需另设音龄独立均匀。
5. **叠加与反例。** `Joint`、`superpose` 要求两声部同窗计数独立，且任意有限族不交窗上的二维计数向量联合独立，推出和过程仍为泊松过程，强度相加。$\lambda T>0$ 时 `Clock.copy_event` 用复制后总数必为偶数反驳独立；`Clock.fixed_total` 对等强度、同窗独立两声部固定总数一，各声部取一的条件概率均为一半，交集为零。

## 49　音乐拓扑斯和形式语义

49.2 中的空地址随系数环变化。比较两种定义时，要分别核对环同态的方向和零模中的点，再判断何种箭头具有唯一性。

按[原典版本对照](Services/Formalization/README.md#音乐拓扑斯的定义与证明)和[递归与局部作品资料](Math/Topos/Sources.md)，采用 Mazzola 的数学音乐理论。分清同文版次、后记和二手引述：

| 作品与版本 | 章节和原定义范围 |
| --- | --- |
| Mazzola《Mathematical Music Theory—Status Quo 2000》，2001 年 10 月 15 日稿；同文收入 2004 年《Perspectives in Mathematical and Computational Music Theory》，第 42–77 页 | §2.2 稿 13–14 页对应印刷 52 页，地址、态射、协调图；Definition 1 稿 14–15 页对应 53 页，形式、标识和五类框架；§2.3 Example 1 稿 16 页对应 54 页，简单形式的恒等标识及一般形式态射；§2.4 稿 17–18 页对应 56 页，具名对象及坐标。 |
| [Mazzola《The Topos of Music》（2002）](Math/Topos/Sources.md) | 第 6 章 *Denotators* 第 47–102 页，已核 §6.2.1 第 62 页注 19、63 页图 6.9，§6.2.2 第 63–64 页 Definition 3 和 §6.5 第 86 页；附录 E.3 第 1090–1091 页 Definition 140、Sorite 13 及空模段。其余页仅目录定位。 |
| Mazzola《Towards a Galois Theory of Concepts》（2004） | 第 78 页自称专著后记，80–81 页改用一般拓扑斯与地址子范畴。81 页 Definition 1 第 2、5、6 条为标识、具名对象和简单形式，四类符号；82 页 Remark 2 以单点图替代 Synonymy 的改名用途。 |
| 同卷 Montiel（2004），89 页起 | 91–92 页 Definition 1 转述 2002 专著的五类，列形式空间为标识定义域。属二手依据。 |
| Mazzola、Andreatta（2007）*Diagrams, gestures and formulae in music*，*Journal of Mathematics and Music* 1(1)，23–46 页 | 40 页 Fact 7.5 及前段：局部网络对应可表函子图在地址模求值后的极限元素；手势另见 50.4。 |

<a id="source-49-1"></a>

### 49.1　标识像与相容族

**原定义。** §2.2 的 identifier 为形式空间 `fun(F)` 到 `frame(F)` 的预层单态射；§2.3 的一般形式态射为形式空间间自然变换。对任意小指标范畴的预层图，[Coordination](Math/Topos/Coordination.lean) `Identifier.mono_iff` 给单态当且仅当每个地址分量单射；`Family.limitEquiv` 以名称和固定地址求值图的极限元素表示相容族。`Presentation` 仅需给相容锥，框架无须为极限。

**方向与反例。** 固定地址 $A$ 和表示，[CoordinationImage](Math/Topos/CoordinationImage.lean) `injective_iff` 的必要性取标识像中两点的同名来源，锥腿逐项相等推出观察相等，再由观察单射得到两点相同；充分性从观察相同得到同名且各腿相同，用像上联合单射恢复标识值，再用标识单射恢复对象。`unique_on_image` 在 `Set.InjOn (p.coordinatesAt A) (p.imageAt A)` 下，对每个相容族 s 给出 `(∃! d, p.observe d = s) ↔ p.Realizable s`。`surjective_iff` 将观察满射与每个相容族都能在标识像内找到同时满足全部腿坐标的点互推。[Coordination](Math/Topos/Coordination.lean) 的 `Presentation.unique`、`existsUnique_iff` 取全框架联合单射这一充分条件。`SingleLeg.strict` 以 `{0,1}` 嵌入 `{0,1,2}`，腿取 `(0,1,1)`，观察双射而整个框架上失去单射。

<a id="source-49-2"></a>

### 49.2　模地址、变址与空模

**原定义。** §2.2 稿 13 页，`Mod` 取有单位结合环上的左模，`M@N` 为 diaffine 态射集，数据为环同态、半线性映射及平移。`Mod@` 是集合值预层范畴，`@A` 表示可表预层，`A@F` 为求值。§2.4 的 denotator 有名称、地址、形式和坐标四项；坐标 $c\in A@\mathrm{fun}(F)$ 给 Yoneda 对应的自然变换。

**通常模。** [ModuleAddress](Math/Topos/ModuleAddress.lean) 以 `Address`、`Change` 构造小范畴，点函数为 $x\mapsto Lx+a$。态射相等推出标量同态和点函数均相等；`Change.ext` 以二者相等推回。`same_points_distinct_scalars` 对 $\mathbb Z\times\mathbb Z\to\mathbb Z$ 取两个投影，点函数相同而标量映射不同。[Denotator](Math/Topos/Denotator.lean) `readdress_yoneda` 固定形式空间和地址后，变址保名，坐标按预合成变化。`namedEquiv`、`named_pull_yoneda` 对具名函数预层 `namedSpace` 特化这两个方向。

**按环区分的空地址。** 附录 E.3 对每个有单位环 R 增加空模。`Indexed.fromEmpty` 给出从该空模到任意 S 地址的箭头与保幺同态 R → S 的双射；`no_incoming` 排除普通模到空模的箭头。`scalar_id`、`scalar_comp` 验证恒等和复合在标量上的作用。`fromEmpty_comp` 给空源箭头后接任意箭头时按先后复合的标量同态。`distinct` 给出同一空点函数上的两个不同投影，故要按标量区分。`Indexed.initial` 在 `Mod.{0}` 上用整数环的初性，`named_pull` 与 `forget` 处理沿空源变址。§6.2.1 注 19 的整数零模另有一个点。`zeroData` 要求源模为单元素模，箭头对应标量同态和目标点。`zeroEquiv` 再取整数源环、目标环 `S : Type`，箭头与目标点一一对应。`enharmonic` 比较升 F 和降 G 的同音读数。以下单一初对象构造仅作对照。

**空地址。** 原稿脚注 4 另纳空模。[EmptyAddress](Math/Topos/EmptyAddress.lean) `unique_iff` 对空源点集说明箭头唯一当且仅当到点函数集的映射双射，`labels` 给同一空函数可有两个标签的反例。`no_return` 由通常模有零点排除向空集的点作用。库内另添初对象，至任意对象恰有一箭头，`act_id`、`act_comp` 验恒等与复合；`onlyName`、`forget` 表明限制到空地址只剩名称。`functorial_iff` 给出限制满足复合律的充要条件，即对于每个普通箭头 $f:A\to B$ 都有 $b_A\circ F(f)=b_B$。`zero_selects` 对同一环、给定模结构上的单元素零模能以平移选取目标任意点。

<a id="source-49-3"></a>

### 49.3　形式类型、改名与无环解释

**原定义。** §2.2 的 `Names` 是 Unicode 字母表上的自由幺半群，形式名排除空词；`sem` 给类型、单态标识和协调图。原图为有限有向多重图，边为自然变换。[Diagram](Math/Topos/Diagram.lean) `Body.frame`、`Body.empty_iff`、`identifier_iff`：下列每类均以从所选形式空间到框架的自然变换为标识，能构成标识当且仅当为单态。

| 2001 稿类型 | 图与框架 |
| --- | --- |
| Simple | 唯一顶点名为空词，赋可表预层 `@M`。稿 16 页例 `OnMod_m` 取恒等标识。 |
| Syn | 单个已有名 `G`，无边，框架 `fun(G)`。 |
| Power | 单个已有名 `G`，无边，框架为内部幂 $\Omega^{\mathrm{fun}(G)}$。 |
| Limit | 框架为图的极限，投影由框架指向各顶点，离散图得积。 |
| Colimit | 框架为余极限，余锥由各顶点指向框架，离散图得余积。 |

**方向与反例。** 后记省 Syn。`singleIso`、`asSingle_recovers`、`rename_coordinate` 用单点图保留改名的坐标。`rename_iff`：给定标识，每个地址每个目标坐标有唯一原像恰需逐地址满射；`missing_coordinate` 取 2 嵌入 3，漏掉坐标 2。[Forms](Math/Topos/Forms.lean) 的时间窗语义另选全函数层、二元积、二元余积、逐窗取幂再层化四种构造。

`schedule_iff`：有限依赖图有拓扑排序当且仅当无环。取非空且互异的形式名、逐条许可条件和对所有合法前驱输入有定义的构造函数，`Program.existsUnique`、`Program.independent`、`Program.resolves` 给唯一解、任两排序同值及引用空间一致性。`PitchExample.swapped` 将改名和取幂交换排序而同值，`self_reference` 排除自环的排序。

**版本转换。** 2002 年 Definition 3 第 (iii) 项给标识方向，第 (iv) 项给各类图。按 2004 年后记第 82 页 Remark 2，`Body.revise` 只把 Syn 改为单点 Limit。沿框架同构，`Entry.recover` 取回原标识，`Entry.image_iff` 双向保留像成员资格，无须标识满射。`Program.revise_resolves` 保留已求值程序的引用和空间。

<a id="source-49-4"></a>

### 49.4　内部幂与逐窗取幂

**来源。** §2.2 稿 13 页写 $(\Omega^F)(A)=\mathrm{Sub}(@A\times F)$。数学依据为 Mathlib v4.34.0 的预层指数伴随与子对象分类子。[Power](Math/Topos/Power.lean) `powerSubobject` 对任意小范畴上的类型值预层 $F,H$ 给双向对应 $\mathrm{Hom}(H,\Omega^F)\simeq\mathrm{Sub}(H\times F)$；`power_natural` 对任意 $k:K\to H$ 把预合成对应到沿 $k\times1_F$ 拉回。`powerSections` 取 $H=@A$ 还原原式。

**反例与离散情形。** 时间窗 `rawPower` 对每窗截面集取幂集，限制取直接像，再层化。[TerminalPower](Math/Topos/TerminalPower.lean) `truthOpens` 把终对象内部幂的整体截面对应到开集。谢尔宾斯基空间开集为 $\varnothing,\{1\},X$，`internalThree`、`rawTwo` 分别给 3、2 个整体截面，排除一般等价。离散底上 `discreteSections` 对任意层把截面分解为单点截面族；`discreteRaw` 对任意预层和任意开窗给单点截面子集族。`discreteTruth` 比较的是终对象的两种整体截面。

<a id="source-49-5"></a>

### 49.5　递归解释、初代数与终余代数

**来源。** 形式和具名对象沿用 §2.2、§2.4。Adámek（1974）*Free algebras and automata realizations in the language of categories*，15(4)，589–602 页，研究自由代数构造与收敛。库内采用[可数链版本](Blueprint/src/p4recursion.tex)，复用 Mathlib `Endofunctor.Algebra` 和 `Functor.pi`。

**方向。** [Recursion](Math/Topos/Recursion.lean) `Program.wellFounded_unique` 在 `Type 0` 指标、良基依赖、合法前驱上全定义时给方程唯一解，允许无限指标。`objects_unique` 固定地址求对象族，`Named.wellFounded_unique` 对逐名指定的地址与空间求解。任意对象属 `Type u`、态射属 `Type v` 的范畴，给初对象、自函子迭代链的余极限余锥及函子保持此余极限时，`initialAlgebra` 构造初代数；`terminalCoalgebra` 在反范畴取对偶条件。`initialIso`、`terminalIso` 给各自唯一到同构。小地址范畴 $D$ 上的具名预层族以 `String` 索引，`Named.initial`、`Named.terminal` 要求输出只依赖同名输入，逐分量组装泛性质。

**反例。** `SelfReference.no_solution`、`multiple_solutions` 固定名称，二元常值预层的交换自指无坐标解，恒等自指有两个。这里的唯一性指坐标方程的解；前述同构比较带结构的代数或余代数。

**互相引用的音列。** 专著第 86 页以无穷乘积解 `Limit(Pitch,PitchSequence)`。库内对任意小指标集、后继函数 σ 和预层族 P 取 `(FX)ᵢ = Pᵢ × X_{σ(i)}`。`Sequence.terminal` 直接构造终余代数，`trace_natural` 保证逐项读数与变址交换，`Duet.period`、`notes_read` 从两个方向读出交替的 C 和 E。此处允许一个名称引用另一名称，区别于上面的逐分量构造。

<a id="source-49-6"></a>

### 49.6　局部作品、重叠和名称

**来源。** Stacks Project Definition 6.7.1 给开覆盖上截面相容及唯一粘合。库内[局部作品](Math/Topos/Descent.lean)固定时间窗形式层 $S$ 和开覆盖 $V=\bigcup U_i$；每个 $W\subseteq U_i$ 上给到公共坐标系的双射 $d_i(W)$，须与所有限制交换。

**方向与反例。** 过渡 $g_{ji}=d_j^{-1}d_i$，`change_cut`、`cocycle` 推出限制相容和三重交上 $g_{kj}g_{ji}=g_{ki}$。`compatible_iff`、`descent`：重叠上 $g_{ji}(x_i|_W)=x_j|_W$ 当且仅当给定任一整体名后有唯一整体作品，坐标限制为各 $d_i(x_i)$。正向粘合公共坐标，反向限制整体截面。`exact_names` 另要求局部名全等于给定名。`retitle_iff`、`fits_iff_retitle` 允许逐窗独立置换名称；`distinct_names` 可选不同整体名，`unique_class` 按同坐标改名取商后唯一。[三拍例](Blueprint/src/p4descent.tex) `ThreeBeatExample.inconsistent_titles` 中 C–E 和 E–G 重叠于 E，坐标可合，保留 `opening` 与 `closing` 两个不同局部名则无解。

**直接给过渡映射。** [Transition](Math/Topos/Descent.lean) 只给各交窗上的双射和对限制的自然性。`cocycle_iff` 把三重交条件与每个 $W\subseteq U_i$ 上相容读数族到第 i 个坐标的满射性互推。`localEquiv` 在此条件下给双射。`global_iff` 对给定 $U_i\subseteq V$，将两两重叠相容与存在唯一还原各窗坐标的读数族互推，读数只涉及窗族覆盖的部分，无需另设覆盖或三重交条件。`realize` 再给定开覆盖、公共坐标系和名称，得到整体作品存在且唯一的充要条件。`corrected`、`wrong_key` 对照第二窗升半音时的坐标校正和直接拼接。见[蓝图](Blueprint/src/p4forms3.tex)。

## 50　符号学、诠释、媒体时间与手势

从播放日志可以读取事件及时间。指涉与评价还依赖给定解释，手势的相对节奏和绝对起点也需要不同观察量。

采用 Molino 三分法的英译转述、话题分析、音乐时间理论和连续手势模型。章节记录见[分析文献](Syntax/Analysis/Sources.md)、[风格与媒体资料](Syntax/Styles/Sources.md)；证明见[媒体蓝图](Blueprint/src/p4media.tex)与[相容评分、帧序列及反向变速](Blueprint/src/p4media3.tex)。

<a id="source-50-1"></a>

### 50.1　过程、痕迹与意图

**来源。** Nattiez《Music and Discourse: Toward a Semiology of Music》，Carolyn Abbate 英译，普林斯顿大学出版社，1990，导论和第 1 章转述 Molino 的生成过程、痕迹与接受者重构，允许生成与接受不同。Walton、Richardson、Chemero（2014）图 1 附近分列生成者留下痕迹和接受者回应痕迹。

**方向。** [Semiotics](Syntax/Analysis/Semiotics.lean) 只取获准过程 $x$，观察 $q(x)$ 为单声部拼写、时值与次序，意图为 $P(x)$。`decoder_iff`：实际痕迹像上存在唯一正确单值读法，当且仅当任意两获准过程同痕迹必同意图。必要性由同一函数等值给出；充分性在各非空纤维取共同值。`context_iff` 改用痕迹与语境的联合观察，[Observation](Math/Observation.lean) `possible_refinement` 给每个细分纤维的意图像包含于原像。

`allows_iff`、`intention_allowed`：每一过程的意图获接受者许可恰需每项痕迹的可能意图集包含于解释集。`reception_iff`、`reception_exact`：每个可实现痕迹的解释非空且只含对应意图，等价于有唯一正确读法且各解释集正好是其单点集。

**反例。** `Plan.signal`、`Plan.parade` 能同写 C4、E4、G4，时值 1、1、2 拍。`context_resolves`、`Example.strict_refinement` 以是否为号音的语境严格缩小歧义并取得唯一解。`Example.receiver_disagrees` 给解释集和意图像互不包含；`empty_convention` 中空解释满足逐项正确却无解码。

<a id="source-50-2"></a>

### 50.2　话题、叙事功能和评价

**来源。** Agawu《Playing with Signs》（1991）第 2 章 *Extroversive Semiosis: Topics as Signs* 定位话题与指涉，第 3 章定位开端、中段与结尾。Monelle《The Musical Topic: Hunt, Military, and Pastoral》（印第安纳大学出版社，2006）第三部分第 8–10 章，章名可由 Choice 书评目录核对，作军乐话题背景。

**关系与方向。** [Interpretation](Syntax/Styles/Interpretation.lean) `Reading` 分列话题、意义、修辞音型、所引声部、指涉、下一音期待及叙事功能，后五项由分析者给定。固定惯例和位置，要求话题有线索、话题与意义配对合规、功能符合位置、获准且未被排斥。开端预告、中段介入、结尾回忆、整段框定为库内对应。`inclusion_iff` 逐条检查旧解释在新线索、新许可内且未受新排斥。`cues_mono`、`permission_mono` 给增加线索或许可时解释集扩大或不变；`cues_eq_iff`、`permission_eq_iff` 给取等恰需每项新解释已有原线索或原许可，分别按改变的字段判断。`exclusion_anti`、`exclusion_eq_iff` 给增加排斥时缩小或不变，等号恰需无旧解释遭排斥。`Examples.contrast` 以 C–D–E 换为 C–E–G、加入引用许可、排斥上行音型分别见证严格变化。

**评分与反例。** `total_preorder` 用自然数评分容许并列，`Examples.plural` 给多组相容评分。`compatible_iff` 对任意解释集，审美偏好和情绪唤醒度两轴同时有相容评分恰需每条严格比较的两端都获准，且逐轴逐终点的所有有限比较链长度有界。必要性由每步至少增加一分给出，充分性取各终点链长的最小自然数上界。`Examples.tied` 中典礼低于通知和行进，后二者可并列；`Examples.conflicting` 再要求通知低于典礼便成环无解。

<a id="source-50-3"></a>

### 50.3　音乐时间、帧量化与两种回归

**来源。** Kramer《The Time of Music: New Meanings, New Temporalities, New Listening Strategies》（Schirmer，1988）§2.1 区别先前事件引出的线性关系与整体原则决定的非线性关系；*Postmodern Concepts of Musical Time* 讨论方向、叙事和多种运动速率。박은경 *The Study on the Analysis of Film Score viewed at the Leitmotif* 摘要涉及人物关联主题的重复发展。Lee、Lee（2005）*Automatic Synchronization of Background Music and Motion in Computer Animation* 摘要介绍音乐和动作特征点配对与时间调整。

1. **次序。** [MusicalTime](Syntax/Analysis/MusicalTime.lean) `whole_invariant` 给整体音域约束重排不变，C–D–E、C–E–D 的上行性不同。`simultaneous_return` 给两层共同复位恰需间隔为周期最小公倍数的倍数。[Media](Syntax/Styles/Media.lean) `Screening.displayed_order` 在单调变速下保留演奏秒数和帧号弱序。[MediaTime](Syntax/Styles/MediaTime.lean) `weak_order_iff` 以所有自然数编号的非降事件列刻画单调性；非降映射严格保序当且仅当单射（`strict_iff`），严格有序的一对失去严格次序恰为同像（`loss_iff`）。
2. **量化。** [Film](Syntax/Styles/Film.lean) `frameAt` 用固定帧率、正速度和正每拍格数，最近帧半格向上。`cell_iff`、`frame_loss_iff` 以同一左闭右开取整区间刻画碰撞；`finite_collision` 在严格递增的 $n$ 个刻度都映到小于 $m$ 的帧且 $m<n$ 时给碰撞。`clip_iff`、`collision_iff` 对单事件截窗后记录相同恰为同帧或两帧均在窗外。`boundaries` 取每秒 24 帧、每分钟 120 拍、每拍 480 格，第 19、20 格分别进帧 0、1，窗 $[1,2)$ 同时删除第 19、60 格。
3. **序列。** 两个时钟、两列有限非降刻度和非降演奏变换取同一半开帧窗。`sequence_collision_iff`：截断记录相同恰需逐个窗内帧号的重数相同，反向用非降排列唯一性。`unordered_frames` 以 `[0,48,96]` 和 `[0,96,48]` 说明去掉次序会失败。
4. **回归。** [Narrative](Syntax/Analysis/Narrative.lean) 另给故事时点和指涉。较晚位置同一非空指涉和同一故事时点构成叙事回归；[主题回归](Syntax/Styles/Media.lean#L90) 要求谱序前进、原主题至少两音且时长均正，存在移调或倒影与正时值伸缩使逐音坐标相合。[joint_iff](Syntax/Styles/MediaTime.lean#L147) 固定变换 `v`，在谱序和帧号都严格前进时，`Changed v` 与叙事回归同时成立 ⇔ 影片线索满足 `Recurrence v` 且故事时点相同。`Examples.screening`、`Examples.independent` 取第 0、4、8 拍，帧号 0、48、96，四拍相位相同。C–E–G 变为 D–F♯–A 时队伍变为使者、故事时点 10 退至 2，只有主题回归；第三段 C–D–E 回到队伍和时点 10，首音程排除主题回归。

<a id="source-50-4"></a>

### 50.4　手势的重参数化、同步与通道

**来源。** 49 所列 Mazzola、Andreatta（2007）一文，手势部分采用摘要中的连续变化与多层组织。库内 [Gesture](Syntax/Styles/Gesture.lean) 取 Mathlib `Path`，提示、指挥、舞步和演奏动作均用单位区间连续路径，动作时长为正。

**连接与反向。** `retime_range`、`retime_order` 对连续、严格递增、固定端点的时间变换 $f$ 保持轨迹像和参数次序。`joined_iff`：平分时间的连接存在恰需前终点等于后起点；`reverse_join` 反向交换两段。置 $s(t)=1-t$，`reverse_retimed` 把先变速再反向改写为反向路径按 $s\circ f\circ s$ 变速。`reverse_same_clock_iff` 在路径单射时两次序沿用同一时钟相同恰需 $f(1-t)=1-f(t)$ 对所有 $t$ 成立。`Example.conducting_return` 以恒等路径、$f(t)=t^2$ 在半程得 1/4 与 3/4；`Example.stationary_return` 中静止路径使对称条件失去必要性。

**同步和观测。** `sync_iff` 对任意非空演奏者集，逐标记有公共时点恰需任意有序两人的起音差不超过两容差之和，充分性取左端点上确界。`exact_sync_iff` 给零容差下起音齐同，`Example.duet_sync` 给两人延迟绝对值至多两倍共同容差。`recoverable_iff` 在实际输出像上要求唯一读取。视觉记录起音和姿态，触觉记录相对基准拍的起音，听觉记录起音与频率。`rhythm_iff`：三通道各自均可恢复的属性恰为经相对起音列唯一分解的属性；`recovers_intervals` 给任两拍时距。`Example.absolute_lost` 把起音全推迟一秒，触觉记录不变，绝对起音改变。

<a id="source-limits"></a>

## 52.1–2　正文未得及核对范围

下表按[集成树来源记录](PLAN4-Sources.md)区分缺件。只有章节背景、摘要或转述的项目，原作者更细的量词和反例均待取得对应段落后登记。

| 编号 | 尚缺正文、版本或精确定位 | 已有依据的边界 |
| --- | --- | --- |
| 45.1 | OpenStax、Smith 的版年未全载；Lelas、Pezer 的公式定位为作者稿 | 分别保留两部教材的节号、Modal Expansion 和作者稿式号。 |
| 45.2、46.4 | 《Auditory Neuroscience》第 3 章本批未核正文页码；Middlebrooks、Green（1991）及 Bregman（1990）本批未得正文 | 只沿用库内章目与听觉场景背景；46.4 的双耳几何和起音任务另有实核段落。 |
| 45.3、45.4 | Barthet 等（2010）未得正文；Allen、Berkley（1979）和 Joyce（1975）未核全文 | 分别为起音、房间卷积和混响书目。10% 至 90% 窗、离散路径增益与扩散场损耗按库内约定。 |
| 46.1、46.3 | Sethares 另列的「频谱与音阶」未列对应原命题；Jesteadt 等（1982）仅书目 | 前者采用 1993 年论文图 1 前同频纯音，后者只定位前向掩蔽。 |
| 47.1–3 | Miller 等（1994）本批未得正文；Adler 第四版、Sandell（1995）未列本库音域端点和校准式的原文定位 | 换声区、打击乐恢复时间、等级与掩蔽功率的换算均取输入。 |
| 47.4 | Datseris 等的记录定位到式 (1)，未载年份；Honing、de Haas（2008）采用摘要 | 比率、曲内均值与速度效应须分别核对；固定折点为库内选择。 |
| 48.1、48.2 | Lerdahl、Krumhansl（2007）只列调性空间与张力背景；Narmour（1990）未列具体章节评分表 | 混合调式取本库五层；五项量化来自 2002 年实验论文表 1、2。探测音的原始逐次评分与方差另缺。 |
| 48.3–6 | Shannon 定位 §6；吉布斯系综为库内定义；Pearce、Wiggins 与 Last、Penrose 仅列文章或著作范围，原定理的章节及编号待核 | 逐纤维恢复、降温、派生终止、齐次时间窗内的独立标记及可测编号都按库内命题登记。Xenakis 的 196 格计数有独立章目。 |
| 49.1–4 | 《The Topos of Music》（2002）第 62–64 页及附录 E.3 已核，第 6 章其余各页除第 86 页外仍仅目录定位 | 2001 稿、2004 同文与后记逐版列明，Montiel 只作转述。四类时间窗构造也单列。 |
| 49.5–6 | Adámek（1974）已定位论文页段，原定理编号及其完整假设待核。Stacks Project 定位 Definition 6.7.1 | 可数链的保持性、固定层的局部坐标及改名均为本库使用范围。 |
| 50.1–2 | Molino 经 Nattiez 英译本转述；Agawu（1991）第 2 章仅核书目，第 3 章仅列主题；Monelle 章名据书评目录 | 三分法有 Walton 等图 1 的独立参照。修辞、引用、功能、线索、许可及严格评价关系均需分析者给出。 |
| 50.3–4 | Kramer 后文未列版年和段落；电影配乐研究与 Lee、Lee（2005）采用摘要；Mazzola、Andreatta（2007）手势部分采用摘要 | 叙事时间、取整、通道内容和时间变换是形式化参数。49.1 的同篇第 40 页有单独核对记录。 |

<a id="open-statements"></a>

## 52.3　最小待证陈述和依赖

**空地址的范围。** 49.2 已按附录 E.3 核对标量同态、箭头方向、恒等与复合。若将所有环的空地址合并为一个附加初对象，则由 [Indexed.fromEmpty](Math/Topos/EmptyAddress.lean#L107)，要逐个空源及目标保留原箭头集的双射，需相应的保幺环同态恰有一个。[Indexed.distinct](Math/Topos/EmptyAddress.lean#L129) 以同一空函数上的两个不同投影排除无条件恢复。

**文献规则与库内模型的适用边界。** 下表列从现有形式化扩大到相应原规则时的最小核对条件，独立于上文已证结论。未经原文确定的公式和实测参数保留为输入。

| 编号 | 最小陈述或核对条件 | 依赖 |
| --- | --- | --- |
| 45.2、46.3–4 | 对给定实验条件和同一观察，先检验欲解码的标签在观察纤维内是否恒定。不同延迟或任务导致标签不同时须保留该条件。 | 逐试次标签、频谱、时间次序、听觉任务及 [Observation](Math/Observation.lean) 的 `unique_factor_iff`。`no_static_decoder` 仅排除上述掩蔽模型中对所有延迟有效的静态解码。基频、方向、音流各需另给观察函数与标签。 |
| 45.3–4、47.3 | 若将实测记录代入模型，逐窗核实共同阻抗与交叉项、逐路径增益界、每一活跃时刻的 `Calibration` 等式；三组假设独立。 | 同步压力样本、方向与通道标定、反射增益界、探测功率和听阈。`additive_iff`、`reflection_tail`、`clear_throughout` 已给条件成立时的推论。 |
| 47.1 | 若纳入表外规则 4，逐个连续三音比较原评分与保留前两音及指法的状态转移评分。 | Parncutt 等三音条款、评分参数、`Fingerings` 的相邻候选及 `Paths` 状态。80 到 24 只核可行性。 |
| 47.2、47.4 | 若按完整标准接收小数半音，须在该坐标域重核正逆移调和音域对应；若估计速度相关摇摆比，须逐曲核实离拍点和均值的观测定义。 | MusicXML `semitones`、对应音高类型与 `rangeEquiv`；逐拍数据、速度与 Datseris 等式 (1)。两者不改变整数移调与固定折点的证明。 |
| 48.1–2 | 若归于指定版本，先在相同调、级数和音级上逐层核 `layer`、`strength`、`attraction` 的定义；独立核各实验表的音程阈值和未定情形。 | 调性原文的层与张力公式、实验表 1、2 和整数半音编码。听者偏好如何合成另需评分数据。 |
| 49.3 | 固定从地址预层到时间窗层的比较函子及两个已配对的子形式。先取二元离散图，检验极限框架经函子映射后到两子形式解释之积的典范映射是否为同构，并核对标识复合。 | 后记 Definition 1、[Body.frame](Math/Topos/Diagram.lean#L53) 和 [Form.interpret](Math/Topos/Forms.lean#L58)。比较函子及子形式的对应需另给。`Body.frameIso` 只处理同一地址范畴上的版本转换；49.4 的三值对二值反例排除无条件替换内部幂。 |
| 49.6 | 若局部坐标只要求在给定同构作用下相合，先对两个覆盖窗检验能否选择重叠上严格相合的代表，再判任意两种选择粘合后是否同构。 | [unique_class](Math/Topos/Descent.lean#L123) 已处理同坐标改名。需另给改变坐标的同构作用及其与限制的相容条件。 |
| 50.1–4 | 对指定作品，分别核过程和痕迹是否属于许可关系、各比较的端点和链长是否满足 `compatible_iff`、帧窗是否保存重数、各通道能否读出相对时距。 | 生成与接受材料、惯例和位置标注、评价判断、时钟和采样映射。现有例均固定这些输入。 |

**已有形式证明的部分。** 48.3–6 的等号、支集、终止和独立时长，49.5 的良基与保持性条件，50.2–4 的比较链、异钟帧序列和镜像重参数化均已有上列声明。相应计划标记、原著核对和公共入口构建分别验收。
