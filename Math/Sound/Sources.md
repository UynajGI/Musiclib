# Sound 模块与测量来源

本页按 `Musiclib.Sound.*` 模块整理声学、听觉和音色 API 的用途、主要声明与依赖，并保留论文、量纲和测量条件。模块导航见[Math 模块索引](../README.md#和弦几何声学与演奏)，接收端测量见[Audio 服务](../../Services/Audio/README.md)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Sound/Modes` | `StringModel`、`Pipe`、`Mode`、`modalSpectrum`：弦/管模态与衰减振动 | `Acoustics.Roughness` | `Math.Sound.Modes` |
| `Sound/Waves` | `Waves`：模态波形及微分性质 | `Sound.Modes` | `Math.Sound.Waves` |
| `Sound/Orthogonality` | `Waves`：周期区间上的正交关系 | `Sound.Waves` | `Math.Sound.Orthogonality` |
| `Sound/Expansion` | `Expansion`：周期函数的傅里叶表示 | Mathlib Fourier/无穷和模块 | `Math.Sound.Expansion` |
| `Sound/Stiffness` | `Waves`：弦刚度修正和频率关系 | `Sound.Waves` | `Math.Sound.Stiffness` |
| `Sound/Oscillator` | `Oscillator`、`Scene`：阻尼振子和耦合振子 | `Sound.Scene`、`Sound.Waves` | `Math.Sound.Oscillator` |
| `Sound/VirtualPitch` | `fundamental_of_spacing`、`overtonePair_missing`：谐波列的缺失基频 | `Sound.Modes` | `Math.Sound.VirtualPitch` |
| `Sound/Resonance` | `Resonance`：谐波频率比、共振和分频近似 | `Sound.VirtualPitch` | `Math.Sound.Resonance` |
| `Sound/Room` | `convolve`、`Measurement`、`DiffuseRoom`：离散房间响应、RT60 与扩散声场 | `Core.Frequency` | `Math.Sound.Room` |
| `Sound/Propagation` | `Scene`、`DiffuseRoom`：自由场传播、方向辐射和房间路径 | `Sound.Scene` | `Math.Sound.Propagation` |
| `Sound/Levels` | `PressureWindow`：声压/能量窗与声级换算 | `Sound.Modes`、`Sound.Room` | `Math.Sound.Levels` |
| `Sound/Spatial` | `ReceiverPair`、`Binaural`：双耳到达时差、能量差与卷积 | `Sound.Room` | `Math.Sound.Spatial` |
| `Sound/Scene` | 声学场景与路径响应的组合模型 | `Sound.VirtualPitch`、`Sound.Timbre`、`Sound.Room` | `Math.Sound.Scene` |
| `Sound/Hearing` | `criticalWidth`、`erb`、`bandPower`、`MaskingModel`：听觉滤波与掩蔽 | `Acoustics.Roughness` | `Math.Sound.Hearing` |
| `Sound/Masking` | `Scene`：延迟相关的时间掩蔽 | `Sound.Gain`、`Sound.Scene` | `Math.Sound.Masking` |
| `Sound/Timbre` | `Envelope`、`Timbre`、`describe`、`distance`：音色特征 | `Sound.Hearing` | `Math.Sound.Timbre` |
| `Sound/Gain` | `Envelope`：输入相关增益和包络作用 | `Sound.Timbre` | `Math.Sound.Gain` |
| `Sound/Identification` | `Identification`：基于观测映射的声音辨识 | `Math.Observation`、`Sound.Spatial`、`Sound.VirtualPitch` | `Math.Sound.Identification` |
| `Sound/Streams` | `Streams`：音高/音色与起音连续性判据 | `Core.Pitch`、`Sound.Scene` | `Math.Sound.Streams` |

依赖列列出本库直接导入；Mathlib 依赖省略。各处物理近似、变量单位及测量引用见以下对应章节。

从[数学模型](../README.md#和弦几何声学与演奏)到[实测音频](../../Services/Audio/README.md)时，先确定记录量是压强、功率、声级还是阈值。两个声源相加时需保留相位或另给交叉项条件；按频带判断[配器余量](../../Syntax/Instruments/Sources.md)还要统一校准、参考量和观测时段。

| 要比较的量 | 建模条件 | 复核位置 |
| --- | --- | --- |
| 周期与频率 | 区分弦位移和气柱声压的边界条件 | [振动模态](#弦气柱和模态) · [缺失基频](#缺失基频) |
| 频带与听觉反应 | 给出滤波带宽、遮蔽声与目标声的相对起音 | [传播和时间掩蔽](#耦合传播与时间掩蔽) · [听觉滤波](#听觉滤波掩蔽与响度) |
| 接收端响应 | 固定位置、方向、时窗和采样率后比较左右耳 | [混响](#房间响应与混响) · [双耳定位](#双耳定位) |

## 弦、气柱和模态

- [OpenStax，《University Physics》，弦上的波速](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.04%3A_Wave_Speed_on_a_Stretched_String)及[驻波和共振](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.07%3A_Standing_Waves_and_Resonance)。`StringModel` 在两端固定、均匀柔弦和小振幅近似下取波速 `c = √(T/μ)`、基频 `c/(2L)`，张力用 N、线密度用 kg/m、长度用 m、频率用 Hz。`shape` 给出单位振幅振型，位置区间为 `[0,L]`。
- [OpenStax，《College Physics》17.5，气柱驻波](https://phys.libretexts.org/Bookshelves/College_Physics/College_Physics_1e_(OpenStax)/17%3A_Physics_of_Hearing/17.05%3A_Sound_Interference_and_Resonance-_Standing_Waves_in_Air_Columns)。`Pipe` 采用等截面理想管，忽略端部修正。两端开口的基频为 `c/(2L)`，单端封闭的基频为 `c/(4L)`。后者只保留奇次谐波。两类模型的编号都从 0 开始。
- [Julius O. Smith III，《Physical Audio Signal Processing》，Modal Expansion](https://www.dsprelated.com/freebooks/pasp/Modal_Expansion.html)。`Mode` 采用自由衰减解 `A exp(−dt) cos(2πft + φ)`，`d` 的单位为 s⁻¹，`t` 按秒计，物理区间为 `t ≥ 0`。每个分音可设独立衰减率，`d = 0` 对应无阻尼。`modalSpectrum` 在指定时刻取振幅包络，沿用 `Spectrum` 的集合语义，相同的频率与振幅对只保留一次。相位保留在 `displacement` 中。

## 耦合、传播与时间掩蔽

[Scene.lean](Scene.lean) 的双振子取相同的单位质量、相同的原有刚度和非负连接弹簧刚度。直接代入刚度矩阵求出同相与反相的角频率平方。[Leishman 与 Strong（2017）](https://doi.org/10.1121/1.4989016) 测量演奏中乐器向不同方向的声辐射，包含演奏者身体对声波的衍射和吸收。`intensity` 采用各向同性自由场近似，平均声强按功率除以球面积计算，物理取值为正半径。`spreading` 在此假设下给出距离加倍时声强降至四分之一的关系。`Radiation` 表示给定频带和方向相对自由场参照的非负均方根声压比。在同介质、相同特性阻抗的远场行波近似下，声强比为声压比平方。`directedRoom` 对同一出射方向的路径施加这个压力比，方向不同的路径需分别求和。`isotropic` 和 `shadow` 分别检查单位响应和该方向响应为零。实测方向、声级标定及插值需由测量数据指定。

离散路径用正整数距离、每单位距离的采样数和绝对值至多为一的反射系数，压力按距离倒数衰减。各反射的延迟以采样格为单位，路径相加后使用 `Room` 的离散卷积。建模背景参照 Fletcher 与 Rossing 的 *The Physics of Musical Instruments*（第二版，1998）和下文房间声学资料。

[Jesteadt、Bacon 与 Lehman（1982）](https://doi.org/10.1121/1.387576) 研究同频正弦掩蔽音与探测音的前向掩蔽，考察频率、掩蔽声级和探测音延迟的影响。`temporal` 沿用下节带内功率模型。库内选用 `1/(1+|lag|·rate)` 缩放掩蔽声贡献，探测音较晚时取前向参数，较早时取后向参数。衰减函数、后向分支和 `asymmetry` 中的前向速率 1、后向速率 3 均为本库建模选择。`coincident` 证明延迟为零时还原 `Masked`。

音流组织参照 Bregman 的 *Auditory Scene Analysis*（1990）。`coherent` 分别限制相邻起奏间隔及频差和音色距离的加权和。`grounded` 要求基频与音色描述来自相同的输入频谱。权重和容差为本库试算参数。[Wu 等的两项音流实验](../../Services/Audio/README.md#音流分组的听者留出)分别按起奏间隔、半音差和全部实验条件比较留出听者的漏报率与整合报告比例。这里估计条件均值。音色距离和前、后向掩蔽的衰减参数另待实测。

## 听觉滤波、掩蔽与响度

- `criticalWidth` 采用 [Zwicker 与 Terhardt（1980）](https://doi.org/10.1121/1.385079) 的临界带宽近似，系数见 [Völk（2015）式 (1)](https://pub.dega-akustik.de/DAGA_2015/data/articles/000054.pdf)。`erb` 采用 [Glasberg 与 Moore（1990）式 (3)](http://audres.org/stn/dlmsupp/DLM-refs/Glasberg1990HearRes47-103.pdf) 的等效矩形带宽，两式都将输入的 Hz 换为 kHz，输出 Hz。两种带宽可以分别传给 `bandPower`。
- [Moore（2008），Basic auditory processes involved in the analysis of speech sounds](https://pmc.ncbi.nlm.nih.gov/articles/PMC2606789/) 讨论掩蔽的功率谱模型。这里采用矩形通带近似，中心两侧的半带宽边界均包含在内。分音振幅按均方根值解释，忽略相位和交叉项，带内功率由振幅平方求和。`MaskingModel` 使用静听阈功率加带内掩蔽功率乘以指定系数，探测音须先超过静听阈。1 kHz 算例取静听阈 0、系数 1/2、掩蔽音振幅为探测音的 2 倍，比较 1050 Hz 与 1200 Hz。这组数值用于检验带内外分支。
- [Audio Engineering Interactive，From phon to sone](https://jhkramer.de/en/module/dezibel-phon)。`sone` 只解释响度级至少 40 phon 的区段，40 phon 为 1 sone，每增 10 phon 近似加倍。输入量是已知响度级，声压级到响度级的等响曲线需另给。

## 缺失基频

[《Auditory Neuroscience》第 3 章 Periodicity and Pitch Perception](https://auditoryneuroscience.org/htmlEd1/Chapter3.html) 讨论谐波的最大公约频率与知觉音高的关系。`VirtualPitch` 模块在频率为精确整数倍的理想条件下取所有分音的最大公约频率。`fundamental_of_spacing` 给出包含相邻谐波时的充分条件。`overtonePair_missing` 覆盖任意相邻的两个高次谐波，如 200 Hz、300 Hz 的共同基频为 100 Hz，50 Hz 也满足整数倍条件。该判定忽略振幅、听觉分辨率和失谐，书中还讨论了很高次谐波的实际知觉偏差。

## 音色特征

- [Peeters 等（2011），The Timbre Toolbox](https://doi.org/10.1121/1.3642604) 介绍频谱和时间描述量。[MathWorks，Spectral Descriptors](https://www.mathworks.com/help/audio/ug/spectral-descriptors.html) 列出频谱质心公式及幅度谱和功率谱两种选择。`centroid` 采用功率权重，将每个分音的均方根振幅平方除以总功率。`centroid_scale` 中的 `scale` 只调整频率。
- [Csound Journal，Csound Envelopes](https://csoundjournal.com/issue11/csoundEnvelopes.html) 及[线性分段包络示例](https://csoundjournal.com/ezine/summer1999/beginners/index.html)。`Envelope` 采用从 0 升至 1、衰减到持续电平、保持、释放到 0 的线性 ADSR 包络，假定衰减结束后才松键。时长以秒计。参照 [Barthet 等（2010），From Clarinet Control to Timbre Perception](https://doi.org/10.3813/AAA.918322)，选择上升段峰值的 10% 到 90% 对应的时间差作为 `riseTime`，在线性起音下恰为起音段总时长的 80%。
- `describe` 和 `Timbre.distance` 是本模块选取的三维特征和距离。质心、起音上升时间先分别除以统一的正参考频率、正参考时长，再与指定频带的功率占比组成向量，取曼哈顿距离。距离为零刻画特征向量相等。`pureTone_gain_invariant` 给出同一纯音改变振幅时三项特征均不变的例子。

## 房间响应与混响

扩散声场模型从能量随时间衰减推算混响时间。卷积模型使用指定位置的脉冲响应。比较两者前，应检查时窗是否包含所需的衰减段。

- [Allen 与 Berkley（1979），Image method for efficiently simulating small-room acoustics](https://doi.org/10.1121/1.382599) 描述由房间脉冲响应与输入卷积得到混响信号。`convolve` 使用因果、线性、时不变的离散系统，负时间输入取零。`tap` 的延迟为整数个采样，`echo` 取单位直达声和一次反射作检验。脉冲响应由调用方给出。
- [Schroeder（1965），New Method of Measuring Reverberation Time](https://doi.org/10.1121/1.1909343) 和[混响时间的定义及测量综述](https://doi.org/10.1121/1.1942747)。`Measurement` 从直达声起算，取前 `N` 个样本。`tailEnergy` 反向累加第 `n` 点至 `N−1` 点的响应平方，`decay` 除以全窗总能量。能量比 `10⁻⁶` 对应 `10 log₁₀(10⁻⁶) = −60 dB`。`rt60` 取首个达到或低于该值的采样点，按采样率换为秒。若仅在空尾段 `n = N` 过阈则返回 `none`。`weak_reflection` 与 `truncated_reflection` 用两点记录检验此区别。该估计假定噪声可忽略，直接取过阈时刻，未做噪声补偿和拟合外推。
- [Joyce（1975），Sabine’s reverberation time and ergodic auditoriums](https://doi.org/10.1121/1.380711)。`DiffuseRoom` 采用扩散声场、弱吸收近似，忽略空气吸收。平均自由程取 `4V/S`，于是按声速 `c` 与平均吸声系数 `α` 设能量损耗率 `λ = cSα/(4V)`。令 `exp(−λt)` 降至百万分之一，得 `t = 6 ln(10)/λ`。`V` 用 m³、`S` 用 m²、`c` 用 m/s，`0 < α ≤ 1`。

### 接收位置与辐射方向

[三个房间的实测对照](../../Services/Audio/README.md#三个房间的双耳脉冲响应)用同方位的近点抵消共同起始偏移，逐耳比较远点相对到达时刻与两带能量差。频带增益以传递函数模平方的带内平均计。方向和房间共同影响接收端响应。[TU Berlin 的乐器方向测量](../../Services/Audio/README.md#长笛与大提琴的方向响应)另用长笛和大提琴各 32 个方向的校准声压，对照训练方向的平均声压平方计算相对增益。`Radiation` 的输入对应增益的非负平方根。固定距离下的声压比用于比较方向。按说明书第 5 页的包络面法，以测量面 54.63 m² 和 32 个方向的能量平均值核对[长笛与大提琴单音的声功率级](../../Services/Audio/README.md#同音高力度与单音分音)，保留分音估计与全带实测的偏差。联合计算时把两种乐器沿同一方向的两带功率分别乘以双耳接收通道对应频带的增益，方向和房间响应来自独立测量。

## 双耳定位

[Middlebrooks 与 Green（1991），Sound Localization By Human Listeners](https://doi.org/10.1146/annurev.ps.42.020191.001031) 讨论方位角的双耳时间差和强度差线索。

- `ReceiverPair` 用间距 `d` 的两个点接收器近似双耳，忽略头部绕射。远场水平面波沿接收器连线的路程差由几何投影给出。角度 `θ` 从正前方向右以弧度量取，左耳到达时刻减去右耳到达时刻为 `d sin(θ)/c` 秒。`front_back` 给出前后混淆，`phase_unwrapped` 给出未跨越 `±π` 的充分条件。
- `Binaural` 的两条脉冲响应共用相同采样率和窗长。`listen` 分别与输入卷积。`ild` 在双耳单位脉冲响应上计算右侧与左侧的窗内能量比，按 `10 log₁₀(E右/E左)` 换为 dB。`stronger_right` 使用直达声相同、仅右侧有一次反射的例子。
