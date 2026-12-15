# Expectation 模块与模型来源

本页按 Lean 模块记录旋律期待、语料预测、探测音和时间窗计数的用途、主要声明及直接依赖，并保留对应实验与文献定位。模块属于 `Musiclib.Expectation.*`，认知基础见 [Cognition 模块索引](../README.md#认知预测与局部作品)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Expectation/Implication` | `Narmour.assess`：按前两段有向音程计算五项期待特征 | `Core.Pitch` | `Math.Expectation.Implication` |
| `Expectation/Rescaling` | `Narmour.profile_ratio`、`enlargement`：整数半音缩放下比较特征 | `Expectation.Implication` | `Math.Expectation.Rescaling` |
| `Expectation/Segmentation` | `Segmentation`：局部边界强度、极大值和谱段展开 | `Core.Time` | `Math.Expectation.Segmentation` |
| `Expectation/Corpus` | `Corpus`：离散序列 n 元组计数与条件频率估计 | `Core.Time`、`Cognition.InfoTheory` | `Math.Expectation.Corpus` |
| `Expectation/Response` | `Response.resolution`、`respond`：目标音到达时延与响应量 | `Expectation.Corpus` | `Math.Expectation.Response` |
| `Expectation/Probes` | `Probes`、`KK`：十二音级探测音剖面及评分模型 | `Cognition.TPS`、`Cognition.Ensemble` | `Math.Expectation.Probes` |
| `Expectation/Xenakis` | `Xenakis`、`Clock`：半开窗起音计数及齐次泊松时钟 | `Expectation.Corpus` | `Math.Expectation.Xenakis` |
| `Expectation/Integration` | `Fit`、`Views`、`Xenakis.Joint`：模型拟合、历史视角混合、独立过程叠加 | `Xenakis`、`Cognition.TPS`、`Cognition.Ensemble` | `Math.Expectation.Integration` |
| `Expectation/MarkedClock` | `Xenakis.Unordered`、`Clock`、`Enumeration`、`Label`：带音龄过程、给定总数和标记期望 | `Expectation.Xenakis` | `Math.Expectation.MarkedClock` |
| `Expectation/Prediction` | `Prediction`、`Grammar`：上下文预测与派生语法模型 | `Expectation.Integration` | `Math.Expectation.Prediction` |
| `Expectation/ContextKeys` | 上下文键的表示与比较 | `Expectation.Prediction` | `Math.Expectation.ContextKeys` |
| `Expectation/Derivations` | `Prediction.Grammar`：推导及其概率汇总 | `Expectation.Prediction` | `Math.Expectation.Derivations` |
| `Expectation/FibreWeights` | 推导纤维权重及推导到表层的概率汇总 | `Expectation.Prediction` | `Math.Expectation.FibreWeights` |
| `Expectation/Inference` | `Inference`：由认知信息处理模型导出的推断 | `Cognition.Processing` | `Math.Expectation.Inference` |

依赖列列出源码直接导入的本库模块；Mathlib 依赖省略。具体文献、实验读数及本库建模假设见下文分节。

同一个音可以作为前一音程的延续、一个片段的开端或时间窗中的一次新起音。比较预测时，用同一段历史和候选集合；比较声群时，先指定按起音、占用还是音对计数。固定窗口的起音数与窗口内某一时刻仍在发声的音数，差别来自起音时刻和持续时间的共同作用。

[认知与概率模块索引](../README.md#认知预测与局部作品)列出相关分布的定义与声明。[听者和作品留出](../../Services/Corpus/README.md#听者刺激和作品留出)另列训练作品、探测位置与有效试次。按作品平均时，每首贡献一个数；按试次平均时，记录较多的作品权重更大。

| 问题 | 观察单位 | 资料 |
| --- | --- | --- |
| 哪个音更符合前文？ | 旋律中的相邻音程、有限候选与给定评分 | [暗示与实现](#暗示与实现) · [旋律分段](#旋律分段) |
| 剖面能否推广到另一调式？ | 十二个音级的汇总评分 | [探测音与调性](#探测音评分与调性层级) |
| 一段时间内有多少次进入？ | 窗内新增起音，另计仍在发声的音 | [随机音乐与声群](#随机音乐与声群) |

## 暗示与实现

Eugene Narmour，*The Analysis and Cognition of Basic Melodic Structures: The Implication-Realization Model*，University of Chicago Press，1990。`Implication.lean` 采用 E. Glenn Schellenberg、Mayumi Adachi、Kelly T. Purdy 与 Margaret C. McKinnon 在 [Expectancy in Melody: Tests of Children and Adults](https://doi.org/10.1037/0096-3445.131.4.511)（2002，表 1、表 2 及相邻正文）给出的五项量化方法。

`assess` 假定前两音构成开放音程，第三音是候选实现。两段音程均按有向半音数计。至多五个半音预期同向且大小相似，至少七个半音预期改向且缩小。三全音的这两项返回 `none`。同向时大小差的容许值为三，改向时为二。转向同音反复计作改向，音区回归另要求严格反向，按距首音零、一、二个半音分别记三、二、一分。邻近性随第二段音程增加而减分，闭合度累计改向和缩小两项。

`return_excludes_shrinking` 解释五项预测间的一种冲突。一次回归只要获得正分，音程缩小就达不到闭合所需的阈值。`cde_continues` 与 `cdc_reverses` 可逐项对照表 1。`caf_closes` 与 `cab_continues_leap` 可对照表 2。五项保留为独立特征，听者如何整合特征仍需实验估计。

[Rescaling](Rescaling.lean) 保留两段均为有向整数半音的约定。`profile_ratio` 对任意正实数倍率比较上述五项，要求乘积仍为整数半音，不作取整。`enlargement` 在倍率至少为一时给相似与缩小的单向保持、音区回归和邻近性不增、闭合度不减。`ratio_three_halves` 将四半音和负二半音放大到六半音和负三半音，三全音使前两项均未定。这些比较是库内推论。

## 旋律分段

`Narmour.preferences` 允许任意有限列自然数评分，在非空的有限候选集上比较总分。`FourNotes.local_failure` 取音高 60、62、63、65，第一项加总所选边界的相邻半音距离，第二项给中间切点加两分。禁止相邻切点同时选取；一次操作至多增加和删除各一个切点。该邻域、加分及四音例均由库内指定，与上文实验表的五项预测分开。

Emilios Cambouropoulos，[The Local Boundary Detection Model (LBDM) and its Application in the Study of Expressive Timing](https://www.ofai.at/papers/oefai-tr-2001-11.pdf)，2001，第 2.1 节、图 1。`Segmentation.lean` 按半音数、起音间隔、前音结束至后音开始的休止时值分别计算强度，三项的上限依次为十二个半音、四拍、四拍。这里一拍取四分音符。连续休止累加，附在随后发声的音上，末尾休止不参与计算。

相邻间隔的变化率为 `|x − y| / (x + y)`，二者均为零时取零。区间强度为本区间长度乘以左右变化率之和。每条曲线除以自身最大值，全零曲线保持为零。沿用图 1 的实验权重 1/4、1/2、1/4。实现选取严格局部极大值，端点复制自身作为缺失的邻居，因此端点与等高平台不切分。`isolated_peak` 证明平稳背景上单个增大的间隔产生强度峰值。`flatten_phrases` 证明按次序拼合分段可还原带前置休止的发声音列。`wholeToneLine` 的两个算例仅改变中间休止，分段分别为四音一组和两音一组。

## 语料估计与风格统计

Marcus T. Pearce 与 Geraint A. Wiggins，[Expectation in Melody: The Influence of Context and Learning](https://doi.org/10.1525/mp.2006.23.5.377)，*Music Perception* 23(5)，2006，377–405。`Corpus.lean` 使用文中讨论的 n 元组频数与可变阶上下文。`pitchClasses` 把单声部转为十二平均律音级序列，忽略休止、音区和等音拼写。也可以直接提供其他离散字母表的观测序列。

`collect` 从左到右滑动，记录给定上下文之后的每一次实际观测。同一首内重叠的上下文均参与计数，每首开始时清空历史。`estimate` 输出有理数条件频率。上下文缺少后继时为 `none`，有后继却未观测到所问事件时为 `some 0`。`train` 将各阶非空频数表接入 `InfoTheory.ContextModel`，采用已有的最长后缀回退。零阶用全体事件的频率，空语料用传入的先验。`train` 采用未平滑估计。

[Pearce（2018）](https://doi.org/10.1111/nyas.13654) 综述听者如何从接触的音乐中学习统计规律，并据此预测后续事件。[Integration.lean](Integration.lean) 的 `Views` 采用本库选定的历史编码和混合方案。两种模型共享目标字母表，对各自的历史编码调用 `predict`，对两组预测作凸组合，再给均匀分布严格正的权重。历史可分别选用连续音列和从末音向前等距采样的音列。采样步长和两次混合的权重由调用者指定。`information` 给出本次惊奇度和加入事件前后的熵差。`full_support` 同时证明归一和每个事件概率严格为正。

[CadenceFit.lean](../../Syntax/Analysis/CadenceFit.lean) 的观测取 R278 第 5–6 小节片段女高 G♯4、F♯4、E4，标注取 E 大调 I–V–I。代价为 `TPS.delta` 加当前旋律音在候选三和弦外的罚分。两候选之间距离为 5。首个转移在 4、6 两个候选罚分中选 6，第二个转移比较留出误差。计分采用允许并列的最低代价，`modal` 证明其对应任意正温度下的分布众数。数据为原谱，调性和弦标注与候选集由本库给定。

`variation` 计算两组非空观测频率间的总变差距离。`style_support_gap` 给出第二组遗漏第一组某个事件时交叉熵和 KL 散度的值。两个音级序列 G–C–G–C–A、G–A–G–C–C 的主音频率均为 2/5，在 G 后的主音频率分别为 1 和 1/2。风格比较由选定的事件编码、语料和上下文决定。

## 探测音评分与调性层级

这里用大调评分选择参数，用小调评分评估误差。按听者或作品留出的试验另见[逐次实验记录](../../Services/Corpus/README.md#听者刺激和作品留出)。

[TPS](../Cognition/TPS.lean) 的 `mixed` 在大调、自然小调和和声小调上固定可见层，保留五度与和弦级数坐标。各完整层的基数依次为 1、2、3、7、12；删层对所有标签同时生效。`Observation.separates_iff` 把标签的零距离分离条件化为记录单射。`omitted_scale` 中两种小调在原点主和弦的距离由一降至零。这是对所选调性记录的数学推论，听者评分另见下列实验。

Carol L. Krumhansl 与 Edward J. Kessler，[Tracing the dynamic changes in perceived tonal organization in a spatial representation of musical keys](https://doi.org/10.1037/0033-295X.89.4.334)，*Psychological Review* 89(4)，1982，334–368。实验从半音阶的十二个音中选取单个探测音，让听者评价它与此前音阶、和弦或终止式的契合程度。[Probes.lean](Probes.lean) 使用音级相对主音从 0 至 11 的剖面。[数据读取](../../Services/Corpus/check_probes.py) 取 [music21 10.5.2](https://pypi.org/project/music21/10.5.2/#files) 的 `analysis/discrete.py` 中 `KrumhanslSchmuckler.getWeights` 所列大调和小调评分。运算单位为原值的百分之一。数据为汇总表，原始听者编号、单次评分及方差需另取实验记录。

大调各音级的等级取 `TPS.strength` 在 C 大调主和弦状态的值。小调模型把三、六、七级各降低半音，对应音级交换等级。默认测量是探测音与前文调性相符程度的汇总评分。这里自选线性关系和五组截距、斜率，按大调十二音级平方误差和最小取参。常数预测只用大调评分均值四舍五入到同一单位。`audit` 核对两组长度、所选参数、三种误差并要求小调留出误差低于常数模型。`modal` 用预测分的相反数作为能量，把最高分与正温度下的众数联系起来。`exact_profile` 用自拟整齐数据检查误差篡改和缺项。[重算命令](../../Services/Corpus/README.md)

## 期待、延迟和反应

Leonard B. Meyer，[Emotion and Meaning in Music](https://press.uchicago.edu/ucp/books/book/chicago/E/bo28551887.html)，1956，第 1、2 章，讨论反应倾向受到抑制与期待受阻。David Huron，[Sweet Anticipation: Music and the Psychology of Expectation](https://doi.org/10.7551/mitpress/6575.001.0001)，2006，第 1 章，区分事件前的想象与紧张，以及事件后的预测反馈、即时反应与评价。

`Response.lean` 用 `resolution` 测量目标音级首次出现时超过预定时刻的拍数。提前或准时到达记零，片段结束仍未出现记 `none`。`onset_after` 证明插入未出现目标的前段会将其首次到达时刻推迟该段的全部时值。

以下是本库为计算选取的心理假设。对非空后继样本，`respond` 以目标频率乘预想价值表示想象，以目标频率乘超时拍数表示紧张。预测命中取决于所闻事件是否为目标。即时反应由所闻事件的自信息达到给定比特阈值触发。评价由调用者提供，可以与即时反应独立。`fromContext` 在上下文无观测时返回 `none`。这些量的函数形式和阈值是建模选择，原著提供心理过程的区分。`tension_strict` 在超过预定时刻且目标频率为正时给出严格单调性，`reaction_iff` 证明有理数判定与 `InfoTheory.surprisal` 的阈值完全等价，涵盖零概率情形。

乐例在 G 后比较预期的 C 和低频的 A。后继样本中 C 有三次、A 有一次，设阈值为两比特。推迟一拍的 C 增加紧张且预测仍命中，准时出现的 A 触发即时反应，例中调用者赋予 A 正面评价。

## 随机音乐与声群

Iannis Xenakis，[Formalized Music: Thought and Mathematics in Composition](https://monoskop.org/images/7/74/Xenakis_Iannis_Formalized_Music_Thought_and_Mathematics_in_Composition.pdf)，修订版，Pendragon Press，1992，第 1 章 *Free Stochastic Music*。参见 *Achorripsis* 的泊松计数示例，七种音色与二十八个时间单位组成 196 个单元，每单元预设平均事件数 0.6。

`Xenakis.lean` 在左闭右开的有理时间窗内统计声群的起音点。音粒保留书写音高、音色、起音和持续时值。`cell` 按音色、音级或其组合统计，`cell_total` 证明有限分类的计数和等于起音总数。`density` 用于正长度窗口，单位为每四分音符的起音数。`weighted_density` 给出相邻时间窗合并的加权关系。`duet` 演示同一时刻的两个起音分别计数，窗前起音且持续到窗内的长音没有新增起音。

[Last 与 Penrose（2017），*Lectures on the Poisson Process*](https://doi.org/10.1017/9781316104477) 在一般测度空间上讨论泊松过程。本库将计数限定在时间窗上，`Clock` 采用齐次泊松过程假设。给定时长 `t`，每窗事件数服从参数为 `rate × t` 的泊松分布，相邻时段计数可加，不相交时间窗的计数相互独立。`increment_convolution` 给出独立时段计数相加的分布，`Clock.merge` 说明同窗两个独立声部的速率相加。`Clock.waiting_time` 将正速率下首次到达的指数分布函数与窗内零起音概率联系起来。`Clock.silence_product` 给出连续两个区间没有起音的概率。此处零起音允许旧音延续。概率过程描述选定的统计模型，演算无需随机抽样。

[Integration.lean](Integration.lean) 的 `Xenakis.Joint` 为叠加引入两项显式假设。同一窗口内两层计数相互独立。对任意有限组互不相交的窗口，各窗口的二维计数向量联合独立。`superpose` 逐窗将两个计数相加，据此证明叠加后仍满足 `Clock` 的独立性要求，速率为两层速率之和。`occupancy` 与 `pairs` 分别数某一时点的发声音和无序音对，半开区间的起音数另行计算。

[MarkedClock.lean](MarkedClock.lean) 将连续时间窗取为 $(a,a+T]$，其中 $a,T$ 非负，窗尾观察音龄 $y$ 满足 $0≤y<T$。只计本窗内开始的音。`Clock.conditional_split` 对相邻窗给出保留总数概率因子的二项分割恒等式。`Unordered` 另以给定音数、独立均匀音龄为条件模型。

`Clock.rankAge` 取后缀计数首次超过编号的有理长度下确界。`rank_counts` 对每个固定后缀长度几乎处处成立。`enumerate` 给出可测编号，`Enumeration.expectations` 也适用于任意满足同一计数条件的编号。时长变量在单独的概率空间上独立同分布，两个空间取乘积。`hit` 采用严格不等式 $y<d$，时长恰等于音龄时已停止发声。乐理解释取正时长；证明允许实值时长，非正时长贡献零。`Clock.distinct_mean` 在两个后缀的计数乘积中减去交集计数，去掉同音与自身的配对。`Clock.expectations` 给出三项期望 $λT,m,m²/2$，其中 $m=λ∫₀ᵀD((y,∞))dy$。`Clock.boundary` 单列空窗和零强度。上述编号、独立时长与期望推导均属库内模型。

`Clock.suffix_shift`、`distinct_shift` 对总起音数加权，`Enumeration.given_counts` 再取总数为 $n$ 的指示函数。在 $T>0$ 且该事件有正概率时，按全部 $n!$ 个置换均匀重新编号。`label_single`、`label_pair` 给单标签和不同标签对的音龄阈值概率。`label_survival` 对独立时长求平均，得到 $p$ 与 $p^2$。`given_means` 求出发声音数和无序音对数的条件均值 $np$ 与 $n(n-1)p^2/2$；`unordered_means` 比较这两项和独立均匀音龄模型的期望。`marked_total` 按总数分解期望，零质量事件贡献零。蓝图 `thm:p4clock-total`、`thm:p4clock-shift`、`thm:p4clock-labels`。

### 独立性与固定总数

`Xenakis.copied`、`fixed_one` 给出概率质量的算术关系。在 $λT>0$ 时，`Clock.copy_event` 用复制后取和为一的事件否定同一声部与自身独立；`Clock.fixed_total` 以同强度独立声部的总数为一作为条件事件，证明条件概率为正的两个单起音事件互斥。`texture` 对照有限谱上三个发声音、三个音对与同窗两个新起音。蓝图 `thm:p4clock-split`、`thm:p4clock-unordered`、`thm:p4clock-nested`、`thm:p4clock-enumerate`、`thm:p4clock-expectations`、`thm:p4clock-dependence`。
