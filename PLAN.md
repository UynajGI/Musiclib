# Musiclib 基础阶段归档（0–5）

阶段 0–5 的六组问题对应[证明蓝图第 1–6 章](Blueprint/README.md#记谱与结构)。各节保留原问题，并将后续结果链接到当前声明。库的构建和导入方法见[首页](README.md)，后续研究见[阶段 6–11](PLAN2-Review.md)。

从记谱到谱例复核，Lean 库分三步处理同一份输入。先在 [Core](Core/README.md) 确定音高拼写、事件和起音位置，再在 [Math](Math/README.md) 选择等价关系、变换或距离，最后在 [Syntax](Syntax/README.md) 检查给定声部和规则。原谱位置、测量和人工意见分别由[服务手册](Services/README.md)登记。定理假设与反例见[全库证明范围](THEORY.md)。

| 阶段 | 当时的问题 | 复核入口 |
| --- | --- | --- |
| 0–1 | 键号保留了什么信息？哪些音集经移调或倒影可以重合？ | [音高坐标](Core/Pitch.lean) · [集合分类](Math/SetTheory/Forte.lean) |
| 2–3 | 怎样比较调律误差、循环覆盖和声部移动？重叠的旋律何时能拼接？ | [等分律](Math/Tuning/EqualTemperament.lean) · [循环覆盖](Math/Rhythm/Classification.lean) · [和弦距离](Math/Geometry/VoiceLeading.lean) · [时间窗](Math/Topos/TimeSite.lean) |
| 4–5 | 给定一套规则，怎样找到合规的谱，又怎样回到原件核查？ | [有限搜索](Services/Synthesis/README.md) · [原谱审计](Services/Corpus/audit/README.md) · [命题审阅](Services/Formalization/README.md) |

## 0　先把音和时间写清楚

原计划把物理频率、对数音高、模八度的音高类和谱上的字母拼写分别定义。C♯ 和 D♭ 可以落在同一个键上，同时保有不同的书写音程。时值用非负有理数，节拍可以继续细分；多声部乐谱要能表达同时开始、先后接续和休止。现在 `Core` 还区分可以为负的时间点，提供有序节拍树、声部事件表和顺序／并行组合的谱树。[核心定义](Core.lean)

另一项目标是让读者从网页上的定理找回代码。蓝图用 `\lean{...}` 指出声明，`\uses{...}` 连到用过的定义和结果，`\leanok` 标明已形式化。CI 渲染网页，从公共导入核对名字，检查证明依赖的公理；项目把 `sorry` 警告当作构建错误。[蓝图的构建和检查](Blueprint/README.md)

谱面交换原先设想从带证明的 `CertifiedScore` 取出乐谱，再经 ScoreData 交给 MusicXML、MIDI、LilyPond 和外部合成器，也希望读入已有乐谱。现在能刻印和播放 BWV 269 的弱起。MusicXML 和 LilyPond 都有明确的回读子集，MIDI 回读键号和起止 tick。全曲众赞歌另用语料导入器处理延音等记号。[Lean Infoview 乐谱组件](Services/IO/ScoreWidget.lean)按声部显示音符、休止及原事件号。[谱面读写](Services/IO/README.md) · [语料导入](Services/Corpus/README.md)

## 1　十二音集合、三和弦与音网

这一阶段选用 Mathlib 的群作用来问，移调或倒影后，哪些性质还能保留？在十二个音级上有 12 种移调和 12 种倒影，合成阶为 24 的二面体群。原定的四个结果现已证明：`ForteClassCount` 用 Burnside 引理把 4096 个集合（含空集与全集）分成 224 类；`IntervalVectorInvariant` 说明六栏音程计数在变换下不变；`ZRelationExists` 给出计数相同、集合类不同的两个例子；`HexachordComplementTheorem` 证明任意六音集合与其余六音的音程计数相同。音列有先后之分，两列的前六音能否互补由 `HexachordalCombinatoriality` 单独讨论。[Forte 计数](Math/SetTheory/Forte.lean) · [音程与六音互补](Math/SetTheory/Basic.lean) · [十二音列](Math/SetTheory/HexachordalCombinatoriality.lean)

对 24 个大小三和弦，原计划从三种保留两个共同音的操作 P、L、R 出发。现有定理给出它们的对合性、所生成的二面体群，以及它和移调／倒影群的对偶：两者各自都能以唯一的群元素把一个三和弦变到另一个，并在这些和弦的置换群中互为中央化子。把三和弦画成三角形，沿三条边翻面就分别得到 P、L、R。无限音网按十二音的周期粘合后有 24 个三角面，其几何实现同胚于环面。[三和弦变换](Math/NeoRiemannian/Duality.lean) · [音网](Math/NeoRiemannian/Realization.lean)

## 2　纯律、音阶与节奏卡农

**律制。** 原目标是分清频率比组成的群、从中选出的音阶，以及把这些音程映到另一套律制的调律方法。在 `p` 限纯律中，可用素数不超过 `p`，音程群同构于整数格 $\mathbb Z^{\pi(p)}$。$3^m=2^n$ 对整数指数只可能在 $m=n=0$ 时成立。毕达哥拉斯音差 $3^{12}/2^{19}$、普通音差 $81/80$ 和两者之比 $32805/32768$ 都有严格音分界。19 等分的中全音映射消去普通音差，五限五声音阶给出具体的调律前后音级。[纯律音阶](Math/Tuning/JustScale.lean) · [音差](Math/Tuning/Commas.lean)

比较八度等分律时，原目标选用纯五度与纯大三度的误差平方和 $E_n=w_5|\epsilon_5(n)|^2+w_3|\epsilon_3(n)|^2$。库给出最近步、连分数逼近和相邻等分的比较。若和全部较低阶比较，把 $w_5$ 归一为 1，12 和 53 等分在 $0\le w_3\le10$ 胜出，31 等分在 $1/4\le w_3\le100$ 胜出。[平均律逼近](Math/Tuning/EqualTemperament.lean) · [权重范围](Math/Tuning/WeightedRanges.lean)

**音阶。** Clough–Myerson 的问题是，同样跨几个音级，从不同地方开始量，距离会差多少？库给出最大均匀（ME）音阶的取整标准形。当音级数至少为 2 且与八度的分割数互素时，每种跨级数恰有两种距离（Myhill 性质），并可用同一音程依次生成全部音级。十二音里，七音与五音的 ME 集合在移调下分别只有自然大调和大调五声音阶这一类，加入倒影后结论相同。[一般定理](Math/Tuning/Scale.lean) · [十二音分类](Math/Tuning/TwelveTone.lean)

**节奏。** 把音阶的位置换成循环中的拍位，就能用同一均匀条件研究欧几里得节奏。原计划要求从 Bjorklund 分组算法本身证明均匀性。现有证明从实际输出的脉冲串出发，算出使它与取整公式相合的循环切点。[Bjorklund 分组](Math/Rhythm/Bjorklund.lean)

Vuza 卡农要求节奏 $A$ 与声部进入时刻 $B$ 使每个拍位唯一写成 $a+b$，即 $A\oplus B=\mathbb Z_n$。两个集合各至少有两个元素，且均无非零平移周期。计划以 Hajós、Sands 的群分解问题为背景，目标是找出最小的 $n$。库给出 72 阶谱例，并用有限证书排除 1–71 阶的 Vuza 卡农。完整分类覆盖每个 $n>1$。六个算术族中的阶数也能精确铺砌，但任何铺砌的两因子中至少有一个具有非零平移周期。其余各阶都能构造两个因子均无非零周期的铺砌。[最小阶](Math/Rhythm/Minimum.lean) · [全阶分类](Math/Rhythm/Classification.lean)

### 这些定义在其他分支中的应用

逐声部拍号、相位、速度分段和不同长度音列的周期见[节拍层级](Math/Meter/Layers.lean)。[预测与声群](Math/Expectation/Integration.lean)覆盖两视角平滑、逐次惊奇度与熵变化、有限权重择优和联合独立条件下的时钟叠加。BWV 436 示例把一个转移留作验证。[探测音评分](Math/Expectation/Probes.lean)用 music21 所载大调剖面选参，留出小调剖面检验。后来另对[两组实验](Services/Corpus/README.md#听者刺激和作品留出)的 1,024 和 2,049 条有效试次做了分组复算。逐人呈现日志、缺失原因和两项研究的受试者重叠情况列在[17.1](PLAN3.md#分项证据)。

[耦合与听觉场景](Math/Sound/Scene.lean)覆盖双振子、球面扩散、离散反射路径、时间掩蔽与音流连续性。[配器校准](Syntax/Instruments/Orchestration.lean)把给定等级映射到指定频带功率，区分零余量与正余量。长笛、大提琴、吉他和竖琴的测量条件及听者阈值的留出误差见[音频实验](Services/Audio/README.md)。

[东亚版本](Syntax/EastAsia/Editions.lean)核对谱字和分段来源。[各地乐句](Syntax/Traditions/Performance.lean)在给定谱例中联合检查音列、节奏、段落与收束。后续[《御定曲谱》逐行索引](Services/Corpus/audit/world/README.md#御定曲谱逐行句韵与题签)覆盖 3,207 个非空原行；未核页影、独立传本和口传录音分别列在[19.1、19.2](PLAN3.md#分项证据)。

[爵士和声](Syntax/Styles/ModernJazz.lean)用 WJD 第 222 条独奏的六小节对照两种大三度循环。扩展音、共同旋律及四度叠置的例子采用自拟配音。[WJD 对齐报告](Services/Corpus/audit/world/README.md#对齐方法)另给独奏起音与和弦标签的配对方法。

[现代风格编配](Syntax/Styles/Arrangements.lean)逐句核对蓝调应答、循环和声与副歌、六个八分音符对四拍的错位、底鼓控制的增益曲线。[媒体配乐](Syntax/Styles/Media.lean)检查主题片段与画面帧对齐，以及双阈值下的连续转场。[波形测量](Services/Audio/README.md)和[实播日志](Services/Media/README.md)另列采样与播放条件。

## 3　和弦几何与作品的局部坐标

Tymoczko 的和弦空间把每个声部的音高绕成圆，再把只差声部次序的点看作同一个和弦，记作 $\mathbb T^n/S_n$。原计划要用 $L^1$、$L^2$ 距离衡量声部移动，并描述音级重复时和弦附近的空间形状。现在对每个有限 $1\le p<\infty$ 都有最短匹配和常速测地线。两音空间是莫比乌斯带，同音构成边界。对任意有限声部数，库用保持配置的有限置换群构造局部商，证明这些坐标图在重叠处相容。这些距离量的是声部实际移动量，音乐上的偏好仍需另设准则。[距离与测地线](Math/Geometry/Geodesics.lean) · [图册](Math/Geometry/Atlas.lean)

Mazzola 的音乐拓扑斯以有地址的音乐对象为起点。[基础模型](Math/Topos/Basic.lean)给出有址坐标的 Yoneda 对应。取时间开窗为地址时，在相交处一致的音级赋值能唯一粘合。[模地址变换](Math/Topos/ModuleAddress.lean)处理半线性映射与平移的复合、具名函数的拉回和差分恒等式。

后续在[阶段 16](PLAN3.md#分项证据)核对了标识方向和协调图。[标识](Math/Topos/Coordination.lean)为单态射当且仅当逐地址单射；从相容族恢复对象的存在性还需检查[标识像](Math/Topos/CoordinationImage.lean)。[框架](Math/Topos/Diagram.lean)与[局部坐标下降](Math/Topos/Descent.lean)分别处理图的解释和坐标粘合。两种地址模型间的比较及只在同构下相容的推广，见 [53.6 的积比较](Math/Topos/AddressWindows.lean)和 [53.7 的局部下降](Math/Topos/OrbitDescent.lean)。

## 4　对位练习、结构分析与作曲

### 后来的整谱分析

[BWV 436 的双重分析](Syntax/Analysis/Continuity.lean)对第 5–6 小节片段同时给出基本结构与 GTTM 四层证书。[全曲证书](Syntax/Analysis/FullScore.lean)从原谱时间和事件索引筛选三个层次。[13.3](PLAN3.md)将全曲独立分析列为缺项。

[音乐叙事](Syntax/Analysis/Narrative.lean)使用指定的故事时间、指涉及解释惯例，按原谱时间核对倒叙。任意多层的相位共同复归以各层周期换算后的最小公倍数为准，样本相等的证明限于给定观测窗口。作品叙事中的指涉与听者解释仍需独立标注。

[长程动机与曲式](Syntax/Phrase/Development.lean)按事件编号提取旋律，按有理时间核对相邻陈述的间隔。奏鸣曲五种教学方案检查展开有无、第二轮主调副题、回旋主题和独奏合奏交替，循环曲式检查跨乐章主题回归。BWV 436 两次终止的差异由全曲网格上的事件号、音高及起奏标志联查。[多主题赋格](Syntax/Polyphony/Combination.lean)在插部前后回查原谱，声部交换前后分别检查全谱对位。

[调性布局](Syntax/Harmony/Routes.lean)把各大调区的三和弦功能派生与四部原谱核对，回到主调由分析方案另行指定。[数字低音](Syntax/Harmony/Continuo.lean)支持逐列转写、小调八度规则、低音序进与终止组合。挂留终止区分允许重起与要求同一事件的读法，严格读法蕴含宽松读法。小调变音与终止版本采用库内参数，各底本的校勘范围见[和声资料](Syntax/Harmony/Sources.md)。

### 规则、派生和搜索

原计划让同一份谱可以换规则检查。`CounterpointRuleSet` 定义什么情况算硬违规、什么情况只加软罚分；`ValidCounterpoint` 表示两声部通过全部硬规则。已有 Fux 五类练习、自由节奏的众赞歌和帕莱斯特里纳规则，也允许读者写自己的规则。独立校验器能指出哪一拍、哪两个原事件触发了哪条规则。[规则与校验](Services/Validation/README.md)

语法研究从 Rohrmeier 的功能语法、调性音乐生成理论（GTTM）和申克分析取材。[功能派生](Syntax/Functional.lean)记录中心和弦、主音拼写与大小调；单旋律归约保留结构音。[双声部归约](Syntax/TonalReduction.lean)要求恰有两部，把上声部归约到 3–2–1，低音归约到 I–V–I，并在原谱中核对三对结构音是否同时发声。后续工作分别刻画功能和弦列的可解析条件、四声部结构时刻与 GTTM 的许可和偏好，适用词汇与参数见[模型条件](THEORY.md#模型条件)。

作曲部分让外部求解器找谱，由 Lean 检查。第一类对位已有可独立复查的 `CertifiedScore` 及音域证明。多模板搜索允许给每段每个位置指定有限个事件，按硬规则筛选，再按各软规则的权重和次数比较。在给定的完整有限域内，Lean 可以证明选中谱面的确切分数与最优性，也可证明无解。[作曲服务](Services/Synthesis/README.md)

原计划的两项延伸各有以下进展。

- **真实四声部片段的申克归约。** [BWV 436](Syntax/Analysis/Continuity.lean) 从六帧原谱出发，先核对女低重复起奏的四度到三度，再收去重复根音及男高经过音。保留的第 0、2、3 拍三帧均有完整大三和弦支撑。第 2 拍的外声部沿用第 1 拍的原事件。该片段的结构音与归约顺序为库内分析，仍需独立分析者核对。
- **两声部和三声部共同选谱。** [JointChoice](Syntax/Polyphony/JointChoice.lean) 将每声部的有限候选独立组合，检查同刻三音、所有声部对的进行和不协和音处理。最优解相对于给定候选表与总代价，包含同分并列和有候选而无合规谱的例子。[原有单声部模板](Syntax/FiniteSynthesis.lean) 仍可独立使用。

## 5　用真实谱本和论文检验解释

原计划希望以巴赫众赞歌检验对位规则，进而研究哪些该作为硬约束，哪些更像风格偏好。现有程序从固定的 music21 发行包读入 371 个编号、350 份源谱。导入器为每个编号写出一份 ScoreData JSON 乐谱和一份逐音定位表。Lean 读取这些 JSON，再核对每份谱都能原样编码回来。[单曲导出](Services/Corpus/details.py)可按编号生成一份或全批 `.lean` 乐谱，再与原 ScoreData 对照。[全曲导入](Services/Corpus/README.md)

[巴赫审计](Services/Corpus/audit/README.md)用 `chorale` 和 `palestrina` 两套规则查了 2,230 对人声，保留每条规则的分母和每次命中的原谱位置。R003 的平行五度在前者被罚 3 分，在后者是硬违规。报告挑出六处核对原谱。两套规则的 59 条硬命中和 37,061 条软命中逐条列出同刻低音、全谱和弦与正格终止候选，匹配不到的项目保留未知。同一时刻涉及多个配对或规则时分别计数。Fux 五类练习按每个定旋律音占一个练习小节的约定检查，4,460 种有向配对中有 9 对定旋律等时且无休止，其余 4,451 对单列为不适用。

后续[四声部众赞歌比较](Services/Corpus/audit/README.md#四声部跨作品比较)按相同规则和拍号核对巴赫 309 份、普雷托里乌斯 3 份。帕莱斯特里纳的 493 份跨体裁样本另列。终止筛查已覆盖全部事件边界，独立盲审的状态见[阶段 12](PLAN3.md#验收范围与记录)。

[PDF 草稿](Services/Formalization/pdf_draft.py)按页提取带段首标记的定义、命题和证明，写出经转义的待审蓝图草稿并记录文件、页文本及段落摘要。扫描页和跨页公式仍需对照原文。维护者另行写出 Lean 目标，语言模型给候选步骤，Lean 重放证明并检查公理。已登记的七个论文例子保留原来的人工审阅状态 `pending`。[论文示例](Services/Formalization/README.md)

[数学库入口](Musiclib.lean)只导入 `Core`、`Math` 和 `Syntax`。求解器、刻谱与媒体等外部依赖见[七项服务](Services/README.md)。后续工作见[阶段 6–11 对照稿](PLAN2-Review.md)、[阶段 12–22](PLAN3.md)与[阶段 23–52](PLAN4.md)。若按证明顺序阅读，见[蓝图导读](Blueprint/README.md)。
