# Musiclib

[全乐理领域形式化计划](PLAN4.md) · [第三版研究进度](PLAN3.md) · [跨编号查询原谱边界、规则命中与终止标注](Services/Corpus/audit/README.md#原谱边界索引)

在钢琴上，C♯4 和 D♭4 是同一个键。在谱上，C 到 C♯ 是增一度，C 到 D♭ 是小二度。Musiclib 用 Lean 4 写乐理，把这两种读谱方式都保留下来。你可以取一个音的键号来生成 MIDI，也可以保留字母和升降号，拿它检查和弦拼写或两声部的进行。[音高与音程](Core/Pitch.lean) · [试奏这两个音](Services/IO/README.md)

另一条读法是从乐谱往回找规则。巴赫众赞歌 R003 的男低音与男高音先唱 B2–F♯3，再一起上行到 E3–B3。两次都是纯五度。用库里的 `chorale` 规则检查，这处平行五度会被罚 3 分，整对声部仍通过。换成 `palestrina`，同一处平行五度就足以判为违规。两份报告都能指回原谱第 6 小节、距小节起点三个四分音符的位置。[运行校验器](Services/Validation/README.md) · [看原谱定位](Services/Corpus/audit/README.md)

`import Musiclib` 导入 [Core](Core.lean)、[Math](Math.lean) 和 [Syntax](Syntax.lean)。单个模块也能按文件路径导入，例如 `Core/Frequency.lean` 对应 `import Core.Frequency`，其中的声明在 `Musiclib.Core` 命名空间。想按定理读，可以从网页蓝图点进 Lean 声明。想运行谱例、查数据或重放证明，见下面的服务表。[在线蓝图](https://uynajgi.github.io/Musiclib/) · [最初的研究目标与现状](PLAN.md)

## Core 怎样记下一张谱

A4 按 440 Hz 计算。频率加倍，音高升一个八度，也就是 1200 音分。库用对数把频率比的乘法变成音程的加法。若只关心十二个音级，就把半音数按 12 取余，相隔八度的两个音得到同一结果。若要移调又要留住谱面的写法，音程还须记录在 C、D、E 等字母上走了几级。[频率](Core/Frequency.lean) · [记谱音高](Core/Pitch.lean)

以四分音符为一拍，时值可取非负分数，时间点可在零之前。节拍树把小拍分组，三个各占 1/3 拍的音正好占一拍。一个声部依次写音符和休止，各声部同时从零开始，结束最晚的声部决定全谱时长。[节拍、声部与乐谱](Core/Time.lean)

也可以把谱写成树，用 `.seq` 接续，用并行组合让两段同时进入。通用的 `ScoreTree α D` 可以自选音高和时值标签。`Algebraic.Score α` 已把时值设为 `Duration`，`.note` 先写时值再写音高。下面先奏一拍 C，再写一个零拍休止。解释成 `Score` 后，这两个事件还在同一轨上。

```lean
import Core.AlgebraicScore
open Musiclib.Core

def c : SpelledPitch := ⟨.C, 0, 4⟩
def phrase : Algebraic.Score SpelledPitch := .seq (.note 1 c) (.rest 0)
example : (phrase.interpret id).voices = [⟨[.note c 1, .rest 0]⟩] := by decide +kernel
```

逐轨解释器用轨号对齐前后两段。如果前段的两轨分别长一拍和两拍，第一轨先补一拍休止，后段两轨都在第二拍末进入。解释保持总时长。只要每个叶子的时值都大于零，输出事件和补入的休止也都大于零。自定义时值标签时可用 `Algebraic.Trackwise.interpret pitch length` 指定音高和时值的读法。[通用谱树](Core/ScoreTree.lean) · [逐轨解释](Core/AlgebraicScore.lean)

## 从音级集合到局部旋律的六个问题

### 十二个音级能组成多少类和弦？

把十二个音级编号为 0 至 11。移调把每个数都加上同一个数，倒影把 `x` 变成 `k − x`，都按 12 取余。能通过这些变换（合称 T/I）互相得到的集合归入同一 Forte 集合类。十二个音级有 4096 个子集，空集、全集也算。按 Burnside 引理，把每种变换保持不动的集合数取平均，正好得到 **224 类**。[T/I 作用](Math/SetTheory/Basic.lean) · [Forte 计数](Math/SetTheory/Forte.lean)

另一种比较方法是数音程。把每对不同的音按最短距离分进一到六个半音这六栏，得到音程向量。移调和倒影都保留它，但 `{0,1,4,6}` 与 `{0,1,3,7}` 六栏相同，却分属两个集合类，这叫 Z 关系。从十二音里任选六个，其余六个的音程向量也必然相同。若写的是十二音**列**，次序还起作用。两列的前六音互相补全十二音，就称这两列具有六音组合性。半音上行音列与它整体升高六个半音的版本就是一例。[音程与互补](Math/SetTheory/Basic.lean) · [音列](Math/SetTheory/HexachordalCombinatoriality.lean)

### 从 C 大三和弦走到哪个和弦？

P、L、R 是三种各保留两个共同音的变换。从 C 大三和弦出发，P 到 C 小三和弦，L 到 E 小三和弦，R 到 A 小三和弦。再做一次同样的变换就会回来。它们生成的群与阶为 24 的二面体群同构。它和 T/I 分别作用在全部 24 个大小三和弦上。任选两个三和弦，两群各有唯一一个元素能把前者变成后者。两群还互为中央化子，即与一群中**每个**变换都可交换顺序的置换，恰好组成另一群。[三和弦](Math/NeoRiemannian/Basic.lean) · [两群的对偶](Math/NeoRiemannian/Duality.lean)

Tonnetz（音网）把音级画成顶点，把三和弦画成三角形。跨过一条边就换掉第三个音，对应一次 P、L 或 R。在沿五度和大三度展开的无限格上，这些翻面会重复。按周期识别同一点后，只余 12 个顶点、36 条边、24 个三角形。把这些面拼起来得到环面，也就是两个圆的乘积。[无限音网](Math/NeoRiemannian/Lattice.lean) · [三角形与环面](Math/NeoRiemannian/Realization.lean)

### 怎样调准五度和大三度？哪些音组成均匀的音阶？

纯律用频率比写音程。纯五度是 3/2，纯大三度是 5/4。`p` 限纯律只许用不超过 `p` 的素数来组成比值，每个比值都由这些素数的整数指数唯一决定。一条音阶从这一整群音程中挑音，在一个八度内从 1 起严格递增。例如五限纯律的五声音阶取 `1、9/8、5/4、3/2、5/3`。把一个八度平分为 19 步，库中的中全音调律把它们放在第 `0、3、6、11、14` 步。[纯律坐标](Math/Tuning/Basic.lean) · [纯律音阶](Math/Tuning/JustScale.lean)

连续叠十二个纯五度比七个八度略高，两者之比 `3¹²/2¹⁹` 叫毕达哥拉斯音差，介于 23 与 24 音分之间。普通音差 `81/80` 介于 21 与 22 音分之间，两种音差的比 `32805/32768`（schisma）介于 1 与 2 音分之间。19 等分律的 11 步五度比「纯五度缩窄三分之一普通音差」低不到 0.1 音分。[音差界](Math/Tuning/Commas.lean)

八度等分律（EDO）用整数步逼近五度和大三度。库分别取最近的一步，按权重合计两项误差的平方。在非负且不全为零的权重下，12、31、53 等分各自都胜过左右相邻的两种等分。若和**所有较低阶**比较，固定五度权重为 1，12 和 53 等分的大三度权重范围均为 `[0,10]`，31 等分为 `[1/4,100]`。12 与 24 等分在这两个音程上的得分相等。[最近步与连分数](Math/Tuning/EqualTemperament.lean) · [权重区间](Math/Tuning/WeightedRanges.lean)

把一个八度的 `N` 个位置围成一圈，从中选 `k` 个音。沿音阶走同样多级时，从不同起点量出的距离最多相差一个位置，就叫最大均匀（ME）。库给出了它的取整公式。若 `k ≥ 2`，ME 音阶中每一种跨级数都**恰有两种**距离（Myhill 性质），当且仅当 `k` 与 `N` 互素。此时可以反复走同一生成音程排出这组音，即得到良构音阶。在十二音中，七音的 ME 集合全是自然大调的移调，五音的全是大调五声音阶的移调，加入倒影后也各只一类。[ME、Myhill 与良构](Math/Tuning/Scale.lean) · [十二音分类](Math/Tuning/TwelveTone.lean)

### 怎样把节奏均匀排开？卡农在多少拍上成立？

把八个等长时隙围成一圈，打三下。Bjorklund 算法从三列脉冲和五列空拍起，尽量配对拼接，得到 `10010010`。移动记数起点后，敲击位置与公式 `⌊in/k⌋` 完全一致。对任意 `0 < k ≤ n`，原节奏和逆序节奏都最大均匀。零个脉冲给出空节奏，`k = n > 0` 时拍拍有声。[欧几里得节奏](Math/Rhythm/Basic.lean) · [Bjorklund 分组](Math/Rhythm/Bjorklund.lean)

卡农把同一组节奏 `A` 按一组进入时刻 `B` 错开。如果循环中每个位置恰好响一次，那么每个时刻都唯一写成 `a + b`。若 `A`、`B` 各至少有两个元素，且两者都不能经过非零平移回到自身，这就叫 Vuza 卡农。库有一份 72 时隙的具体谱例，还给出 Lean 可重查的有限证书，排除了 1 至 71。[72 阶实例](Math/Rhythm/Vuza.lean) · [最小性](Math/Rhythm/Minimum.lean)

一般结果覆盖**每个 `n > 1`**。仅当 `n` 属于 `p^a`、`p^a q`、`p²q²`、`pqr`、`p²qr`、`pqrs` 六族之一时，每个循环铺砌都至少有一个有周期的因子。不同字母代表不同素数，`a ≥ 1`。其余各阶都能构造 Vuza 卡农。阶一由因子大小单独排除。[全阶分类及其证明](Math/Rhythm/Classification.lean)

### 两个和弦之间，声部最少要走多远？

每个声部允许换八度，各声部还可以重新配对。选定 `1 ≤ p < ∞` 后，用 `Lᵖ` 合计各声部移动的距离。最短的匹配确实存在。沿它在实数音高上作直线移动，再把音高投回和弦空间，便得到常速最短路径。两个声部的空间可以展开成矩形，但首尾要翻转后接起来，得到一条莫比乌斯带。边界上的和弦恰好是两音同音级。[距离](Math/Geometry/VoiceLeading.lean) · [最短路径](Math/Geometry/Geodesics.lean) · [双音空间](Math/Geometry/Dyad.lean)

任意有限个声部也有局部坐标。两个声部落在同一音级时，交换它们不会改变配置，这些保持配置的置换组成稳定子群。把实坐标中的小开盒按这个有限群识别，便得到和弦空间的一张局部图。库证明这些图覆盖全空间，并能在重叠处用更小的一张图对齐。[重复音级与稳定子](Math/Geometry/Stabilizer.lean) · [有限维图册](Math/Geometry/Atlas.lean)

### 两段局部旋律怎样拼成同一首作品？

前两拍写 C–E，后两拍写 E–G，因为重叠的那一拍都是 E，两份记录就确定了唯一的 C–E–G。这里的「层」要求一组局部记录只要在所有重叠处一致，就能唯一地拼起来。库先形式化 Mazzola 的有址坐标，即指定从哪个对象观察音乐形式；Yoneda 对应说明怎样从不同地址读取同一坐标。到了旋律例子，库自行选取**时间窗口**作地址，窗口包含给出限制关系。[模地址](Math/Topos/ModuleAddress.lean)另用环同态、半线性部分和平移量表示仿射变址，具名函数沿地址映射预合成。[有址坐标与文献](Math/Topos/Basic.lean) · [时间窗口](Math/Topos/TimeSite.lean)

单条旋律可用时间窗口上的音级函数表示。层的积可记录二重奏，余积可区分带标签的选择。要记录局部备选旋律，库逐窗取截面集的幂集，沿限制取直接像，再将所得预层层化。对音级层，逐窗直接取余积或幂集会在空窗破坏粘合的唯一性。库也给出一般小图的极限、余极限，并证明固定作品名后相容坐标可唯一粘合。形式标识是从形式空间到框架的单态射。预层间的自然变换是单态射，当且仅当它在每个地址上的分量都是单射。固定一个地址后，具名相容坐标族等价于一个名称和求值图极限中的一个元素。变址后各投影还原相应坐标的限制。[组合形式与作品](Math/Topos/Forms.lean) · [协调图、标识的像及采样相容条件](Math/Topos/Coordination.lean) · [原文定义与 Lean 声明对照表](Services/Formalization/README.md#音乐拓扑斯的定义与证明)

## Syntax 怎样读两条旋律，怎样写出第二声部

- **对位。** 定旋律是题目给出的声部，对位声部是配写的另一部。先按两部实际换音或休止的时刻切出共同区间，再检查 Fux 五类练习各自的节奏和不协和音处理。硬规则决定能否通过。每违反一次软规则，就按这条规则的权重加罚分。在同一套规则下比较通过的候选，总罚分越低越好。`chorale`、`palestrina` 两套规则允许原谱的自由节奏，也可以另写规则。[时间对齐与规则](Syntax/RuleSet.lean) · [五类练习](Syntax/Species.lean)
- **功能语法。** 有序树既记先后，也指定哪一支保留乐段的中心音或中心和弦。C 大调的 IV–V–I 可以推成主功能区域；直接 IV–I 在所选产生式下得不到同样的右侧主导分析。扩展的功能树记录书写主音、音区和大小调，和声小调的属和弦用升高的导音。[功能派生](Syntax/Functional.lean) · [书写调性](Syntax/TonalReduction.lean)
- **申克归约。** 单条旋律可以逐层简化重复音、邻音、经过音和三和弦的琶音化，留下结构音和它们原有的先后次序。双声部归约 `ScoreReduction` 只接受恰有两个声部的谱，上声部的基本线只取 3–2–1，低音依次取主音、属音、主音（I–V–I）。五拍例子能在原谱中为三对结构音逐一找到同时发声的位置。即使音高顺序和总时长相同，若二级音 D 和属音 G 的发声时间错开，中间那对结构音便无法成立。归约保留原事件下标，能分辨两次奏出的同一个 E。[单部归约](Syntax/Schenker.lean) · [原事件下标](Syntax/IndexedReduction.lean) · [双声部归约的定义](Syntax/TonalReduction.lean#L82)
- **作曲。** 第一类搜索为给定旋律和音域找一个可行的第二声部。多模板搜索还允许自己写乐段、节奏、音域、硬规则和软规则。Lean 列全模板允许的有限候选，Z3 选解，Lean 再证明所选谱具有确切罚分，且域内没有更好的解，或证明整个给定域无解。例子有三族模板、五个候选，最低罚分是 1/2。[有限域最优性](Syntax/FiniteSynthesis.lean) · [运行两种搜索](Services/Synthesis/README.md)

## 从音色、曲式到演奏和听觉预期

### 6　两个音的分音怎样对齐？

把每个音写成非空的正频率、正振幅对集合，逐对累加粗糙度。两纯音同频时这一项为零。总和非负，交换两个频谱不改变结果。把整个频谱乘以正数，就能画出随音程比变化的曲线。[分音与频带](Math/Acoustics/Roughness.lean)

[Sethares 模型](Math/Acoustics/Sethares.lean) 给出**窄带充分条件**。固定有限非空谐波谱和其中两个谐波的序号 `i,j`（从 1 起），振幅均为正。`harmonic_ratio_minimum` 证明在 `narrow k` 的 `k` 充分大时，频率比 `i/j` 是严格局部极小点。取前五个谐波，2、3/2、5/4 三处同时成立。取基频和振幅都为 1 的单分音谱，八度处不满足局部极小。

固定任意正基频、正振幅和拉伸指数 `γ`，若频谱含前两个分音，则在频带充分窄时，`2^γ` 是严格局部极小点。以下两例也取充分窄的频带，阈值随频谱而定。指数为 1/2 的四分音谱在 √2 和 2 两处均严格局部极小。基频 1、指数 2、振幅均为 1 的二分音谱在伪八度 4 处有严格局部极小，在普通八度 2 处没有局部极小。环形调制取和频与差频，FM 给出有限阶边带。任意频谱均可逐分音换算成相对参考音的音分值，量化后保留振幅。四分之一音和六分之一音的逐项误差分别不超过 25 和 50/3 音分。[频谱变换](Math/Acoustics/Spectralism.lean)

### 7　哪些音阶移调后保持原样？

在十二音中，选出至少存在一个非零移调使其保持不变的音集，按移调归类得到 **17 个轨道**，去掉空集和全集还剩 15 个。梅西安的七种历史调式占七个不同轨道。`{0,1,6,7}` 上移六个半音回到自身，七种调式均不能移到它。[有限移位与回文节奏](Math/Transformational/Messiaen.lean)

广义音程系统（GIS）和单传递右作用可以互相还原。对完整节奏型，`rhythmGIS` 的音程是两组起音拍位的对称差。由静默到欧几里得节奏需要翻转的拍位正是其全部起音。周期节奏可在非零平移下保持不变。K-net 在同一有向图上给边标移调或倒影，沿路径复合可验证终点。强同构、正同构、正负同构的并集各自构成等价关系。两次负同构复合得到正同构，对应的移调量为后一个倒影指标减去前一个。十二音列的原型、倒影、逆行和逆行倒影给出四元群作用，另有 12×12 矩阵和相邻差遍历 11 个非零音程的实例。[GIS](Math/Transformational/GIS.lean) · [K-net 与递归网络](Math/Transformational/KNet.lean) · [序列](Math/Transformational/Serialism.lean)

爵士里，G7 的三音 B 和七音 F 在 D♭7 中互换角色。`Jazz.shell` 检查三、七音、可用音阶、避免音和跨度。`giantSteps` 的三个调性中心按大三度下行，每个中心展开为 ii–V–I。WJD 第 222 条独奏第 8–13 小节给出上行的 E♭、G、C♭。[扩展和弦与重配](Syntax/Styles/ModernJazz.lean)逐拍核对九个标签，拒绝相反方向。G9 配音须含 A，换用 D♭7 后旋律 B、F 仍是和弦音，A 则不在 D♭7 内。[爵士规则](Syntax/Jazz.lean) · [对照和弦标签](Services/Corpus/audit/world/README.md)

### 8　怎样核对答题和再现部？

[赋格](Syntax/Counterpoint/Fugue.lean) 的两声部呈示模板同时检查主题、答题进入和对题。守音答题上移纯五度，示例守调规则将属音改为上移纯四度。八度可逆对位的五度处理判据要求原谱已经合规，其他规则在交换后仍保持。另有十度、十二度换位和主题倒影、逆行、增减值。密接和应证书在原谱两条不同声部逐音匹配主题与答题，累计此前音符与休止的时值，检查答题是否在主题开始后、结束前进入。

[奏鸣曲](Syntax/Form/Sonata.lean) 的状态机按主部、过渡、中间休止、副部、终止和结束部逐段读取轨迹。呈示部检查异调的 EEC，再现部检查主调的 ESC。错序、缺段、多段、调性或终止不符都会被拒绝。乐谱还须核对动机与休止时长。展开部记录变形。G 调副题 G4–E4–C4 回到 C 调时上移纯四度为 C5–A4–F4，时值保持。只改调名会被拒绝。终止检查低音属到主和高音导音或上主音到主音。[四声部归约](Syntax/SATB.lean) 另要求每帧能在四行原谱找到同时发声的事件。BWV 41.6 的实例删去了声部交换的中间帧，BWV 436 则用六帧定位三处结构时点。[巴赫证书](Syntax/BachSATB.lean)

### 9　音名、走向和循环怎样约束乐句？

- [中国律学](Math/Global/Chinese.lean) 从黄钟管长出发，把三分损益写成折回八度的五度连生。六十律和燕乐二十八调各有无重名表。新法密率用有理数逼近十二次方根，误差小于 10⁻²⁴。旋宫换名、板眼与散板分开建模。
- [印度音级和节拍](Math/Global/Indian.lean) 选一套 22 格纯律表。[Bhimpalasi](Syntax/Global/Raga.lean) 简化骨架上行跳过 Re、Dha，下行经过它们。Tihai 从首拍起算，乐句长 L 拍，间隔 G 拍。若周期 N 为正，固定 G 时存在正整数 L 使 `3L+2G ≡ 1 (mod N)` 当且仅当 `gcd(3,N)` 整除整数 `1−2G`。要正好落在下一轮首拍，须满足 `3L+2G = N+1`。
- [阿拉伯音列](Math/Global/Maqam.lean) 在 24 和 53 等分中按步长拼接。[Sayr](Syntax/Global/Sayr.lean) 还要检查转调边和两端共享的枢纽音。[甘美兰](Math/Global/Gamelan.lean) 以两条实测音分序列为例，证明任意掩码分出的两个声部逐拍互补。具体名称、比值和测量版本见[资料表](Math/Global/Sources.md)。

### 10　摇摆和渐强的先后顺序为什么重要？

[Rubato](Math/Performance/Tempo.lean) 采用导数为正的一阶连续可微同胚 `φ`，瞬时速度为 `1/φ′`。若区间总时长不变，`φ′−1` 在这段区间的积分为零。若另有内点相对谱时的延迟不同于起点，则区间内既有加速段又有减速段。[Swing](Math/Performance/Groove.lean) 在每拍内分两段，比例可取 1 至 3，整数拍保持不动，2∶1 把半拍移到 2/3 拍。独立力度变换与时间变换可交换。若渐强量依赖起音时刻，先摇摆再渐强就会改变结果。独立的运音法把发声时长乘以 `exp(t)`，保持起音和正时长，与渐强交换。从 `Core.Score` 逐声部累计音符和休止的时值，再对每个音符施加演奏变换。[切丛、渐强与运音法](Math/Performance/VectorField.lean)

### 11　如何比较和弦距离与下一音的意外程度？

[调性空间](Math/Cognition/TPS.lean) 选十二个大调，每调七个自然三和弦，共 84 个带语境的状态。根音、五度、三和弦、音阶、半音五层各含 1、2、3、7、12 个音级。把两种五度圈距离与逐层新增的音级数相加，在这个空间得到满足三角不等式的度量。另有旋律吸引度与树形张力。

[信息论模型](Math/Cognition/InfoTheory.lean) 从有限历史查下一音的概率，查不到时逐级缩短语境。零概率事件的惊奇度为正无穷，对熵的贡献为零。含 n 种事件的熵介于 0 和 log₂ n 比特之间。交叉熵不低于真实熵，若模型遗漏了正概率事件，交叉熵与 KL 散度均为正无穷。

## 如何在同一张谱上核对不同理论

两份四部谱的女高音都是 B4 → C5，男低音都是 G2 → C3。只读这两行，两份谱都符合完全正格终止的外声部条件。第一份的女低音唱 F4 → E4，男高音唱 D4 → C4。第二份把这两行改为 F4 → G4 和 D4 → E4。按本库选定的众赞歌写作规则，属七和弦的七音 F4 应当下行，第二份谱未通过四部检查。`inner_parts_matter` 同时核对两份谱。`seventh_diagnosis` 进一步列出未通过七音检查的全部声部运动，结果只有 F4 → G4。两拍的和弦配置、其他声部进行条件和终止类型都通过了检查。

```lean
import Musiclib
open Musiclib.Syntax.Harmony Musiclib.Syntax.Harmony.Examples

#eval cadenceTask.accepts authentic
#eval cadenceTask.accepts wrongSeventh
#check Exercise.supported_completion
```

前两行求值依次得到 `true`、`false`。[题目](Syntax/EnsembleChecks.lean) 固定一条旋律，指定它在哪个声部、拍号列表、和声窗口与结束方式。换一个声部，或将二拍的总长改成三拍，也会影响答案。输入是乐谱和要查的条件。下列各组链接给出具体算法、来源和例子的适用范围。

| 问题 | 可以查什么 | 资料与例子 |
| --- | --- | --- |
| 和弦为什么接得上？ | 大小调各级和弦与转位，副属、借用、那不勒斯与三类增六，六种终止，共同和弦与等音转调。四声部逐段查音域、间距、重省、交叉、平行、导音和七音。连续副属和弦、各调区的功能树和回归分别检验。数字低音区分延音与同音重奏，Partimento 包含大小调八度规则、序进与终止。 | [和声](Syntax/Harmony/Sources.md) · [功能推导](Syntax/Grammar.lean) |
| 哪几小节用了同一个动机？ | 旋律轮廓、高点与跳进补偿，移调和模进，分割、重组、增减值与装饰。按事件位置提取复合旋律与长程变奏，核对装饰后的图式组合、混合乐句、扩展和缩减、奏鸣曲展开与跨乐章再现。 | [旋律、动机与曲式](Syntax/Phrase/Sources.md) |
| 为什么这里有切分或节拍冲突？ | 按单拍、复合拍和加法分组定位弱起与变拍，拆分跨线音符，比较和声节奏与 Krebs 的分组、位移两类不协和。逐声部检查复节拍，计算共同击点、联合最小周期与分段速度总时长。 | [节拍](Math/Meter/Sources.md) |
| 三个以上声部怎样结合？ | 从同时发声的区间检查六种非和弦音与自由对位。卡农核对模仿，双重赋格核对两个主题各自呈示和随后结合。 | [复调](Syntax/Polyphony/Sources.md) |
| 怎样从表层音符得到不同的分析？ | 联合核对 GTTM 分组、节拍、时间跨度和延长树。申克分析包含三、五、八度基本线、中景与四部音区转移。BWV 436 片段核对女低重起的四度及其解决、男高经过音与三帧和声支持，全曲按起奏和协和条件逐层筛选，对照第 22 与 54 拍低音是否重新起奏。[奏鸣曲类型](Syntax/Phrase/Development.lean)给出五种材料次序。[叙事与时间层](Syntax/Analysis/Narrative.lean)区分事件编号、播放拍和故事时间，检查同一片段的两种解释与多声部相位复归。 | [层次与符号](Syntax/Analysis/Sources.md) |
| 乐器怎么演奏这段谱？ | 九类乐器的记谱与实音、特殊奏法、重奏和频带组合，主调与复调织体、分解和弦、持续低音和震音。检查钢琴双手与踏板、吉他弦品、弦乐运弓、管乐换气、人声换声与歌词重音、力度及微小时值偏移。 | [配器与演奏](Syntax/Instruments/Sources.md) |
| 音色与房间会改变什么？ | 弦与气柱的振动模态、衰减、掩蔽与响度、缺失基频、频谱质心和包络、房间脉冲响应与混响、双耳定位。 | [声音与听觉](Math/Sound/Sources.md) |
| 哪些特征能够从语料估计？ | Narmour 的音程预测、局部分段、按曲统计后继、期待延迟和反应、随机声群的起音密度。[探测音评分](Math/Expectation/Probes.lean)用大调剖面拟合层级强度，小调剖面留出误差约 0.463 分，常数预测约 1.177 分，均为音级汇总评分的均方根误差。风格特征可以同时取决于旋律、节奏、和声或织体。 | [期待与声群](Math/Expectation/Sources.md) · [跨曲统计](Syntax/StyleProfile.lean) |
| 各地的谱怎样读？ | [工尺谱定理](Syntax/EastAsia/Gongche.lean)比较昆曲、粤曲两张教学表都能译出的字串。若「上」取同一音高，两种译法的十二音级序列相同，绝对音高序列相同当且仅当字串中没有「乙」。[尺八与散调](Syntax/EastAsia/Editions.lean)分别核对两列谱字是否来自同一开孔数序列、展开后的各段来自哪一原段。另核古琴减字谱和琴律、曲牌联套、板腔、润腔与支声、日本雅乐的换调及韩国散调的长短与调式。 | [东亚谱例](Syntax/EastAsia/Sources.md) |
| 一个循环中有哪些不同的组织方式？ | 波斯 Radif 的乐句路径、土耳其 Rast 与 Sofyan，西非钟型、跨节奏与应答，古巴 clave、桑巴、波萨诺瓦和探戈伴奏。 | [旋法与节奏传统](Syntax/Traditions/Sources.md) |
| 风格和媒体怎样改变写作规则？ | 蓝调应答与和弦表、Bebop、行走低音、重配与即兴、流行歌曲的副歌与循环、金属吉他与鼓组的周期错位、底鼓控制的增益、电影主题片段与帧同步、交互配乐连续转场。 | [编配](Syntax/Styles/Arrangements.lean) · [媒体](Syntax/Styles/Media.lean) · [来源](Syntax/Styles/Sources.md) |

[全参数序列](Math/Transformational/TotalSerialism.lean) 允许音高、时值、力度和音色分别重排。另一种研究方法是保留所有满足硬规则的候选，按代价赋予概率。[有限分布](Math/Cognition/Ensemble.lean) 给出温度与偏好、熵与自由能的关系。[最概然候选定理](Syntax/Conditional.lean) 把这套分布接到现有的有限模板，证明正温度下概率最大的候选恰好是可行候选中总罚分最低的。[假设、推导和来源](Syntax/TheorySources.md)

[二声部与三声部共同选谱](Syntax/Polyphony/JointChoice.lean)从每个声部的候选旋律中各选一条，检查每一对声部之间的对位关系。三声部还要逐帧核对低、中、高三个音的顺序，以及它们是否构成[规则允许的三和弦](Syntax/Polyphony/Free.lean)。

## 七个可运行的服务

[服务入口与复验命令](Services/README.md)按 IO、Validation、Audio、Media、Synthesis、Corpus 和 Formalization 列出依赖与输入。下表按用途列出实例。

| 想做的事 | 入口和读数 |
| --- | --- |
| 把 Lean 谱拿来刻谱或发声 | [IO](Services/IO/README.md) 用 ScoreData v1 保留声部、拼写、休止和有理时值。MusicXML 可往返受支持的 `score-partwise` 子集，LilyPond 可回读绝对音名、显式时值子集。MIDI 回读给出键号与起止 tick，丢失拼写和声部标识。示例将 C♯/D♭ 双声部与 BWV 269 四声部弱起刻成 PDF 并合成为 WAV。 |
| 检查一份现成的谱 | [Validation](Services/Validation/README.md) 取两个声部和一套规则，输出每次违规的原事件、时刻、硬软级别及总罚分。 |
| 把分音和时间曲线合成为 WAV | [Audio](Services/Audio/README.md) 用相等证明把已有频谱、音符起止和演奏曲线绑定到可执行请求。Python 渲染 WAV，并测量 `γ=3/2` 时的 440√2 Hz 分音和变形后的起音。 |
| 核对演奏视频中的主题和画面 | [Media](Services/Media/README.md)从 499 帧钢琴视频的音轨定位九音主题的四次出现。用 Firefox 实际回调逐音核对画面帧差、频峰和双阈值切换，事件、指涉与规则的独立标注待收。 |
| 搜索新声部并带走证明 | [Synthesis](Services/Synthesis/README.md) 导出 ScoreData 与可独立回放的 Lean 证书。第一类、赋格、爵士和 Tihai 求可行解，有限模板另有最优或全域无解证明。 |
| 从统计回到巴赫原谱 | [Corpus](Services/Corpus/README.md) 从 music21 10.5.2 读取 371 个编号，对应 350 份源谱、2,230 对人声。按编号计，`chorale` 有 0 次硬命中，`palestrina` 有 59 次，都是平行纯音程。审计给出分母、按源谱去重的结果和六处可查原谱的例子。[数据与原谱位置](Services/Corpus/audit/README.md) |
| 逐首检查众赞歌 | [单曲 Lean 导出](Services/Corpus/README.md)与[原谱审计](Services/Corpus/audit/README.md)检查 4,460 种有向配对的定旋律适用条件，为 `chorale` 和 `palestrina` 的 59 条硬命中与 37,061 条软命中逐条列出同刻和声与终止候选。 |
| 核对独立乐句标记 | [两版和声分析](Services/Corpus/audit/README.md#独立和声文本的乐句标记)将小节拍号、女高音延长号、调性、低音及旋律与候选逐条对照。[BWV 436 末句](Syntax/Harmony/Sources.md#bwv-436-末句)另核十处和声起点和十四列数字低音。 |
| 抽查正格终止 | [按拼写与乐句边界筛查](Services/Corpus/audit/README.md#按拼写与乐句边界筛查正格终止)将 28,911 个源谱时刻按两套筛查结果分为四层，每层抽取 25 个时刻。盲审表待填，误检率和漏检率按已判时刻分别计算。 |
| 逐声部回读全曲归约 | [BWV 436 全曲与末句](Syntax/Analysis/Sources.md#bwv-436-全曲与局部归约)将 75、64、51 帧逐层对应到原事件。末句两套低音读法首次在第 48 拍分歧。[GTTM 分析表](Syntax/Analysis/Sources.md#bwv-436-全曲独立分析的录入与比较)按全曲 75 帧比较分组、节拍、时间跨度树和延长树，独立分析待收。 |
| 比较实奏节拍 | [WJD](Services/Corpus/audit/world/README.md#对齐方法)核对 456 条爵士独奏的起奏与和弦标签。另选[两段独奏](Services/Corpus/audit/world/README.md#节拍与段落回归)按十二拍滑窗核对速度和起奏，区分实测的 A1 间隔与周期外推。 |
| 核对曲牌题签与谱本 | [三库审计](Services/Corpus/audit/world/README.md)保留《钦定曲谱》南曲引子 130 条。[逐行索引](Services/Corpus/audit/world/README.md#御定曲谱逐行句韵与题签)覆盖电子本 3,207 个非空原行。[文渊阁本对读](Services/Corpus/audit/world/README.md#文渊阁本的页标目录和句读)逐卷列出页标、异文和待校字。[昆曲工尺谱](Services/Corpus/audit/world/README.md#昆曲工尺谱的字框与音符)另核 41 个字框与 89 个音高标签。 |
| 比较琴谱与演奏标注 | [GQ39](Services/Corpus/audit/world/README.md#古琴谱面和实演标注)对读 10 首古琴曲的 31 个谱段与 39 段实演标注，分列《憶故人》的两种调式与《玉樓春曉》的合段。原录音未公开。 |
| 比较乐句和调律 | [Saraga](Services/Corpus/audit/world/README.md#saraga-的乐句与周期标注)从 359 条录音元数据定位已发布的南、北印度乐句与周期标注，按原始时间戳核对。另列[土耳其和阿拉伯旋法路径](Services/Corpus/audit/world/README.md#土耳其-seyir-与阿拉伯旋法路径)、[波斯 Shour 与甘美兰调律](Services/Corpus/audit/world/README.md#波斯-shour-的分句和音程)。 |
| 核对互锁和应答 | [甘美兰两声部与古巴节奏型](Services/Corpus/audit/world/README.md#互锁声部古巴节奏型和鼓乐信号)按原谱逐格比较起音。[西非鼓谱](Services/Corpus/audit/world/README.md#八首-mandingue-鼓谱与-kuku-的两个版本)另核八首领奏与两个声部各自的回应。 |
| 按谱行核对两部完整作品 | [四重奏与赋格](Services/Corpus/README.md#乐章与赋格)对照贝多芬 Op.18 No.1 第一乐章的 20 处句尾、展开部动机和两种再现边界。巴赫《平均律》第一卷第一首赋格有 20 个入口，逐一核对 60 个伴奏窗和 18 种交换的全部声部对。固定对题与插部功能待核。 |
| 对照吉他伴奏与和弦符号 | [GuitarSet 逐弦标注](Services/Corpus/README.md#吉他实奏伴奏)在 180 份伴奏的 85,812 个发声区间核对低音、转位和增省音，按 30 组谱面比较不同版本的重配。 |
| 核对尺八与韩国乐谱 | [尺八纸谱](Services/Corpus/audit/world/README.md#尺八纸谱版本与琴古流数字谱)按页核对题签、编号和日期。[韩国正乐](Services/Corpus/audit/world/README.md#韩国正乐的井间谱与-musicxml)逐部对照 91 对井间谱和 MusicXML。[GADC](Services/Corpus/audit/world/README.md#韩国散调片段)另核六种乐器的 232 段散调录音元数据与声学表。 |
| 比较留出预测 | [逐听者与作品留出](Services/Corpus/README.md#听者刺激和作品留出)按曲五折对齐 Omigie 实验二的 30 首旋律、1,038 个音与 2,049 条评分，另列巴赫女高音逐音预测和 19,142 个窗口的起音数。[跨实验预测](Services/Corpus/README.md#两项实验之间的旋律留出)按全曲音程序列排除 8 首重复旋律，再交换训练和测试方向。个体呈现顺序和缺失原因待核。 |
| 核对乐器辐射方向 | [长笛与大提琴的方向响应](Services/Audio/README.md#长笛与大提琴的方向响应)各留出一个方向轮流计算频带误差与两声部配器比例。 |
| 核对单音辐射与力度 | [乐器单音](Services/Audio/README.md#同音高力度与单音分音)逐方向留出长笛和大提琴共 92 个强奏单音，另按同一音高比较 pp、ff 声功率级。 |
| 比较拨弦测量 | [吉他与竖琴](Services/Audio/README.md#吉他与竖琴的拨弦测量)逐方向核对 122 个强奏单音，保留同音多份特征记录。另按[实验协议](Services/Audio/README.md#演奏要求与全乐器频带)核对瞬态处理条件与全乐器三分之一倍频程。 |
| 核对音流分组和掩蔽 | [Wu 等的两个实验](Services/Audio/README.md#音流分组的听者留出)按听者留一，比较起奏间隔和频差对漏报率与整合报告比例的预测。[Berg 实验四](Services/Audio/README.md#前向后向和联合掩蔽)按听者分别留出前向、后向与联合掩蔽阈值。 |
| 比较实测房间与自由场 | [双耳脉冲响应](Services/Audio/README.md#三个房间的双耳脉冲响应)逐耳计算三个房间的相对延迟、两频带能量与配器比例。 |
| 核对论文中的一个命题 | [Formalization](Services/Formalization/README.md)可从 PDF 文本层逐页提取带摘要的待审蓝图草稿。从四音集合到熵界共七例，各有原文定位、固定目标、候选和空白审阅表。用 `replay.py` 检查内核结果。[独立审阅](Services/Formalization/README.md#七例独立审阅)按原件、命题和证明版本核对来件、分歧与撤回。七例均为 `pending`。 |

首次读谱先运行 `lake build +Syntax.BachSATB +ProofWidgets.Component.HtmlDisplay`。在 Lean 编辑器中打开 [ScoreWidget.lean](Services/IO/ScoreWidget.lean)，把光标移到 `#html display Schenker.SATB.R278.score`。Infoview 会按声部显示 BWV 436 片段的四行时间线。悬停提示列出事件号、音名、有理起始拍和时值。`#html display edgeCases` 另列休止、同音重奏及 1/128 拍的异名同音。[编辑器核对记录](Services/IO/README.md#编辑器核对记录)列出明暗主题、窄窗滚动、短音宽度和关闭重开后的结果。

对位审计的计数只针对上述谱本、配对和规则。完整风格语法与 Mazzola 原著的全部形式系统也在当前范围之外。[各服务的命令](Services/README.md) · [研究计划](PLAN.md)

## 构建和复验

安装 elan 后在仓库根运行 `lake build`。工具链固定为 Lean 4.34.0，依赖版本见 `lake-manifest.json`，构建把 `sorry` 警告视为错误。CI 先用 [导入列表脚本](scripts/mathlib_imports.py) 提取直接引用的 Mathlib 模块，再获取缓存。[CI 命令](.github/workflows/ci.yml) · [缓存与公理审计](scripts/README.md) · [服务测试和语料复验](Services/README.md)

下面的声明名可从总入口直接查询。蓝图还列出了每一项的假设、实例和反例。

```sh
lake env lean --error=hasSorry --stdin <<'LEAN'
import Musiclib
#check Musiclib.Acoustics.harmonic_ratio_minimum
#check Musiclib.Transformational.KNet.positive_equivalence
#check Musiclib.Transformational.KNet.negative_comp
#check Musiclib.Transformational.Messiaen.messiaen_modes_classification
#check Musiclib.Syntax.Sonata.secondary_return
#check Musiclib.Syntax.Schenker.SATB.R011.reduction
#check Musiclib.Global.Indian.fixed_gap_mod
#check Musiclib.Performance.Tempo.rubato_sections
#check Musiclib.Cognition.InfoTheory.gibbs_inequality
#check Musiclib.Math.Topos.Family.limitEquiv
#check Musiclib.Math.Topos.Family.restrict_limitEquiv_π
LEAN
```

构建完成后可以从公共入口检查 Vuza 两个主定理的类型与公理，再重建小阶证书。生成脚本会写入 `Math/Rhythm/Minimum.lean`，最后一行用 Git 核对生成结果。

```sh
lake env lean --stdin <<'LEAN'
import Musiclib
#check Musiclib.Math.Rhythm.Vuza.exists_vuza_iff_not_goodShape
#print axioms Musiclib.Math.Rhythm.Vuza.exists_vuza_iff_not_goodShape
#check Musiclib.Math.Rhythm.Vuza.least_vuza_order
#print axioms Musiclib.Math.Rhythm.Vuza.least_vuza_order
LEAN
python scripts/vuza_certificates.py
git diff --exit-code -- Math/Rhythm/Minimum.lean
```

每个 PR、`main` 推送及手动 [CI](.github/workflows/ci.yml) 运行都检查库与公理依赖，回放服务测试和实际刻谱，并构建蓝图。语料复算使用 Weimar Jazz Database、Saraga、《钦定曲谱》的固定 Git 对象和 music21 10.5.2 的 wheel。四重奏、赋格、听者实验及其他外部材料见[本地原件的集成复算](Services/README.md#本地原件的集成复算)。`main` 检查通过后发布网页。蓝图说明给出了本地渲染和逐一核验声明名的命令。[构建蓝图](Blueprint/README.md)
