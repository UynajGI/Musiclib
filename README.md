# Musiclib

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

## Math 的六个主题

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

前两拍写 C–E，后两拍写 E–G，因为重叠的那一拍都是 E，两份记录就确定了唯一的 C–E–G。这里的「层」要求一组局部记录只要在所有重叠处一致，就能唯一地拼起来。库先形式化 Mazzola 的有址坐标，即指定从哪个对象观察音乐形式；Yoneda 对应说明怎样从不同地址读取同一坐标。到了旋律例子，库自行选取**时间窗口**作地址，窗口包含给出限制关系。Mazzola 原著使用的模地址与这里的时间窗模型有别。[有址坐标与文献](Math/Topos/Basic.lean) · [时间窗口](Math/Topos/TimeSite.lean)

除了单条音高函数，还能用积组成二重奏，用余积区分带标签的选择，以及用层化后的幂构造表示一组备选旋律。库给出了极限、余极限及具名作品的粘合定理，并举例说明逐窗直接取余积或幂集会在空窗口破坏唯一性。[组合形式与作品](Math/Topos/Forms.lean)

## Syntax 怎样读两条旋律，怎样写出第二声部

- **对位。** 定旋律是题目给出的声部，对位声部是配写的另一部。先按两部实际换音或休止的时刻切出共同区间，再检查 Fux 五类练习各自的节奏和不协和音处理。硬规则决定能否通过。每违反一次软规则，就按这条规则的权重加罚分。在同一套规则下比较通过的候选，总罚分越低越好。`chorale`、`palestrina` 两套规则允许原谱的自由节奏，也可以另写规则。[时间对齐与规则](Syntax/RuleSet.lean) · [五类练习](Syntax/Species.lean)
- **功能语法。** 有序树既记先后，也指定哪一支保留乐段的中心音或中心和弦。C 大调的 IV–V–I 可以推成主功能区域；直接 IV–I 在所选产生式下得不到同样的右侧主导分析。扩展的功能树记录书写主音、音区和大小调，和声小调的属和弦用升高的导音。[功能派生](Syntax/Functional.lean) · [书写调性](Syntax/TonalReduction.lean)
- **申克归约。** 单条旋律可以逐层简化重复音、邻音、经过音和三和弦的琶音化，留下结构音和它们原有的先后次序。双声部归约 `ScoreReduction` 只接受恰有两个声部的谱，上声部的基本线只取 3–2–1，低音依次取主音、属音、主音（I–V–I）。五拍例子能在原谱中为三对结构音逐一找到同时发声的位置。即使音高顺序和总时长相同，若二级音 D 和属音 G 的发声时间错开，中间那对结构音便无法成立。归约保留原事件下标，能分辨两次奏出的同一个 E。[单部归约](Syntax/Schenker.lean) · [原事件下标](Syntax/IndexedReduction.lean) · [双声部归约的定义](Syntax/TonalReduction.lean#L82)
- **作曲。** 第一类搜索为给定旋律和音域找一个可行的第二声部。多模板搜索还允许自己写乐段、节奏、音域、硬规则和软规则。Lean 列全模板允许的有限候选，Z3 选解，Lean 再证明所选谱具有确切罚分，且域内没有更好的解，或证明整个给定域无解。例子有三族模板、五个候选，最低罚分是 1/2。[有限域最优性](Syntax/FiniteSynthesis.lean) · [运行两种搜索](Services/Synthesis/README.md)

## 五个可运行的服务

| 想做的事 | 入口和读数 |
| --- | --- |
| 把 Lean 谱拿来刻谱或发声 | [IO](Services/IO/README.md) 用 ScoreData v1 保留声部、拼写、休止和有理时值。MusicXML 可往返受支持的 `score-partwise` 子集，LilyPond 可回读绝对音名、显式时值子集。MIDI 回读给出键号与起止 tick，丢失拼写和声部标识。示例将 C♯/D♭ 双声部与 BWV 269 四声部弱起刻成 PDF 并合成为 WAV。 |
| 检查一份现成的谱 | [Validation](Services/Validation/README.md) 取两个声部和一套规则，输出每次违规的原事件、时刻、硬软级别及总罚分。 |
| 搜索新声部并带走证明 | [Synthesis](Services/Synthesis/README.md) 导出 ScoreData 与可独立回放的 Lean 证书。第一类搜索报告的无解来自 Z3，多模板的有限域无解有 Lean 证明。 |
| 从统计回到巴赫原谱 | [Corpus](Services/Corpus/README.md) 从 music21 10.5.2 读取 371 个编号，对应 350 份源谱、2,230 对人声。按编号计，`chorale` 有 0 次硬命中，`palestrina` 有 59 次，都是平行纯音程。审计给出分母、按源谱去重的结果和六处可查原谱的例子。[数据与原谱位置](Services/Corpus/audit/README.md) |
| 核对论文中的一个命题 | [Formalization](Services/Formalization/README.md) 用论文出处固定 Lean 目标，检查候选证明并记录人工审阅。四音集合例中的十二项有向计数已通过内核检查。对照原文的人工审阅仍为 `pending`。 |

库目前提供这些谱面子集和命令行工具，规划中的 Lean Infoview 乐谱组件尚未交付。对位审计的计数只针对上述谱本、配对和规则。完整风格语法与 Mazzola 原著的全部形式系统也在当前范围之外。[各服务的命令](Services/README.md) · [研究计划](PLAN.md)

## 构建和复验

安装 elan 后在仓库根运行 `lake build`。工具链固定为 Lean 4.34.0，依赖版本见 `lake-manifest.json`，构建把 `sorry` 警告视为错误。CI 的 `lake exe cache get` 步骤列出了首次构建所需的 Mathlib 缓存模块。[CI 命令](.github/workflows/ci.yml) · [Windows 共享缓存](scripts/README.md)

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

每个 PR、`main` 推送及手动 CI 运行都检查库与公理依赖，回放服务测试、全量语料和实际刻谱，并构建蓝图。`main` 检查通过后发布网页。蓝图说明给出了本地渲染和逐一核验声明名的命令。[构建蓝图](Blueprint/README.md)
