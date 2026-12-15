# 自由对位、卡农和赋格的声部核对

## 模型条件与证据范围

本页来源对应 `Syntax.Counterpoint` 与 `Syntax.Polyphony`。声部和事件按源码中的列表索引计数，时间单位及休止处理由具体判定器固定；规则集、主题入口、移调、声部顺序和候选域均是输入。文献支持种类对位、装饰音、卡农和赋格的术语与教学规则；Lean 定理覆盖这些离散条件及库内短谱，不能替代完整作品的风格判断、历史版本核对或实际演奏分析。

给定总谱时，检查各声部的入口、相邻窗口和交换后的进行。尚在选谱时，每个声部对的合规解可能对同一个声部提出不同要求。[共同选谱](JointChoice.lean)保留整体赋值，[奇环反例](ArcConsistency.lean)给出局部都有解而全局无解的情形。各层规则见[对位与复调](../README.md#对位与复调)。

声部与事件从 0 编号，休止占一个事件号，时间以四分音符为单位。每个例子使用一段为检验正反条件编写的短谱。实谱的主题入口与伴奏窗口见[赋格原谱核对](../../Services/Corpus/README.md#乐章与赋格)。

## 自由对位

[第三类五音音型](../Counterpoint/Cambiata.lean)依据 [Open Music Theory 第三类对位第 58–63 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/thirdSpecies.md#L58-L63)。首、三、末音协和，第二音不协和，第四音的协和性不在此处限制。第二音后跳进三度，随后反向级进两次。`no_treatment` 核对旧处理规则为何排除这一例外。

*Open Music Theory* 的 [Introduction to Species Counterpoint](https://viva.pressbooks.pub/openmusictheory/chapter/species-counterpoint/) 区分低声部参与的纯四度和上方声部间的纯四度，并说明平行五度与八度。[Embellishing Tones](https://viva.pressbooks.pub/openmusictheory/chapter/embellishing-tones/) 以引入、离开、方向和拍位区分经过音、辅助音、倚音、逸音、延留音及先现音。

`Ornaments.lean` 从 `Syntax.RuleSet.timeline` 提取所有声部音符及休止的起止时刻。相邻时间点形成左闭右开区间，发声音携带声部编号、事件编号、拼写和起点。每对声部分别检查，第三声部的移动若未改变该对事件或协和性，就合并相邻区间。休止中断前后关系。任一方均可承担不协和音，前后两端均须协和。级进要求谱面相邻字母且同方向相距一或两个半音，跳进至少跨两个字母级、三个半音。

| 类别 | 中间拍位 | 旋律条件 | 另一声部 |
|---|---|---|---|
| 经过音 | 弱 | 同向两次级进 | 保持音高 |
| 辅助音 | 弱 | 级进后返回原音 | 保持音高 |
| 倚音 | 强 | 跳进后反向级进 | 解决时保持音高 |
| 逸音 | 弱 | 级进后反向跳进 | 保持音高 |
| 延留音 | 强 | 同一事件从准备位置持续，随后下行级进 | 延留时改变，解决时保持 |
| 先现音 | 弱 | 提前发音，和声改变时保持或同音再奏 | 先现时保持，随后改变 |

强弱均与左右两个位置严格比较。表中选择了便于直接核对的典型形式，省略重拍经过音、连续不协和、延留装饰性解决和其他变体。`inspectPair` 给出所有不协和位置、两个原事件索引及匹配结果。`Free` 要求拍号时长相符，每条声部实际与另一条声部同时发声过，所有声部对均无未解决的不协和及连续同向纯五度或同度、八度。声部可有不同节奏、休止与长度。

`Free.lean` 的 `Coordinated` 另选三个声部与两个时间点，检查声部次序、完整大小三和弦原位或第一转位，以及一音保持、两音反向进行。这是一个具体的三声部连接练习。`shift` 中 G3–C4 的纯四度在 E3 上方成立，删掉 E3 后该四度涉及最低音，判定随之改变。

[JointChoice.lean](JointChoice.lean) 取每声部独立给定的有限候选表，用 `FiniteSynthesis.selections` 穷举笛卡尔积。两部都查 `Free`，三部另在每个帧上检查低、中、高三音构成 `Chord.triad`。最优性只在这些组合的合规子集内比较，保留并列最优。教学例以总事件数为代价，比较整拍保持与同音重起，另用现有反向进行和外声平行五度作对照。

### 整段第三类与第五类

[第三类整段检查](../Counterpoint/CambiataPassage.lean)在每处取前一、当前、后三个切片，只为五音型的第二音增加许可。第四音仍须独立通过该处的判据。`strict_extension` 的 C5–B4–G4–A4–B4 在第 1 拍使用例外。`later_fault` 保留这个开头，第 5 拍另有错误，报告两声部的原事件号 1、5。

[第五类延留](../Counterpoint/FifthSpeciesDuration.lean)对照 [Open Music Theory 的 SUS 条目](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/embellishingTones.md#L58)：协和准备、跨和声延续、同一和声内下行级进解决。原第五类的强拍许可已要求同一原事件。本练习再要求准备切片从该音起点开始、延留时长不超过准备时长。准备一拍后延留三拍仍通过旧许可，新增检查在第 4 拍报告超时。弱位经过音和邻音均保留旧条件，见 `weak_ornament_iff`。

## 全谱与插部

一对声部满足模仿关系时，还须检查其余声部与该段重叠的部分。全谱判据保留各入口及其占用的时间窗，便于区分主题出现和段落功能。

[Combination.lean](Combination.lean) 沿用上下两节的对位与赋格术语。`multiple` 接受任意多个形状不同的主题，分别核对题答。插部在同声部连续移调一个不足全长的主题片段。各主题在不同声部同时再现。`episode_reprise` 的两个主题于第 16 拍起奏，提前一拍即失败。整谱须满足 `Free`，包括指定进入之外的所有声部对。`invertibleScore` 交换两声部并把原低声部升高八度、大十度或纯十二度，在原谱和新谱分别核对声部次序和全部对位条件。八度交换使三度转成六度，五度转成与低音构成的四度，两例判定不同。这些条件是本库选择的可执行子集。

[Fugue.complementary_iff](../Counterpoint/Fugue.lean) 在原列已合规时，分别要求交换后的附加条件成立、所有互补为不协和类的列满足弱位经过处理。升高大十度时，小三度的互补为小九度。升高纯十二度时，大六度的互补为小七度。`held_complements` 核实两个保持音在强拍上的失败例。`parallel_after` 对相邻两列证明交换仍保持同向运动，若相邻两个互补跨度模十二相等且均为 0 或 7，则同向运动构成平行纯音程。`sixths_to_fifths` 检验两列原为大六度，升高大十度后为平行五度，交换前后逐列协和。[WTC I 第 1 赋格](../../Services/Corpus/README.md#乐章与赋格)在全谱上分别报告自然音级距和半音跨度的检查，复声部同时发声导致上下文不唯一时单列。

## 卡农和双重赋格

明尼苏达大学开放教材 [Composing Canons](https://open.lib.umn.edu/musiccomposition/chapter/composing-canons/) 讨论严格模仿。`Canon.lean` 检查给定完整主题的等时距进入。先行声部与每个追随声部必须互异，进入时距为正且小于主题长度，移调使用字母级数和半音数。`Canon.overlap` 证明相邻追随声部在时间上交叠。检验对象是指定主题的各次完整陈述，不限制其前后乐句。

Percy Goetschius 在 [The Double-Fugue，第十五章，第 161、165、167 节](https://playablebook.com/applied-counterpoint/sections/17-chapter-xv-the-double-fugue/) 讨论两主题结合、独立呈示及同时呈示。`DoubleFugue.lean` 取先后分别呈示、再同时结合的一种两声部形式。每次呈示均有主题与答题，沿用 [Fugue.lean](../Counterpoint/Fugue.lean) 的守音与守调规则。两个主题在相对首音的音程或音符时值上至少有一处差异，排除单纯移调。结合段要求两声部同时起止，逐事件核对原谱并在抽出的两条声部上执行 `Free`。`jointMeter` 只描述结合段。呈示中的其他材料、全曲调性布局、插部、再现及同时呈示的另一类双重赋格均留给其他判据。

[同时呈示](JointExposition.lean)在上述 Goetschius 分类中另取一型：两主题同时进入，两个答题也同时进入，每对各占不同声部。仍逐一核对主题、答题、结合段与该段对位。`after_both` 证明两次呈示都已结束才有结合。两组同起、结合段等长和后续再结合为本库的具体选择。先后呈示与原判据等价；两类在同一组入口上互斥。

复核时先定位主题和答题的起止，再逐声部检查同时出现的音。交换声部后，同一纯四度是否涉及最低声部可能改变，需要按新位置重新判定。
