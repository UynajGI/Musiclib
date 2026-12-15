# 从动机到曲式的判定条件与谱例来源

## 模型条件与证据范围

本页来源对应 `Syntax.Phrase` 与 `Syntax.Form`。动机、编辑轨迹、乐句和曲式均由有限的带时值音列、分段、调性和允许变换显式给定；`Core.Duration` 以四分音符为单位，音高保留书写字母与半音坐标。文献用于动机、图式、乐句功能和曲式分类的术语及谱例；Lean 结论只针对声明的离散判据与自拟示例，不能据此推断作品整体形式功能、听觉张力或作者意图。

在[动机编辑](Edit.lean)中，窗口起点和长度定位目标乐句，编辑脚本记录两端各消耗了哪些音。若还要从匹配反推移调量或时值比例，应先查是否存在保留音。全部删除或含替换且无保留时，见[无保留脚本的计数判据](NoKeep.lean)。乐句到全乐章的映射见[旋律与曲式](../README.md#旋律与曲式)。

Lean 教学谱例为自拟。[四重奏与赋格全曲](../../Services/Corpus/README.md#乐章与赋格)另取固定版本的原谱和和声表。时值沿用 `Core.Duration`，以四分音符为 1。音高同时保留字母和半音位置。

查一次再现时，先按[动机](#动机)核对音程及时间比例，再用[乐句与乐段](#乐句与乐段)判断材料承担的形式功能，最后在[多段曲式](#多段曲式与调性衔接)中核对调性与先后。给定分段和从原谱取出片段是两项独立条件。

## 跨段分析

[Development.lean](Development.lean) 沿用下列动机、图式与乐句资料。`compound` 使用分析者给出的二分声部标签，要求音区分开、至少两次交替，每部都符合给定最大半音步长。`across` 用原谱事件下标取出三次以上发展变奏，间隔包含休止，按实际时长计算。`hybrid` 选择弱终止前句接继续部和完全正格终止。`revision` 连续应用插入和删减，每步的输出与下一步的输入逐音相同。

图式另取 Do–Re–Mi 的 1–2–3 对 1–7–1 和 Quiescenza 的 ♭7–6–7–1 对持续主音。`decorated` 先检查组合后的骨架，再逐个核对实际发音与装饰时值。奏鸣曲分类参照 James Hepokoski 与 Warren Darcy 的 *Elements of Sonata Theory*（2006）。这里取第一型与第三型的两种简化方案，共用既有调性轮转和副题移调规则，前者省去独立展开，后者核对异调展开的主题变形。第二型的 `typeTwo` 按第二轮的实际材料检查展开和主调副题，排除在两者之间完整插回主调主部的例子。第四型取奏鸣回旋曲 A–B–A–展开–A–B′–A。第五型要求主调乐队呈示，随后按独奏与合奏标记对照第二呈示、展开和主调回归。`concerto` 的具体交替次序、主题原样重复及省略华彩的做法均为本库选择。`cycle` 自定跨乐章条件，含调性与速度对比、各乐章终止及末乐章主题移调再现。

## 旋律

- Open Music Theory 的 [Introduction to Species Counterpoint](https://viva.pressbooks.pub/openmusictheory/chapter/species-counterpoint/) 在 “Composing a Cantus Firmus” 中提出单一高点和四度及以上跳进后的反向级进。`singleClimax` 的实现位于 `Musiclib.Syntax.Phrase` 命名空间，按发音顺序从 0 计数，要求唯一最高音位于内部。`highPoints` 保留全部并列位置。轮廓与高点忽略休止。`compensated` 限于正时值、无休止的定旋律，末尾未补偿的大跳也不通过。大跳须同时跨至少三个字母步及同向至少三个半音，补偿为反向大小二度。
- [Harmonic Elision](https://viva.pressbooks.pub/openmusictheory/chapter/harmonic-elision/) 和 [Reinterpreting Augmented Sixth Chords](https://viva.pressbooks.pub/openmusictheory/chapter/reinterpreting-augmented-sixth-chords/) 讨论导音上行、属七和弦七音下行及其例外。`tendency` 和 `resolves` 在已知大调属七和声的前提下检查 7–1 和 4–3 的常规小二度解决。`tensionCurve` 是本库的简化指标。当前音属于上述倾向音和大跳到达音各计 1，范围为 0 至 2。指标不推断和声或听众的主观张力。

## 动机

[无保留编辑](NoKeep.lean)沿用 `Edit` 的脚本代价。由 `edit_counts` 可将两侧消耗写为删除数加替换数和插入数加替换数。`Changes` 只在 `link` 标出替换的下标处比较完整的音高与时值；`replacement_iff` 同时检查窗口、两侧长度和总预算。

[跨音节比较](MelismaTone.lean)采用 [Zhang、Cross 第 304 页](../../PLAN4-Chapters30-38.md#L37)的 I-I、E-E、E-I 三种配对。首尾来自配词满射各纤维的极值，语音高度独立输入。`adjacent` 用保序性排除前组末音和后组首音之间还有别的音符。

- Robert Hutchinson, Music Theory for the 21st-Century Classroom 第 11 章的 [Motive](https://musictheory.pugetsound.edu/mt21c/MotiveSection.html)、[Melodic Alteration](https://musictheory.pugetsound.edu/mt21c/MelodicAlteration.html) 和 [Fragment](https://musictheory.pugetsound.edu/mt21c/FragmentSection.html) 提供动机分割、移调和节奏扩大缩小的实例。`sameMotive` 要求至少两音、正时值、无休止、有向书写音程与时值逐项相同。`occurrences` 遍历事件下标，允许重叠。`sequenceOf` 只判别每次按同一非零半音距离和同一字母距离移调的严格模进。`exchange` 交换切点两侧片段。`augmentation` 和 `diminution` 允许正有理倍数，同时允许移调。
- J. Daniel Jenkins, [“Im Zusammenhang des Zwölftonwegs sprechen”](https://theory.esm.rochester.edu/integral/wp-content/uploads/2019/06/INTEGRAL_30_jenkins.pdf), Intégral 30 (2016), 99–116，讨论勋伯格对精确重复、修改和发展性变奏的区分。`developingVariation` 取可核对的局部关系，要求至少三次陈述。相邻陈述保留轮廓与时值而改变音程，或保留音程而改变时值。末次与初次需有移调以外的差异。作品整体的发展作用仍需分析者解释。

### 变换与编辑轨迹（31.2）

沿用上列 Hutchinson 第 11 章的移调、分割和时值变化。以下为本库的数学模型与推论。`Subject` 逐音保留书写音高和有理时值；下标从零开始。[Transform](Transform.lean) 对两个音高坐标同时取正或反号，再加书写音程；时值乘正有理数，次序可反转。`sequence`、`inversion` 对接已有移调伸缩和绕定音倒影。`position` 给出输入下标，`composition`、`inverse` 给出复合和双向复原。

[Stabilizer](Stabilizer.lean) 对总时值为正的动机用 `fixed_rate` 排除倍率异于一的稳定变换。固定逆行和倒影两标志后，首音决定移调量；`mem_stabilizer` 证明过滤四个候选恰得稳定子，`closed` 给出封闭性。`sizes` 比较 C4、等时值 C4–D4、时值 1 与 2 的 C4–D4，分别为 4、2、1 个。空列在任意变换下固定，正总时值假设也排除全零时值列。

[Edit](Edit.lean) 的独立归纳关系 `Aligned` 每步消耗至少一侧的首项：`both` 保留或替换，`erase` 截短源列，`insert` 扩充目标列。相等时保留计零，不等时替换计一，插入及删除各计一；`charge_pos` 明确每个非保留步的正编辑代价。`scripts` 固定两列并按剩余长度之和递归枚举全部轨迹，`mem_bounded` 给出任意预算下的成员充要条件。`truncate` 删除两端，`expand` 添加两端，`insertAt` 在两段之间插入，并由 `cost_truncate`、`cost_expand`、`cost_insertAt` 记录严格代价。`Aligned.lower`、`attained` 和 `distance_iff` 证明递推距离为最小代价。`window_iff` 处理包含休止的原始事件。`allMatches_iff` 对任意给定变换、源音列、目标音列与预算枚举全部连续窗和轨迹，包括重叠窗和末尾空窗。变换参数本身不计编辑代价。

`window_position` 将窗内下标加起点还原到目标谱，再经 `link` 和逆行坐标还原源谱位置；`pair_iff` 区分保留与替换，插入无输入下标。`repeated` 从两个等长 C4 中删去一个得到两种对应。`backward_edit` 将 C4–D4 逆行为 D4–C4 后与目标第二、三音 D4–D4 对齐，替换位置对应原首音，预算从一降到零即排除该轨迹。

[Correspondence](Correspondence.lean) 沿用上述音高、时值与编辑代价约定。`fixes_iff` 将非空列的倍率归一后再查四候选；原倍率可自由选取当且仅当总时值为零且归一候选固定原列。`source_follow` 从复合变换回查两个位置；`truncate_position`、`expand_position`、`insert_position` 给出三种轨迹的逐段下标。对每个时值为正、预算小于原列长度的情形，`Aligned.retained` 保证至少有一个音保留。保留音的时值比及书写音程与两个方向标记共同确定候选，`search_iff` 给出跨变换与全部窗口、轨迹的成员充要条件。预算达到原列长度时，`unbounded_rates` 说明全删除在空目标上允许任何变换。这些界与枚举方法属于库内推论。

## 加朗风格图式

Open Music Theory 的 [Galant Schemas](https://viva.pressbooks.pub/openmusictheory/chapter/galant-schemas/) 引述 Robert O. Gjerdingen, Music in the Galant Style (2007) 对图式的讨论。具体骨架逐项采用 Mark Gotham 的 [Galant Schemas – Summary](https://viva.pressbooks.pub/openmusictheory/chapter/galant-schemas-summary/) 各图式分表。表内的空格区分低音阶段，括号表示同一低音上先后发声的两个旋律音。

| 图式 | 旋律音级 | 低音音级 |
| --- | --- | --- |
| Prinner | 6 5 4 3 | 4 3 2 1 |
| Meyer | 1 7 4 3 | 1 2 7 1 |
| Romanesca | 1 5 1 1 | 1 7 6 3 |
| Fonte | 5 4 4 3 | ♯1 2 7 1 |
| Monte | (1 ♭7) 6 (2 1) 7 | 3 4 ♯4 5 |
| Ponte | 5 7 2 | 5 5 5 |

`Schema.identify` 接受按高声部、低声部排列的双声部 `Core.Score`。每个低音阶段都须与上方各音的时值和相等，音高按大调主音的相对字母位置与半音位置核对，允许八度置换并检查声部交叉。Ponte 也接受贯穿三音的持续属音。模型限于给定的无休止骨架，不检测中声部、拍位和曲式位置。

## 乐句与乐段

- William E. Caplin, [Classical Form](https://academic.oup.com/book/49159)，以及 Open Music Theory 的 [Foundational Concepts for Phrase-Level Forms](https://viva.pressbooks.pub/openmusictheory/chapter/foundational-concepts/) 和 [The Phrase, Archetypes, and Unique Forms](https://viva.pressbooks.pub/openmusictheory/chapter/phrase-archetypes-unique-forms/) 提供分组层级、句子与乐段的分析依据。这里用 `Passage` 表示一份乐汇的双声部材料，用 `Idea` 组成乐节，再由 `Subphrase` 和 `ParsedPhrase` 记录分组与乐句。分段由分析者给定，判定直接读取各组的谱面。
- `sentence` 检查呈示、继续与终止。呈示由两次轮廓和节奏相同的基本乐思组成，起于主和弦外声部，第二次末尾低音回到主音。继续选取开头两个单位缩短或等时单位内音符增多两种证据。分裂只比较时长。终止可位于继续部内。`parallelPeriod` 只覆盖同调平行乐段，前后句均为基本乐思加对比乐思，前句半终止或不完全正格终止，后句完全正格终止。
- [Introduction to Harmony, Cadences, and Phrase Endings](https://viva.pressbooks.pub/openmusictheory/chapter/intro-to-harmony/) 说明正格终止及半终止。`Passage.cadence?` 取大调中同节奏外声部的缩谱，两个声部严格分离且每个音时值为正。半终止检查低音从非属音到属音、上方为属三和弦音。正格终止要求原位属三和弦到原位主三和弦的外声部，上声部末音为主音时判为完全正格。中声部和调性已由分析者确定。
- [Expansion and Contraction at the Phrase Level](https://viva.pressbooks.pub/openmusictheory/chapter/expansion-and-contraction/) 区分内部扩展、终止后的外部扩展与缩减。`Insertion` 比较主体和终止段之间有无同一段正时值材料的两份谱，证明增加的时值恰好等于插入段时值。`postCadential` 另查终止之后从主和弦起始的附加段。

## 多段曲式与调性衔接

术语与曲式分类参考 Caplin 的 [Small Binary](https://doi.org/10.1093/oso/9780195104806.003.0008)、[Small Ternary](https://doi.org/10.1093/oso/9780195104806.003.0007)、[Slow-Movement Forms](https://doi.org/10.1093/oso/9780195104806.003.0015) 与 [Rondo Forms](https://doi.org/10.1093/oso/9780195104806.003.0017)。以下各项是本库选择的具体谱面条件。

- `Form.Section` 从乐段上声部截取指定长度的开头作为主题。起调须有主和弦外声部，结束调须有完全正格终止。直接连接要求前段结束调与后段起调相同。有过渡段时检查前调的主和弦开头和后调的半终止。
- `continuousBinary` 取大调连续二部曲式，第一段由主调到属调，第二段由属调返回主调。`Ternary.valid` 取三段各自调性闭合的 ABA，中段主题对比，末段主调和主题都返回。`Rondo.valid` 取五段 ABACA，两次插部主题相异。主题再现保留有向音程和节奏，允许移调。
- `variations` 检查固定低音的一类主题与变奏。各段均在同一大调闭合，低音及其时值完全相同，至少两个变奏的上声部彼此不同。主题变形采用 `variationStep`。

## 装饰音与演奏时值

同一个装饰记号有不同的时值解释。判定所选版本时先固定主音与装饰音各占多少时间，再核对它们展开后的总时值。

- Paul Badura-Skoda 的 [The Longer Trill](https://doi.org/10.1093/oso/9780198161554.003.0016)、[Pralltriller](https://doi.org/10.1093/oso/9780198161554.003.0014)、[Bach’s Mordent](https://doi.org/10.1093/oso/9780198161554.003.0017)，以及 Frederick Neumann 的 [The Turn](https://doi.org/10.1515/9780691213347-050) 提供术语和演奏背景。`Ornament.fits` 的颤音要求本音与同一上方辅助音至少交替四音，允许任一音起奏。上、下波音是本音、辅助音、本音。回音取上、本、下、本，逆回音取下、本、上、本。辅助音须为书写上的大二度或小二度。
- Bernard Harrison 的 [Appoggiaturas: Notation and Interpretation](https://doi.org/10.1093/oso/9780198163251.003.0007) 讨论对半分、附点时值取三分之二等惯例及其历史局限。`appoggiatura` 和 `dottedAppoggiatura` 分别检查倚音与本音时值为 1 比 1 和 2 比 1。`shortGrace` 选取倚音短于本音的情形。三种情况都从本音借时，不覆盖提前借用前一音或连结线后的解决。所有演奏音时值都须为正，总和恰好等于书写时值。
