# 和弦拼写、四部进行与数字低音的判据

## 模型条件与证据范围

本页来源对应 `Syntax.Harmony`、`Syntax.Functional`、`Syntax.Grammar` 与 `Syntax.EnsembleChecks`。判定输入是带拼写的有限和弦列或 `Core.Score`；调性、声部顺序、音域、时值、允许的重复/省略和终止类型由调用者或例子显式给定。文献用于术语、规则动机和所引谱本；Lean 定理只覆盖源码声明的离散规则与给定 BWV 436 片段，教学参数、自拟谱例及未标注的和声解释不扩展为整部作品或一般历史实践的结论。

读[四部终止示例](../../README.md#从一段四部终止开始)时，可以依次遮去内声部、恢复女低音、再检查全部四声部。外声部给出相同的终止走向，女低音的两个去向决定七音解决规则是否通过。要查实际作品的挂留，需再从[记谱事件](../../Core/README.md#延音与反复)回读起音与延续；模块按[和声与整谱](../README.md#和声与整谱)排列。

同一个音延续到下一和弦，或在和弦变换时同音重奏，音高序列可以相同。严格挂留还要检查两段声音是否来自同一原事件。本页先以 BWV 436 说明这种差异，再列[四声部规则](#四声部与原谱)、[转调条件](#转调与布局)和[数字低音](#数字低音与-partimento)的来源。

## BWV 436 第 20 至 24 拍

[Bach](Bach.lean) 使用 [R278 原谱片段](../BachSATB.lean)，由 [固定 wheel 复验](../../Services/Corpus/check_bach.py)。六列数字低音按原音符边界给出，逐声部检查拼写和低音。

女低音的 E4 在 B2 低音进入时重奏，随后下行至 D♯4，因此音高型四三解决成立，严格延续不成立。第 45/2 拍的 B7 含男高音 A3，删去七度或改判第一转位都会失败。

B7–E 在 E 大调是 V7–I，在 A 大调是 V7/V–V。`two_keys` 对两者逐音核对并分别检查功能连接，更换其中一个调号会失配。这里给出两种局部解释，独立调区仍需 `District.check` 的派生和边界证据。六列分析是本库据原音高推得，原谱没有提供这份数字低音标注。

## BWV 436 末句

固定版 music21 谱面女高音的七处延长号在第 7、15、23、27、31、45、55 拍。第 45 拍四部各有两拍，末句取 [47,56)，第一列的原始事件号为 41、49、47、49。第 47 拍女高音起始 E5，下行八度至 E4。低音起始 C♯3，固定 E3 主音的八度线缺少首个主音支撑。假设与证明见[全曲归约](../Analysis/Sources.md#bwv-436-全曲与局部归约)。

独立和声分析取 [When in Rome 固定版本 R278](https://github.com/MarkGotham/When-in-Rome/tree/1c61fe41b8c2910296d7d2bcbf6476c7c1f2fe35/Corpus/Early_Choral/Bach,_Johann_Sebastian/Chorales/278)。`remote.json` 指向 BWV 436 的 `bach/bwv436.mxl`。`analysis.txt` 第 4 行列分析者 Dmitri Tymoczko，第 25、28、29 行给出末句的十个和声起点，第 26–27 行注及经过音与下三度序进。按[原库许可说明](https://github.com/MarkGotham/When-in-Rome/blob/1c61fe41b8c2910296d7d2bcbf6476c7c1f2fe35/README.md#L254-L265)，新增和转换部分采用 CC BY-SA 4.0，既有分析沿用原许可。原件仅在本地读取。

| 拍位 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 109/2 | 55 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 原分析调性 | g♯ | g♯ | g♯ | g♯ | E | E | E | E | E | E |
| 原分析 | iv | V | IV6 | i | IV6 | I | V6/5/V | V | V7 | I |
| 本库备选调性 | E | E | E | E | E | E | B | B | E | E |
| 备选解释 | vi | V/iii | V6/ii | iii | IV6 | I | V6/5 | I | V7 | I |

`FinalPhrase.fourteen_columns` 沿所有声部起奏的并集读出 14 列。两套解释在十个和声起点的完整成员、拼写与转位均相符。把原分析第 49 拍的 IV6 当作自然小调 iv6 则会把低音 E♯ 读成 E。备选解释中的两个副属只按音高解释，后续和弦没有直接到达指定目标。`District.check` 要求大调，原分析的升 G 小调不在该判据的定义范围内。下文大调调区的派生只用于备选读法。

延续前一个和声标记时，第 47½ 拍男高音 B3、第 49½ 拍低音 F𝄪3、第 50½ 拍女低音 F♯4、第 51½ 拍低音 D♯3 使四列的严格成员条件失败。E 大调参照下逐列数字低音仍能还原四部，省略第 49 拍 E♯ 或后半拍 F𝄪 的升记号均失败。逐个连续三列检查 E 调属低音上方的四三挂留，此句没有符合的三列。

### 末尾四拍

`Closing.interpretations` 直接读取 [R278.second](../Analysis/FullScore.lean) 的四个整数拍。第 53 拍从低到高为 A♯2、C♯4、E4、F♯4，对应 F♯7 第一转位。按 E 大调的升四级低音配三、五、六度均符合，改成 A 自然音失败。下表取整数拍骨架，拍内换音另见[原谱索引](../../Services/Corpus/reduction.py)。

| 拍位 | 52 | 53 | 54 | 55 |
| --- | --- | --- | --- | --- |
| 记谱低音 | E3 | A♯2 | B2 | E3 |
| E 大调 | I | V⁶₅/V | V | I |
| B 大调 | IV | V⁶₅ | I | IV |

两套读法均逐拍核对和弦成员、低音、拼写和 `Idiom.link`。按 B 大调，第 54 拍高音 F♯4，前一和弦为第一转位，符合不完全正格终止的和声条件。按 E 大调，F♯7 指向属和弦，第 55 拍高音和低音同时到 E，符合完全正格终止的和声条件。若在第 54 拍直接拼接两种分析，沿用单调区的连接规则会失败。末尾四拍的枢纽读法另用下文的五列检查。

`Closing.five_columns` 按 [52,56) 实际起奏读五列，四个声部的首事件号依次为 46、55、53、56。女高音第 53 拍的 F♯4 延到第 55 拍，女低音在第 52、53 拍分别起奏 E4。男高音在第 54 拍和第 109/2 拍分唱 B3、A3，第二个半拍的属和弦必须计入七度。按 E 大调，五列为 I、V⁶₅/V、V、V7、I。数字低音、成员与转位、功能连接和终止分别检查。末两列的 A3 下行至 G♯3 符合七音规则，女低音 D♯4 下行至 B3 违背严格导音规则，`Examples.extended.progression` 因而拒绝末尾四拍的严格进行。各项沿用原规则。[原谱复验](../../Services/Corpus/check_bach.py)逐声部核对音高、事件号和时值。

`Closing.change_of_key` 在同一原谱上比较另一套五列解释。若把第 53 拍的半音变化 A♯ 当作 B 大调的导音，则第 52 拍 E 大三和弦可从 E 大调 I 重读为 B 大调 IV，第 54 拍 B 大三和弦又可从 B 大调 I 重读为 E 大调 V。第 109/2 拍出现的 A 自然音属于回归 E 大调的 V7。两次转换按 `Boundary.common` 检查完整和弦拼写、转位和声部进行。第一处误用 B 大调 I 作枢纽时，原谱成员不符。

三个假设调区按 [52,53)、[53,109/2)、[109/2,56) 划分。三棵功能树分别按 `District.check` 核对 I、V–I、V–I，树叶略去七音，实际声部仍核对四音。第 54、55 拍分别达到新调的终止和声条件。`confirmations` 从首调区尚未确认开始时失败，因为该区只有首列。假设此前已确认 E 大调时，后两调区的终止条件通过，末两列的严格导音条件仍失败。完整 `route` 保留拒绝结果。原谱可同时应用副属和弦解释与分调区假设，两者所需的边界、终止和倾向音条件各自列出。

## 音级、和弦与功能

Robert Hutchinson 的开放教材 [Music Theory for the 21st-Century Classroom](https://musictheory.pugetsound.edu/mt21c/) 中关于音阶、三和弦、七和弦、转位、数字低音、和声进行和终止的章节提供了基础术语。Martin Rohrmeier 的 [Towards a generative syntax of tonal harmony](https://doi.org/10.1080/17459737.2011.573676)（2011，§§3.2.1、3.3.2）给出主、下属与属功能区域的句法关系。库内的 [`Syntax.Functional`](../Functional.lean) 保留了带中心和弦的派生树。

[Diatonic.lean](Diatonic.lean) 沿用 `Syntax.Key` 和 `Functional.Region`。`Degree` 从 0 到 6 对应Ⅰ至Ⅶ级。`scalePitch` 按自然大小调计算拼写和跨八度坐标，`diatonic` 叠置三度，`major_intervals` 和 `natural_minor_intervals` 列出各级三音、五音、七音相对根音的半音数。比较和弦音时忽略八度并保留字母和变音记号。自然小调的 v 和 VII 保留原拼写，升高导音的属和弦由 `primary` 构造。

[Chromatic.lean](Chromatic.lean) 采用 Hutchinson 的[离调](https://musictheory.pugetsound.edu/mt21c/Tonicization.html)、[调式混合](https://musictheory.pugetsound.edu/mt21c/ModeMixtureSection.html)、[那不勒斯和弦](https://musictheory.pugetsound.edu/mt21c/NeapolitanIntroduction.html)和[增六和弦](https://musictheory.pugetsound.edu/mt21c/AugmentedSixthIntroduction.html)的概念。`applied` 以调内非主音的大、小三和弦为目标，检查至少一个调外音及其后继和弦。可选形态为 V、V⁷、vii°、viiø⁷、vii°⁷。借用取同主音另一自然调式。那不勒斯和弦限定第一转位，三类增六和弦用降六级作低音，`root` 在此表示常用低音配置。

`regionalStep` 是局部连接表。Ⅰ、Ⅲ、Ⅵ可作主功能，Ⅱ、Ⅳ作属前功能，大调Ⅴ、Ⅶ作属功能。自然小调 v 和 VII 留作单和弦分析。扩展规则包括下属到主、离调和弦到目标、增六和弦或 N⁶ 到属和弦或终止四六和弦。这里的主四六和弦按终止四六处理。`cadence` 依据末两个和弦、低音位置和终止高音识别完全与不完全正格终止、半终止、弗里几亚半终止、阻碍终止和变格终止。正格终止采用 V 或 V⁷ 到主三和弦，弗里几亚半终止是小调 iv⁶ 到原位 V。句尾由分析者指定。

[导音减三和弦](LeadingToneGrammar.lean)保留上述功能区域和产生式，另设大调属功能可用原位 vii° 的许可。低音字母按主音上方第七级核对，音级比主音低半音，上方分别取小三度、减五度。C 大调的 B–D–F 合格；B♭–D–F、B–D♭–F、B–D♯–F♯ 各有一项或多项不合格。`parses_iff` 给出任意有限列的分块条件，`closed_generated_iff` 在关闭新许可时恢复旧语言。新增词项的配置和开关由本库选定。

[实际导音减三和弦配音](LeadingToneVoicing.lean)沿用上述拼写、音域、间距和声部进行检查。对任意长度的和声计划，`readback_plan` 从 `readScore` 成功推出逐列时长和标签等于原计划。给定功能树的表层和各列标签到三和弦的投影，`readback_surface_alignment` 推出读回的投影与表层一致。`readback_origins` 在每列的四个声部中分别找到覆盖整列的带索引原事件。若 `profileReading` 也通过，`readback_adjacent` 给出相邻列的连续边界、四部写作与逐声部导音解决条件。

原位 vii° 的根音为导音。若 `doubleRoot=true`，完整导音减三和弦须有两个根音，省五音须有三个，而 `noDoubledLeading` 限制导音至多一次。`viiDim_root_copy_conflict` 对任意调和配音证明这一冲突。C 大调练习仅对导音和弦关闭重复根音要求，保留 `chorale` 其余条件。`leading_score_surface_alignment` 核对 B–D–F 与后继主和弦的功能树、标签、音符及配音，`leading_score_origins` 回读八个原事件。`wrong_resolution_same_tree_but_score_fails` 只改变解决和弦的低音八度，功能树和标签保持，导音解决失败。理论背景见 Huron 的 *Tone and Voice* 与 Hutchinson 教材的三和弦及四部写作章节；参数组合和谱例由本库选定。

## 四声部与原谱

David Huron 的 [Tone and Voice: A Derivation of the Rules of Voice-Leading from Perceptual Principles](https://doi.org/10.1525/mp.2001.19.1.1)（2001）讨论了声部进行规则的听觉依据。Hutchinson 教材中四部写作及七和弦声部进行的章节提供了和弦配置和倾向音解决的参照。[PartWriting.lean](PartWriting.lean) 的 `chorale` 是本库选定的教学参数。

| 条件 | 检查范围 |
| --- | --- |
| 音域 | 女高 C4–G5、女低 G3–D5、男高 C3–G4、男低 E2–C4 |
| 间距 | 相邻上三声部最多 12 个半音，男高与男低最多 19 个半音，单声部跳进最多 12 个半音 |
| 完整性 | 三度叠置和弦必须有根音、三音和所标七音。允许原位省五音，三和弦须有三个根音，七和弦须有两个根音 |
| 重复音 | 完整原位三和弦通常重复根音，Ⅵ级允许重复三音。四六和弦重复五音，N⁶ 重复三音，意大利增六重复主音。主调及局部目标的导音最多出现一次 |
| 进行 | 检查交叉、超越、六对声部同向平行五度或八度（含同度、复音程），外声部同向进入纯五或纯八且上声部跳进超过两个半音时拒绝 |
| 解决 | 导音上行半音，和弦七音下行一或两个半音，同一目标的导音或后继和弦同一七音可原位保持。另查增六外扩、N⁶ 的降二级和降六级、终止四六的四度与六度解决 |

[Score.lean](Score.lean) 以 `Core.Score` 的四条 SATB 声部和有理时长序列为输入，沿用 `Schenker.SATB.line`。每段须由四个音完整覆盖，长音可以跨段。四部须同时结束，时长为零的事件、空方案、休止和被截去的尾段均被拒绝。普通和弦分析要求段内全为和弦音，带挂留的片段另由数字低音规则检查。谱例均为本目录编写的检验用例。

## 转调与布局

[Modulation.lean](Modulation.lean) 参考 Hutchinson 对[调关系](https://musictheory.pugetsound.edu/mt21c/KeyRelationships.html)、[共同和弦](https://musictheory.pugetsound.edu/mt21c/ModulationsWithDiatonicPivotChords.html)、[无共同和弦的转调](https://musictheory.pugetsound.edu/mt21c/ModulationsWithoutPivotChords.html)与[等音转调](https://musictheory.pugetsound.edu/mt21c/EnharmonicModulationIntroduction.html)的分类。先分出同调、等音重拼与同主音关系，再按调号相同、相差一个或相差至少两个升降号区分关系大小调、邻近调与远关系调。

`tonalLayout` 要求开头为起始调主三和弦，依次核对每次转调和目的调，每段至少有一次正格终止。共同和弦在同一份谱上通过两种解释，保留音名集合和低音。等音转换允许重拼，逐声部保持绝对半音坐标。直接转调限于两调主三和弦相接。远近关系与转调手法分别判定。`common_chord_score` 用 C 大调Ⅰ兼作 G 大调Ⅳ，`distant_enharmonic` 把 C 调的德增六中的 F♯ 重拼为 G♭，形成降 D 大调的属七和弦。

## 数字低音与 Partimento

[FiguredBass.lean](FiguredBass.lean) 用字母级数和相对调号的半音变化表示数字。`Figure.steps` 从零计数，例如数字 6 写作 `⟨5,0⟩`。`figures` 展开三和弦及七和弦的常用转位数字，`satisfiesFigures` 要求各数字在上三声部出现，另允许重复低音。`suspensionCadence` 专查主音准备、属低音上同声部四度到三度的解决和回到主和弦的进行。现行判据要求该声部的同一发声事件贯穿准备与挂留。允许在挂留处以相同拼写重奏时，选用保留原分段判据的 `rearticulatedCadence`。

[Partimento.lean](Partimento.lean) 的历史与教学参照包括 Giorgio Sanguinetti 的 *The Art of Partimento*（Oxford University Press，2012，[书评及书目信息](https://doi.org/10.30535/mto.18.3.16)），Olga Sánchez-Kisielewska 的 [The Rule of the Octave in First-Year Undergraduate Theory](https://doi.org/10.71156/2994-7073.1243)（2017）和 Yongsik Kang 对 [Durante、Fenaroli 两套规则的比较](https://doi.org/10.36944/jspm.2021.10.46.1)（2021）。`octaveScore` 选用下表这一种大调八度规则，限定八个等时值低音逐级上行或下行，并由四部原谱检查各级上方音程、低音方向和声部进行。

| 方向与音级 | Ⅰ | Ⅱ | Ⅲ | Ⅳ | Ⅴ | Ⅵ | Ⅶ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 上行 | 5/3 | 6/4/3 | 6/3 | 6/5/3 | 5/3 | 6/3 | 6/5/3 |
| 下行 | 5/3 | 6/4/3 | 6/3 | 6/4/2 | 5/3 | ♯6/4/3 | 6/3 |

下行时从高八度主音向低音读表。在 C 大调中，低音 A 上的升六度为 F♯。`descending_octave` 与 `rejects_missing_sharp` 仅在这一处变音记号上有差别。

## 连续进行与版本参数

连续和声的许可条件随写作版本变化。检查调性布局时先固定各调区的功能解释，检查通奏低音时则先确定省写和延续记号的读法。

[Routes.lean](Routes.lean) 扩充了本库的连接规则。`Idiom` 分别选择连续离调、调式混合、半音三度关系及四部写作限制。连续离调要求前一副属的目标与下一副属的根音拼写相同。A7–D7–G7–C 是 C 大调的例子。半音三度关系要求同类大小三和弦、相距大小三度或其转位、有共同音。`route` 复用 `tonalLayout` 所查的逐区正格终止，再对每个大调区按原顺序取根三五音，交给 Rohrmeier 选定规则的 `recognize`。七音及转位仍由原谱检查。C 至 G 通过开放布局，开启回归要求时被拒。

[Continuo.lean](Continuo.lean) 的简记子集包括省写、5、6、7、单独变音、带斜线的六度、明写数字组和同低音续用。`carry` 表示沿用上一列音程，挂留音的延续另由 `heldAcross` 回查原谱事件。`strict_implies_pitch` 证明通过严格检查的乐谱都通过宽松检查。`rejects_reattack` 与 `weaker_fourth` 将 `fourThree` 中女高音的 C5 拆成两个同音事件，宽松检查通过，严格检查拒绝。`minorPlan` 从自然小调出发，可在上行低音升六、七级，在下行六级低音上另选升六度。`sequencePlan` 按模七的级差反复移位，`formula` 将序进与 V–i 或 i–4–3–i 方案接续，逐段检查原谱。简记与版本参数为教学选择，历史参照见上节，版本名仅表示所用参数组合。

## 离调与调区路径

Robert Hutchinson 的 [*Music Theory for the 21st-Century Classroom*：Tonicization](https://musictheory.pugetsound.edu/mt21c/Tonicization.html) 与 [Modulations with Diatonic Pivot Chords](https://musictheory.pugetsound.edu/mt21c/ModulationsWithDiatonicPivotChords.html) 分别作为离调与枢纽转调的教学依据。`TonalPaths.lean` 把局部目标和独立调区分开：局部判据要求副属和弦、目标列保持 `.stay`，并通过相邻列的实际 `transition`；调区入口要求非 `.stay`，区块通过功能树、调内和弦、配音、边界连接与结构确认。

`one_score_two_readings` 回读本库自拟的五列 SATB 练习 `toDominant`。C 大调的零基音级 4 是 G，末两列 D7–G 可在原调读作 `V7/V–V`，也可在 C→G 的分区中读作 G 大调 `V7–I`。两种读法保留四声部音符和时值，改变标签和分区。`route` 若要求回归主调，则拒绝这条单向路径。`Partitions.Example.unsplit.frames` 的候选分区为 `[5]` 与 `[3, 2]`，指定 G 大调为目标时只保留 `[3, 2]`，指定 D♭ 大调则无解。

`inner_voicing_failure_preserves_outer_cadence` 复用 `Cadences.Example` 的本库自拟 SATB 谱例：`arrival` 与 `upward` 的女高音和低音相同，外声部 PAC 条件仍成立；更改内声部后，完整四部写作检查由通过转为拒绝。该例区分外声部终止条件与四部配音、声部进行及倾向音条件。

[`TonalPaths.lean`](TonalPaths.lean) 对任意 `Partitions.Path` 证明相邻调区时间连续，后区有效，入口非 `.stay` 且通过 `transition`。`Rule.enter` 在区分首区和后区之前检查结构确认。关闭 `Rule.passing` 时，`path_strict_block_cadence` 证明每个区块（含首区）内部都有相邻两列形成完全或不完全正格终止。`strict_partition_rejects_unconfirmed_boundary` 排除进入未确认后区的划分。
