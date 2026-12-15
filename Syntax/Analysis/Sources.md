# 归约、分组与音乐解释的证据来源

## 模型条件与证据范围

本页来源对应 `Syntax.Analysis`、`Syntax.Schenker` 与 `Syntax.TonalReduction`。归约树、分组、节拍、延长、叙事和媒体时间都以原事件、分段、中心、偏好顺序或观测映射为输入；BWV 436 的数量来自仓库锁定的原谱复算。文献和原谱支持模型所引用的术语、版本与观测范围；Lean 定理覆盖所列事件和离散筛选条件，未给定的分析选择、独立分析者读法与作品解释仍由调用者提供。

同一首 BWV 436 有两种分层记录。[全曲网格](FullScore.lean)的 75、60、44 个位置按事件变化、外声部起奏和协和筛选；下文的 75、64、51 帧按内声部和外声部选择。比较时以拍位和原事件号连接两份记录。要重现某次删音，还需另查输入、被删音、保留音和理由。相关声明按[归约与分组](../README.md#归约与分组)排列。

| 研究问题 | 可直接检查的记录 | 需要另给的材料 |
| --- | --- | --- |
| [BWV 436 的归约](#bwv-436-全曲与局部归约) | 原声部、事件号、重起和延续 | 所选结构时刻与归约层级 |
| [调性音乐生成理论](#调性音乐生成理论) | 给定分析是否满足分组、节拍、时间跨度与延长条件 | 偏好顺序和[独立分析](#bwv-436-全曲独立分析的录入与比较) |
| [叙事与多层时间](#叙事与多层时间) | 事件次序、播放位置及循环 | 指涉、故事顺序与解释规则 |

## 事件与播放

[Narrative](Narrative.lean) 的 `Observation` 只包含起始事件、脉冲和片段。`Reading` 另附指涉、故事顺序、意义和规则。`none` 保留未判断的位置。[Media](../Styles/Media.lean) 沿用 `Film.frameAt` 的最近帧取整，按固定帧率、速度与偏移给出弱单调性。`Game.recorded` 排除空日志。两处正反例均为库内谱例。[浏览器实播](../Styles/Sources.md#浏览器实播)另列按这两份谱制作的片段、帧号误差与两次相同输入下的频峰。外部作品与独立标注待接入。

## BWV 436 全曲与局部归约

[原谱检查](../../Services/Corpus/check_bach.py)从锁定的 music21 版本重建时间格。在仓库根按[固定语料与实谱复核](../../Services/README.md#固定语料与实谱复核)创建 `work`，导入 `corpus` 后运行 `python Services/Corpus/reduction.py "$corpus" "$work/reduction.json"`。75 个事件边界各保留四部原事件号、起点、时值、当前小节与起奏状态。`aboveBass` 记录相对记谱低音的半音差模 12，`bassDegrees` 对照实际最低音和完整匹配的根音。两处 E 大调下行取第 20、22、23 和第 52、54、55 拍。`R278.both_descents` 连接 `Hierarchy.degrees`。第 22 拍的 A26 与第 54 拍新奏的低音分别由原时值回读，另以替换 A25、改变低音起奏和删支撑作负例。

[全曲复算](../../Services/Corpus/reduction.py)的 `layers` 先处理仅内声部起奏的切片，再处理含外声部起奏的切片。按原声部相邻事件的半音数选择。所有起奏均作同向级进或相邻二度回归，或所有起奏都是同音重奏时，删去该切片。每步优先保留端点、两处支撑、两帧间精确交换音高与解决证据，未解释处保留。`trace_source` 证明任意多层选择仍保留含原号的四部切片及顺序。

`projections` 逐层把保留的切片投影至四个声部。`input`、`retained` 和 `removed` 记录含休止的原事件号。`sources` 按原号列起点、拼写、各切片的拍位、起奏状态、选择及原因。某原号只要仍在一帧出现就保留。末层 S39、B46 的起奏帧均已移除，后续帧仍包含各自的持续音，见 `retainedBySustain`。

| 层次 | 切片 | 原事件数（S、A、T、B） | 有效三帧窗 | 级进声部 | 低音支撑窗 | 交换声部对 | 允许四部删帧的窗口 |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 原谱 | 75 | 49、59、58、60 | 70 | 52 | 1 | 3 | 0 |
| 内声部选择后 | 64 | 49、55、51、60 | 59 | 37 | 1 | 3 | 0 |
| 外声部选择后 | 51 | 46、50、48、49 | 46 | 22 | 1 | 1 | 0 |

各层的 `line` 按保留事件顺序重算。按 [UpStep](../Schenker.lean#L23)，相邻两音的字母含音区相差一级，半音数为一或二，才计作级进。`pairs` 另核同拼写重奏及 [Transfer](Continuity.lean#L50) 的同字母、同变音、异八度。原谱后者到达 S41、B16、B40。`runs` 记录连续至少两步同向级进的最大区间，休止中断进行。`triples` 分列同向经过、上下邻音回到原拼写、根音向上依次奏出大小三和弦的三音及五音。原谱各声部的连续三事件均未满足 `Schenker.Arpeggiation`。另取低音首音作候选主音，按 [BassLine](Hierarchy.lean#L30) 上行纯五度或下行纯四度再回到同一音区的主音，B23–25 和 B28–30 均为 E3–B2–E3，分别起奏于第 20、21、23 拍和第 27、29、31 拍。前者另有第 20、22、23 拍的 E 大调支撑，后者局部调性待核。

`257bf44` 在 218 从原谱复算两次，输出逐字节相同。下表每格按 S、A、T、B 顺序列出命中数。重奏、音区转移按相邻事件对计，经过音、邻音、分解三和弦和低音主属主按相邻三事件计。连续进行按不再向两侧延伸的同向级进序列计。

| 关系 | 原谱 | 内声部选择后 | 外声部选择后 |
| --- | --- | --- | --- |
| 同音重奏 | 3、10、13、0 | 3、12、13、0 | 4、14、14、1 |
| 音区转移 | 1、0、0、2 | 1、0、0、2 | 1、0、0、2 |
| 经过音 | 20、15、16、18 | 20、11、3、18 | 16、7、2、1 |
| 邻音 | 6、14、5、5 | 6、11、5、5 | 5、7、3、1 |
| 分解三和弦 | 0、0、0、0 | 0、0、0、0 | 0、0、1、1 |
| 低音主属主 | 0、0、0、2 | 0、0、0、2 | 0、0、0、2 |
| 连续进行 | 10、12、9、9 | 10、9、3、9 | 8、7、2、1 |

末层有两组三和弦分解。男高音 T2、T4、T6 在第 2、3、4 拍奏 E3–G♯3–B3，低音 B49、B51、B53 在第 47、49、50 拍奏 C♯3–E♯3–G♯3。两组的三个事件在原谱中各隔一个事件，到末层才相邻。

`windows` 按各层相邻三帧逐项检验 [SATB.Rewrite](../SATB.lean#L48)。第 24 拍含休止，每层排除三个窗。`Linear` 数每窗作同向级进的声部，`Held` 要求三帧拼写和音区相同。`Bass` 只核对音级按上行七个半音后回原音级的关系，各层均仅第 27、29、31 拍符合。单声部级进或低音支撑删帧要求其他三部均保持。`Exchange` 要求两声部均作级进、起始音级不同、终点交换音级且运动方向相反。前景依次在第 2、5/2、3 拍的 S/T，第 35/2、18、19 拍及第 33、34、35 拍的 S/B 成立。另两部各须保持、级进或在低声部符合 `Bass`。首窗女低音 B3 至 C♯4、低音 E3 至 C♯3，均未满足附加条件，`blocked` 记录声部序号 1 和 3。各层 `Rewrite` 均无命中，75、64、51 帧记录上述两次选择的结果。

`resolutions` 核对准备音、相对低音的不协和音程、下行级进及解决时低音是否仍为同一事件。挂留要求同一原号延续，同音重奏要求连续原号且有新起奏。每个有效窗核对三个上声部。三层均未发现满足上述条件的挂留，每层各有一次重奏解决，均在第 41/2、21、22 拍的同一组女低音事件。第 21 拍女低音 A25 与 A24 均为 E4，至 A26 下行解决，低音 B24 持续到第 22 拍，符合 [RepeatedFourth](Continuity.lean#L71)。重放逐项检查持续音来源、声部交换及其他声部条件、重奏与延续、逐声部进行和两种分解的判定。

两棵二叉树先按原小节内一拍、半拍、四分之一拍的半开窗细分，再把相邻小节合成全曲。时间跨度树先取小节首，再取整数拍。延长树先取已标出的支撑，再取根音与实际最低音同音级的位置。平局取最早者。程序逐树检查叶序原样回读、分组与拍窗覆盖、每层中心来自子树、根之外各有唯一父节点、依附边之间的投射性。只在两端根音唯一时按外声部拼写区分强延长、弱延长与进行。另列首次父节点差异和时间跨度重要性偏好冲突。此处的叶是四部全部事件边界，含个别声部持续的切片。下文 `Matches` 的上下声部同步起奏另有前提。`ba02611` 的两树首次分歧在第 0 拍，它在时间跨度树中为根，在延长树中依附第 20 拍。按时间跨度重要性比较有 27 条偏好冲突。延长树 74 条边中，进行 47 条，强延长 10 条，弱延长 3 条，根音未定 14 条。独立分析者对整曲解释的核对待补。

### BWV 436 全曲独立分析的录入与比较

[分析表](../../Services/Corpus/gttm.py)从固定 wheel 重新读取 R278 的 MusicXML，逐项核对源谱摘要、乐谱和事件定位表。按上文复核入口设置 `wheel`、`corpus` 和 `work` 后，在仓库根运行以下命令。输出目录须未占用。

```sh
python Services/Corpus/gttm.py "$corpus" "$wheel" "$work/gttm"
python Services/Corpus/test_gttm.py --corpus "$corpus" --wheel "$wheel" -v
```

将原谱和 `template.json` 单独交给分析者。表内 75 个 `frames` 按全曲拍位排列，每帧四部各列原事件号、起奏状态、音高拼写、事件起点与时值、小节序号与原小节号、谱内音符序号和当前拍位偏移。这些定位字段须保持原样。`analyst`、`version`、`method` 由分析者填写标识、分析版本与判断依据，完成独立分析后由本人将 `independent` 置为 `true`。

- `grouping` 以字符串写最底层各组的起拍。相邻两组用二元数组合成一组，递归合成全曲。首组从 `"0"` 开始，起拍须按原帧顺序严格递增。每组到下一组开始前结束，末组延至全曲末尾。
- 每帧的 `strength` 按弱、中、强填整数 0、1、2。按各底层组的起点和组内强度至少为 1 或 2 的帧，分别切出两层拍窗。此处比较事件处的节拍强度，未发音拍点另见下文 `Meter` 的等距网格。
- 对 `timeSpan` 和 `prolongation` 各自从头逐帧处理。当前帧先作为独立叶子加入末尾，再依次合并最后两个相邻子树。无合并填 `[]`。每次合并必须沿用两个子树之一的中心拍位。`timeSpan` 按合并顺序列中心拍位字符串。`prolongation` 的每项为 `[中心拍位, 连接类别]`，类别取 `strong`、`weak`、`progression` 或 `unknown`。未选作中心的一方依附于所选中心。两树各合并 74 次，各留一个根。

两树都检查叶序、中心来源、唯一父节点和投射性。时间跨度树还须覆盖各层分组及拍窗。偏好另外比较。时间跨度树按分析者填写的强度比较，延长树按本库的支撑、实际最低音与根音是否同音级比较。偏好相同时允许不同选择。`preferenceConflicts` 另列延长树中子节点在时间跨度树上的重要性高于父节点的边。`relationDifferences` 保留所填类别与本库依据谱面计算的类别之间的差异。

收到分析者原件后，令 `first`、`second` 指向各自完整的表，可一次导入一份或多份。

```sh
python Services/Corpus/gttm.py "$corpus" "$wheel" "$work/gttm-reviewed" --readings "$first" "$second"
```

`comparison.json` 的 `events` 按拍位列四部原号。编号 0 为 `reference`，其余编号从 1 起按 `imported` 的输入顺序排列，保留文件名、摘要和分析者所填信息。`comparisons` 逐对比较全部拍位，按字段列出一致、分歧和未定的位置与数量，并定位首处分歧。每份分析的 `points` 给出组首、在该帧结束的各组起点、强度、两树父节点及在该帧结束的各子树起点与中心。连接类别只在两者都有相同父节点且类别已知时比较。导入状态 `submitted` 仅登记来件。没有来件时状态为 `pending`，独立分析与比较均为空。集成测试在原谱上改变事件号、起奏、分组、拍窗和两树结构，另以结构成立但违背偏好的读法检查差异定位，测试结果不计入独立意见。

### 归约的首尾条件与末句

`Reading.endpoints` 给出一个全曲反例所需的必要条件。对下文既有的四类 `IndexedStep`，保留事件号可以改变，但首尾发声音的拼写与音区在任意多次归约后保持。固定 E3 为主音，三度、五度、八度线分别要求 G♯4、B4、E5 起始。BWV 436 全曲第 0 拍的女高音是 E4。[原谱检查](../../Services/Corpus/check_bach.py)把全部女高音事件送入 Lean，由 `first_pitch_obstruction` 排除任意低音声部与这条完整女高音在上述规则下构成 `Fundamental` 的可能。局部三度下行仍成立。若要处理主线起始前的旋律，需要为该段另给分析规则和依据。

[末句的八度下行](../Harmony/Bach.lean)从第 47 拍开始。女高音原事件 41–48 依次为 E5、D♯5、C♯5、B4、A4、G♯4、F♯4、E4，与 `Hierarchy.degrees` 的八度序列相同。低音原事件 49 从 C♯3 起，第 52 拍才奏出三度下行所需的 E3。若仍以 E3 为主音，`Reading.endpoints` 要求背景低音从 C♯3 起，两个八度位置的属音方案都要求以 E3 开始。`octave_descent` 由此排除这对外声部在该句形成既有 `Fundamental`。原延长号、和声分析版本与备选调区见[末句对照](../Harmony/Sources.md#bwv-436-末句)。

[末句低音的两套归约](../Harmony/Bach.lean#L249)取同一前景，即四分拍区间 [47,56) 内的原低音事件 49–59。`BassReadings.early` 把 C♯3–D♯3–E♯3 中的事件 50 视为经过音，`late` 改取 E♯3–F𝄪3–G♯3 中的事件 52。两种分组均按上行二度的拼写和半音数核对，首次取舍分歧在第 48 拍的事件 50。两者随后都删去 C♯3–D♯3–E3 中第 51½ 拍的事件 55。`three_layers` 逐层列出全曲事件号，前景、中景、背景分别为 11、10、9 音。以上为本库的局部经过音分析。`reduction.py` 输出的 `finalPhrase` 从四部原事件回读两套索引，逐步核对经过音两侧的拼写及半音数。女高音 41–48 各层均保留。第 52、54、55 拍的局部支撑分别为 S46/B56、S47/B58、S48/B59。第 54 拍 S47 延续，B58 新奏。把中景原号 B51 改为 B50、删去中间支撑或把 B58 改为延续，重放分别报告出错层、支撑缺失或起奏错误。

`no_support` 适用于该低音的任意 `Hierarchy.Reading`。归约保留首音 C♯3 和尾音 E3，而两种 `BassLine` 都要求首尾是同一主音。因此 `no_fundamental` 对任意调性、三种基本线和任意上声部均成立。此结论依赖整句起止和现有归约规则。第 52 拍起的局部支撑另见[末尾四拍](../Harmony/Sources.md#末尾四拍)。

## 调性音乐生成理论

调性音乐生成理论（GTTM）对良构与偏好分别给出规则。查某条规则的编号和版本用[四类规则对照](../../PLAN4-GTTM.md#四类规则的编号与条件)，比较一首作品的两份标注则以原谱事件号对齐。

Fred Lerdahl 与 Ray Jackendoff，[*A Generative Theory of Tonal Music*](https://direct.mit.edu/books/monograph/4673/A-Generative-Theory-of-Tonal-Music)，MIT Press，1983。规则编号按[原书索引](https://doi.org/10.7551/mitpress/12513.003.0016)。规则内容对照 Hirata、Tojo 与 Hamanaka 的 [ISMIR 2007 教程](https://gttm.jp/hamanaka/wp-content/uploads/2015/12/ISMIR2007Tutorial_Slide.pdf) 及 Nicola Kietz 所录[分组和节拍规则](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/112.htm)。

- `Grouping` 模块中的 `GTTM.Group` 把 GWFR 1–5 限于二分的底层分组。每个末端块至少有一个音，内部节点把两个相邻子组完整拼接。`Group.contiguous` 给出每个子组前后的谱面片段。[Continuity.lean](Continuity.lean) 另查两组首尾共享连续起奏，省略取边界合并为一次根音低音起奏的情形。`preferred` 按给定非负整数权重相加休止、音区距离和右侧拍位强度，谱例改变休止与强拍权重后切点改变。权重与边界条件均为库内选择。
- `Matches` 按四分音符的有理数倍指定最小脉冲。两个声部同起同止，允许在和弦之间休止。两条 `timeline` 分别核对起音、时值与拼写，根音取分析者提供的十二平均律音级。`BoundaryCue` 按四音窗口记录 GPR 2a、2b、3a、3d 的局部证据。谱例中第二、第三个和弦之间有一拍休止。
- `Meter` 取零相位、固定层数、每层全段等距的二分或三分网格，覆盖 MWFR 1–4 的规则节拍情形。`strong_iff` 给出最高层拍点与步长整除的等价关系。`StressedLonger` 是 MPR 5a 的两音比较。分组和强拍偏好可相互冲突，模型保留各自的判断。

`Reduction` 模块对照 [Kietz 第 113 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/113.htm)、[第 114 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/114.htm)、[第 115 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/115.htm) 和[第 116 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/116.htm)。

- `segments` 保留每一个组，在末端块内按各层拍点切分半开区间，只记落在区间内的起音。`TimeSpan` 要求每个得到的非空片段在树中出现，允许二叉细分。这个约定选取 TSSR 1 和 2 的常规时间跨度，省去增广时间跨度。`MusicTree` 实现 TSRWFR 1、2、3a 的单事件普通归约。`PrefersMeter` 把 TSRPR 1 单独应用到每个子树，要求选中的中心事件达到该段最强拍级。
- [AugmentedSpan](AugmentedSpan.lean) 按 [Chromatone 第 III 节第 112–114 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L112-L114) 单独实现 TSSR 2b、2c。相邻拍与组界作为输入。`spansAt_iff` 保留所有严格位于前一拍与本拍之间的组界，`split` 对时刻非降的起音列给出精确拼接。`check_iff` 检查每个非空片段的子树和中心位置。蓝图 `thm:augmented-span`。
- [HeadFormation](HeadFormation.lean) 按[同页 TSRWFR 3a–d 的四个名称](../../PLAN4-GTTM.md)记录下级跨度类别、来源位置与中心。`Forms` 对普通归约取单事件，融合至少两个来源，变换至少一个来源，保留终止取有序两项。来源数量和输出形式为库内约定，三类特殊归约的许可条件外给。`check_iff`、`distinguishable_iff` 分别检验见证和比较所有可能输出。蓝图 `thm:head-formation`、`thm:head-formation-example`。
- `branches` 从另一棵树导出依附边。`head_and_children` 证明根与各边从属音恰好重排原事件，`connected` 证明按 PRWFR 3 每个事件都能沿依附边追溯至根。`connection` 依 PRWFR 2 按根音、低声部与旋律的相同程度区分强延长、弱延长和进行。`Projective` 逐边检查 PRWFR 4 对内部事件父节点的约束。`Branch.stability` 只取 PRPR 3 的分支方向排序。`importance` 统计事件在时间跨度树中担当中心事件的节点数，`PrefersSpan` 用这一计数具体化 PRPR 1，数值由模型约定。
- 同一休止谱例的两棵树保留相同的原音符和首尾次序。延长树让 G–D 直接依附起始 C–E，时间跨度树让 G–D 与末尾 C–C 组成一组。交换树的用途会漏掉这一组。

### 归约规则的判据与来源（36.2）

[RuleCriteria](RuleCriteria.lean) 在二叉树中分别检验良构条件和偏好。以下页码对应实际核对的转引文献，书中页码依该文献标注。

- [Dodson（2002）第 6 节附录 1，PDF 第 15–16 页与注 89](https://doi.org/10.30535/mto.8.1.1) 说明其节拍规则表包含 GTTM 第 347–348 页的全部节拍规则，新增规则另注段落，含作者自拟的 MPR 5.5。本库沿用 MWFR 1–4 的固定拍格版本；MPR 1–4 依次取平行组拍强序列相同、组首强拍、全体起音强拍、标记重音强拍。MPR 5a–f 依次涉及音、力度、连线、奏法、归约音、归约和声的持续时间。`MPR5` 接受分析者给出的持续时间，`mpr5a` 对接原有音长比较。`MPR5f` 另按 [Temperley 图 2](https://doi.org/10.1017/S0261143000008710) 的简写，以根音变化近似和声变化。MPR 6、7 的低音与终止稳定取标记的低音进入和终止组尾处于最高层强拍。
- 同一附录第 16 页列 MPR 8（Suspension）、9（Time-Span Interaction）、10（Binary Regularity）。第 8 条要求延留音比解决音处于更强的拍位，本库由分析者指定两音；`suspension_conflict` 证明其与两音皆在最强拍、两音跨度偏好解决音为强拍中心分别冲突。第 9 条偏好减少时间跨度归约冲突；本库在给定拍格表上最小化未达标分支的权重。第 10 条偏好每层隔拍为强，本库在零相位固定网格中要求每层都二分。
- [Hamanaka、Hirata 与 Tojo，第九章](https://doi.org/10.1007/978-3-319-25931-4_9) 第 9.5.2.2 至 9.5.2.6 节给 TSRPR 1、3a、3b、4、8、9。第 9.6 节转引 GPR 7（原书第 52 页）和 TSRPR 5（第 165 页，Metrical Stability），第 9.6.2 节以主支拍强不低于次支的跨度长度平方占比计分。`weight` 用叶数代替跨度长度，`metrical_stability` 和 `least_conflict` 给出取满及零冲突候选存在时的判据。`prefersSpan_iff`、`prefersSpan_paths` 对应 [Deliège](https://doi.org/10.7202/1013901ar) 转述的 PRPR 1 的库内计数版本，`joint_stability` 取两种偏好均满足；原有四层良构保留独立定义。
- [山川峻，第 10 页表 2.5](https://doi.org/10.5281/zenodo.6015095)（PDF 第 19 页）引東条敏与平田圭二《音楽・数学・言語》（2017）第 129–167 页，列 TSRWFR 1 有中心、2 叶为音符、3 从下位子树选中心、4 两音中末音较重要。前三项取单事件二叉归约，`segment_head` 给任一已划分跨度的中心位置，`inherited_head` 给直接子树继承。`Yamakawa.TSRWFR4` 仅作该表的附加判据；`time_span_choice` 给满足原有时间跨度条件而不满足该判据的例子。表 2.6 的 TSRPR 5 依强拍与和声不稳定的取舍表述，本库采用上引第九章的节拍稳定版本。
- [Clarke 第 5.4、7.4、7.8 节](https://doi.org/10.30535/mto.23.3.3) 说明 TSRPR 2、6b 的和声条件、7 的跨传统改写和 9 的结构终止偏好。`CadencedGroup` 只取终止进行是更大组的真后缀且有结束功能的情形。[Zaradzki（2025）第 676 页注 15](https://doi.org/10.1007/s10849-025-09448-6) 把跨域分组条件类比 PRPR 2，未列原文。
- [GroupContext](GroupContext.lean) 按[分组与节拍偏好](../../PLAN4-GTTM.md#分组与节拍偏好)区分 GPR 7 任一归约更稳定与两种同时无冲突。`grouping_iff` 对分组量化所有候选读法，`preferred_nonempty` 处理空列。MPR 5b–e 各自使用可缺省的时长标记，`marked_iff`、`incompatible` 给单项判据与两项冲突。蓝图 `thm:group-context`、`thm:group-context-mpr5`。
- [MarkedCues](MarkedCues.lean) 按[分组与节拍偏好](../../PLAN4-GTTM.md#分组与节拍偏好)对 GPR 2a–3d 按编号等权计分并检验 GPR 4；MPR 5f 分开比较归约和声时长与根音改变。蓝图 `thm:marked-cues`、`thm:marked-salience`、`thm:marked-harmony`。
- [SpanContext](SpanContext.lean) 按[教学页 III](../../PLAN4-GTTM.md#时间跨度中心与结构角色)分列 TSRPR 2a、2b、8、9。`common_iff`、`sum_iff` 比较两种评分；`eight_iff`、`nine_iff` 分别用较大组、全曲的结构角色。蓝图 `thm:span-context`、`thm:span-context-boundaries`。
- [SpanPreference](SpanPreference.lean) 按[教学页 III 与 Clarke 的两个版本](../../PLAN4-GTTM.md#时间跨度偏好的次序)分列 TSRPR 6、7。`six_iff` 比较配对延长树的给定稳定度，`seven_iff` 偏好形成终止的中心。`marked_iff` 另按 Clarke §7.4 的改写检查给定旋律片段。`order_iff` 对非空有限候选列给出两种次序选出相同成员的充要条件。蓝图 `thm:span-preference`、`thm:span-preference-order`。
- [Whitehorne（2019）第 44–47 页](https://doi.org/10.18357/tar101201918926)（PDF 第 9–12 页）第 44 页明确说明以下五条为转述（paraphrased）。PRPR 1 取时间跨度重要性，2 偏好同一跨度内的展开，3 偏好稳定连接，4 偏好从更稳定的延长中心展开，5 偏好平行材料作平行归约。本库 `Whitehorne.local_parent` 固定含子端的跨度，给父端在该跨度内的候选一分，其余零分；父端稳定度外给。`stable_local` 证明两项存在共同最大者时，和的最优集为交集。`parallel_positions` 以完全相同时值列认定平行，要求含中心方向的树形相同。
- 同文第 44–46 页图 7–11 的 PRPR 3.1–3.4 依次涉及分支类别、共同音高集合、旋律距离和方向、五度圈距离和方向。模型取原 `Branch.stability`、外给音级集合的交集基数、半音距离、十二音级五度圈最短距离。右分支上行和左分支下行都对应由父端到子端上行，同时起音及五度圈两条等长路径不取得方向偏好。`Whitehorne.PRPR3` 要求逐项不劣；`Example.direction_conflict` 为库内自拟的 C、G 例。第 47 页明确略去第六条与相互作用原则。
- [Rizo 与 Marsden（2016）§4 图 12](https://doi.org/10.1145/2970044.2970046) 引 GTTM 图 8.14，以分支间联系表示保留终止。[Marsden、Tojo 与 Hirata（2018）§2 图 1 图示约定第 2 项](https://doi.org/10.1145/3273024.3273037)将两音高事件配为一个事件。[CadentialRetention](CadentialRetention.lean) 在指定二叉分界保留两个中心，许可关系由调用者给定。`origins`、`accounts_for_surface` 证明原位置次序和事件重数恢复；`final_iff` 比较单中心末音偏好。`repeated_dominant` 用自拟的两个属和弦与同一主和弦说明单中心丢失前端选择。蓝图 `thm:cadential-retention`。
- [Deliège（1983）第 170 页](https://doi.org/10.7202/1013901ar) 把相互作用原则联系到 PRPR 1 和 3。对延长区域内的候选，分别比较时间跨度重要性和候选与区域端点之一的连接稳定性。例 13、14 讨论 K.331 第 1–4 小节的冲突，未给数值裁决公式。[Clarke（2017）§10.6 注 36](https://doi.org/10.30535/mto.23.3.3) 定位到原书第 248 页的评论，PRPR 6 条文仍待原书。[Marsden 第 412 页](https://doi.org/10.1080/09298210600578295) 列 fusion、transformation、cadential retention，[教学页与原书章节对照](../../PLAN4-GTTM.md)列 TSRWFR 3b、3c、3d，原书各项许可条件待核。
- [LocalReduction](LocalReduction.lean) 采用该教学页第 III 节 TSRWFR 4。分析者给定上级中心及直接从属的终止对，`checkDirect_iff` 逐标注检验上级至末项、末项至前项的直接边。`attach_iff` 排除上级至末项的边已在内部出现，并要求两中心不同、上级不同于前项；此时内层选右为充要条件。`different_rules`、`unconstrained_pair` 与山川表 2.5 双向比较。第 IV 节的交互原则另按区域内不同层级解释，`shortlist_iff` 只筛入最高两层，`relabel` 对严格递增重标不变，`maximal_survives` 保留全部最高候选。`tied_levels` 以中心次数作为库内例。蓝图 `thm:local-cadence`、`thm:local-levels`。
- [RegionAttachment](RegionAttachment.lean) 按[教学页 PRPR 2](../../PLAN4-GTTM.md#prpr-2-的跨度与从属)枚举含指定内点和一个端点而不含另一端点的子树。`check_iff` 同时检验两方向的真后代条件，`exclusive` 要求事件无重复。`Example.phrase_sides` 与 `Example.repeated` 分别比较从属方向和重复事件。蓝图 `thm:region-attachment`。
- [RegionCandidates](RegionCandidates.lean) 对 [TSRPR 8](../../PLAN4-GTTM.md#时间跨度中心与结构角色) 逐候选核对开端资格，对 [PRPR 2](../../PLAN4-GTTM.md#prpr-2-的跨度与从属) 取给定重要性下全部并列最高的严格内点。`beginning_iff`、`checkTree_iff` 分别给出两种偏好的量词。蓝图 `thm:region-beginning`、`thm:region-leaders`。
- [ProlongationalRoles](ProlongationalRoles.lean) 依[教学页 PRPR 6a–e](../../PLAN4-GTTM.md)在有终止组的严格有序候选上比较两种结构。开端与结尾、6c 类别、下属功能与重要性外给。四角色取最高的直接展开作右分支进行，五角色另有最高级的 6c，进行取次高一级。6e 允许终止首项的最重要真后代。`mem_reachable`、`check_iff`、`preferred_iff` 对应有限搜索、角色判定和候选偏好。`direct_of_strict`、`Example.indirect` 对照严格递降与并列。蓝图 `thm:prolongational-roles`、`thm:prolongational-roles-example`。
- `Whitehorne.Figures` 依第 45 页图 8、第 46 页图 12、第 47 页图 13 录入和弦，以相邻序号及单位时值编码。图 8 的共同音按音级去重后为 C、E，A、C 和 F、A、C。图 12 的首和弦稳定度严格较高作为假设，在每个子端可选其余两和弦为父端时，`figure12` 得到两个直接展开。图 13 的时间跨度树与中图取相同的二叉结构及中心方向。`figure13` 以中心次数检验 PRPR 1，只选中图；图注称单看 PRPR 3 分支条件倾向右图，右图根分支较强，两树逐边相加则同分。根分支优先或简单求和均属库内比较方式。
- 第 47 页实验例限四和弦、第一和弦作延长中心、忽略展开类型，称有十二种结构。`Whitehorne.mem_rooted` 对任意给定表层和中心证明二叉树枚举的充要条件。`Figures.twelve` 用图 13 的四个不同起音，计得有中心方向的二叉树 13 棵，按有向父子位置对的集合去重得 12 种。`same_hierarchy` 给出二叉树次序不同而父子对相同的情形。第 48–49 页图 14 的 45 个实验刺激另含展开类型与配平变体。
- `numbered_locations`、`numbered_projective` 以叶序号区分同时起音的每次出现，`tied_order` 给次序改变破坏投射性的反例。按物理时刻检查分支的严格内点时，原有 `projective_of_weak` 只要求非降。

`Interaction.mem_links` 依上述 Deliège 转述选两端点与严格内点，枚举所有候选连接。`Interaction.all_weights` 只用 `importance` 和 `Branch.stability` 两个整数指标，比较所有正整数权重下的共同最优解。`Interaction.competing` 沿用 Whitehorne 图 13 的时间跨度树，比较三种权重。这里的加权族及最优性判据是库内推论，PRPR 3 的其他子项仍按 `Whitehorne.PRPR3` 分列。蓝图 `thm:grammar3-interaction`。

[有限偏好序列](PreferenceOrder.lean)把上述 TSRPR 6、7 作为两条可选线索。候选列共用节拍与分组，评分取自然数。`select_eq_lex` 证明逐层保留最高分等价于按评分列作字典序比较。次序由使用者给定。只给开头与结尾中心两项时，先比较稳定度和先比较终止会选中不同项。加入兼有两种优势的第三项后，两种次序选出同一读法。

[硬约束与偏好交互](ConstrainedPreference.lean)固定节拍与分组。`directGroupBranchCount` 只数当前节点的直接子节点，`block` 为 0、`split` 为 2。这两个取值来自本库的二叉分组结构。固定节点时，分支数条件保留全部候选或全部排除。`phaseConstraint` 另给正周期 `p` 和小于 `p` 的自然数 `r`，要求中心起音满足 `head.tick % p = r`。特殊中心须属于某项通过 `HeadFormation` 检查的形成结果。

`grouping_phase_center_iff`、`mem_grouping_phase_center_iff` 和 `grouping_phase_center_eq_filters` 分别给出联合条件、候选列表成员条件及逐项筛选等价。`commute_iff` 证明先筛选再取偏好最大项与先取全局最大项再筛选结果一致，当且仅当可行域为空或含有全局最大项。`tied_candidate_retained` 保留满足条件的并列项，`excluded_global_max_difference` 给出可行域非空但排除所有全局最大项时的差异。具体分组和形成见证均由本库构造。

## 申克分析

William Drabkin，[“Heinrich Schenker”](https://eprints.soton.ac.uk/37510/1/Cambridge_Drabkin_HeinrichSchenker.pdf)，收于 *The Cambridge History of Western Music Theory*，2002，812–843 页。Mart Humal，[“The Voice-Leading Matrix as an Archetype of Tonal Counterpoint”](https://zurnalai.lmta.lt/wp-content/uploads/2022/12/MKP-VIII_Mart-Humal.pdf)，谱例 6 列出三度、五度与八度下行基本线。背景的两条外声部分别取基本线与低音分解。

`Hierarchy.Layers` 可列出任意多个中景。每一步使用 `Syntax.IndexedReduction` 已有的重复音、邻音、经过音和琶音化规则。`Layers.factor` 和 `Reading.intermediate` 证明任一中景的原谱索引、次序与结构音都能逐层追溯。`fromUrsatz` 接受既有双声部三度基本线证书。

`Fundamental` 采用固定音区，终止在低音主音上方八度。小调下行取自然小调的第六、七级。模型选首音、二级音、终音三个位置与低音 I–V–I 的原事件索引配对，要求各对在原谱上有共同发声的正时长区间。五度和八度线的其他经过音允许不同和声支持。五度线例中，先消去 G–A–G 邻音，再合并两个 F。错开属音 G3 与 D4 的时值，保留相同的音高和下标，配对检验失败。

`bach_outer_voices` 用 [BWV 436 第 5–6 小节的 R278 数据](../BachSATB.lean) 检查 G♯4–F♯4–E4 与 E3–B2–E3，并复核三个时点的四部原谱索引及发声区间。`Continuity.Bach.reduction` 由两条实际声部构造 `Fundamental`。外声部事件 0、1、2 在 0、1、3 拍起奏，`f3` 的第 2 拍仍属外声部事件 1，女低音已从 E4 转至 D♯4。把前帧内声部照搬至 `f3` 导致 `Sync` 失败。`Continuity.Layers` 另在自拟四部谱中核对同拼写八度转移、保持低音的邻音延长和一个声部先后奏出同一纵向音程两音的展开，保留的内声部事件逐一可查。

`Continuity.Bach.inner_steps` 在六帧前景上依次移去 `f2`、`f1`、`f4`。女低音 E4 在原事件 24、25 各自起奏，后一次在 B2 上形成四度类音程，至事件 26 的 D♯4 下行解决。`RepeatedFourth` 要求连续事件号、相同拼写与其余三声部保持同一事件，检查的两个 E4 有独立起音。`f1` 的女低音从与女高相同的 G♯4 落到低音 E3 上方八度。男高音从 B3 经过 A3 下行到 G♯3。保留 `f0`、`f3`、`f5` 时，逐帧可查根音、大三度和纯五度，改用 `f2` 或 `f4` 作为完整属三和弦则失败。删减顺序和和声解释是本库选用的局部分析。事件号按固定发行包的合并延音结果计算。

[FullScore.lean](FullScore.lean) 与[语料检查器](../../Services/Corpus/check_bach.py) 使用固定版本 music21 的 R278 全曲。Python 按合并延音后的起点表二分查找每帧原事件，Lean 按各行时长逐格展开。网格分母为各时值分母的最小公倍数。两端比较全部事件边界、至少一条外声部起奏、两外声部同时起奏且半音差模十二属于 0、3、4、7、8、9 的三列索引。该全曲筛选只取时间和纵向音程证据。三度基本结构的分析范围为上述四拍片段。`FullScore.R278.agrees` 从同一网格读取第 20–23 和 52–55 拍，逐项比较原事件号、拼写与起奏标志。女低音首拍分别为 G♯4 和 E4。第 22 拍的外声部事件号为 22 和 24，均延续。第 54 拍女高仍为事件 47，低音由 57 的 A♯2 转为 58 的 B2。交换两个窗口、把第二处低音起奏改为延续，判据均失败。

### 中断与休止

[五帧识别](InterruptedLine.lean)沿用 [Register](Register.lean) 的三度线模型。女高音走 3–2、3–2–1，低音先由主到属，再由主经属回主。两处属支撑也核对内声部。`detect_iff` 枚举保序五帧子列，允许插入其他帧。七帧例的次序取列表位置，只检验结构和归约。实际时间次序及声部事件另用四声部前景核对。

[声部连续性](InterruptionRests.lean)采用本库的左闭右开时间窗，从第一次属支撑结束到第二次主音起始。换音或保持均可连续发声。`unbroken_iff` 检查原声部内有无正长休止与窗口相交。两份自拟谱都删去首个 E4，女高音分别延长 D4 或在第 2 至 3 拍休止。后者的后续事件号相应增加，照搬前者的下标会使同步失败。

## 音乐时间

Jonathan D. Kramer，[*The Time of Music: New Meanings, New Temporalities, New Listening Strategies*](https://archive.org/details/timeofmusicnewme0000kram)，Schirmer，1988，[第 2.1 节](https://www.examenapium.it/cs/biblio/Kramer1988.pdf) 区别由先前事件引出的线性关系与由整体原则决定的非线性关系。Kramer 的 [“Postmodern Concepts of Musical Time”](https://www.uh.edu/~tkoozin/rhythm/KramerPostmod.pdf) 还讨论同时出现的方向、时间叙事与运动速率。

`MusicalTime` 取全段音域限制为非线性约束的一个例子。`whole_invariant` 证明重排保留此类两两约束，C–D–E 与 C–E–D 的上行性则不同。`Cyclic` 在有理时间轴上采样，要求至少两个完整周期，并按半开区间区分持续音与新起音。`Coexisting` 把两条周期不同的声部放在同一谱面，二拍循环与三拍循环的相位每六拍同时复位。`simultaneous_return` 证明任意两层的相位复位间隔恰为最小公倍数的倍数。周期、相位、音域和方向是本模型选择的可检测特征，Kramer 对多重时间的讨论还包括听者的经验和叙事结构。

## 音乐符号学

Jean-Jacques Nattiez，[*Music and Discourse: Toward a Semiology of Music*](https://press.princeton.edu/books/paperback/9780691027142/music-and-discourse)，Carolyn Abbate 英译，Princeton University Press，1990，[导论及第一章](https://archive.org/details/musicdiscourseto0000natt)。Nattiez 在介绍 Molino 的三分法时区分生成过程、其留下的痕迹与接受者的重构，指出生成和接受过程可以不同。

V. Kofi Agawu，[*Playing with Signs*](https://doi.org/10.1515/9781400861835)，第 2 章 [“Extroversive Semiosis: Topics as Signs”](https://doi.org/10.1515/9781400861835.26) 讨论话题指涉，第 3 章讨论开端、中段与结尾的内部结构。军乐语境中进行曲与号音的区分另参 Raymond Monelle，[*The Musical Topic: Hunt, Military, and Pastoral*](https://doi.org/10.2979/4086.0)，Indiana University Press，2006，第三部分第 8–10 章。可在 [Choice 书评的目录](https://doi.org/10.5860/choice.45-0774) 核对章名。

`Semiotics` 把可见痕迹限定为一个 `Voice` 的拼写、时值和次序。`Plan.signal` 从主音和音程写出号音，`Plan.parade` 按所给主三和弦依次写出三个音。两种过程都可写出 C4、E4、G4，时值为一拍、一拍、两拍。`obstructs_decoding` 证明只要两个获准的过程给出同一痕迹和不同意图，就不存在从痕迹对所有过程还原意图的单值函数。

`cues` 选取上行三和弦与短短长时值比例为两条演示性线索，`Interprets` 还要求话题与意义的配对出现在指定惯例中。`framing` 证明同一非空片段可以分别处于开端和结尾。这里仅实现谱面位置，未将位置直接解释为调性闭合。线索、惯例与计划意图是示例输入，历史作品的创作过程和听众反应需另有材料支持。

## 叙事与多层时间

[Narrative.lean](Narrative.lean) 复用上文的 `Interprets` 与 `Cyclic`。`Located` 从某一事件号开始截取声部，并累加先前事件的时值核对实际播放时间。`Flashback` 取同一指涉和同一片段的两次陈述，要求解释发生变化、播放时间前进、所指故事时间后退。侧重重复材料与意义变化的这一种倒叙及其标注是库内选择。故事时间与指涉由分析者给出。

`Layer` 允许各声部有不同的采样步长和局部周期，步长是基准脉冲的正整数倍。`common` 把各层换算到基准脉冲后迭代取最小公倍数。`aligned_sample` 在指定取样范围内把共同相位复归落实到实际声部上的音高读数。`three_layers` 例中的主题是两次 C、E、G，配上每拍换音和每两拍换音的两条声部。第 4 拍三层同时复归，主题第二次出现的事件号为 3。把起奏拍误记为事件号 3 或把慢声部按每拍采样、两拍一循环处理，检验均失败。

[Media.lean](../Styles/Media.lean) 中 `Screening.Displayed` 按每拍 480 格将谱面位置、经时间变换的演奏秒数和最近画面帧相连。`Changed` 对照前后两次主题的音高与时值变换，无须先填指涉。`Supported` 单独检查解释所用的惯例。自拟例中 C–E–G 移高两半音并将音长加倍，第二次从事件号 3、第 1,920 格开始。原速 120 拍每分钟，前两拍原速，之后每拍耗时加倍。回归点在第 3 秒，以每秒 24 帧计为第 72 帧。误填事件号 2、原速的第 2 秒、相邻的第 71 帧或移调半音数 1 均被拒绝。`displayed_order` 对单调的时间变换证明演奏秒数与同步帧保持弱序。故事顺序另按上文 `Flashback` 指定。

未标来源的短谱为库内构造。对给定分析的证明以所选规则为前提，听者之间的判断分布须从独立实验取得。
