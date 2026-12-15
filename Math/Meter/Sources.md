# 拍号、拍组与起音

[数学库索引](../README.md#节奏与节拍) · [原事件和延音](../../Core/README.md) · [演奏时间](../README.md#演奏与信号)

`Math.Meter` 下的模块大多在 `Musiclib.Meter` 中声明对象。谱时以四分音符为一，连续发音由单个事件表示。弱拍起音延续越过强拍时，强拍有发声音而无新起音。

## 拍号与节拍位置

[Math.Meter.Grid](Grid.lean) 依赖 `Core.Time`。`Signature` 记录分母的二进制指数及每拍含有的分母单位数。`Plan.Valid` 允许首小节缺前部、尾小节缺后部，中间小节须完整。`Plan.locate` 给出从零开始的小节号和计入弱起前缺失时值的小节内位置。

| `Signature` | 拍号 | 八分音符分组 | 小节时长 |
| --- | --- | --- | --- |
| `⟨2,[1,1,1]⟩` | 3/4 | 2 + 2 + 2 | 3 |
| `⟨3,[3,3]⟩` | 6/8 | 3 + 3 | 3 |
| `⟨3,[2,2,3]⟩` | 7/8 | 2 + 2 + 3 | 7/2 |

[Math.Meter.Grouping](Grouping.lean) 和 [Math.Meter.Subdivision](Subdivision.lean) 都导入 `Grid`。`BeatGroups.six_eighths` 比较等长的两种分组，`BeatGroups.boundary` 把小节分界点归入后一小节。`Subdivision.greatest` 要求时值表中有一个指定的正时值，求使所有时值为整数倍的最大正单位。

**来源与条件。** Gotham、Hamm 与 Shaffer 在 *Open Music Theory* 的 [Simple Meter and Time Signatures](https://viva.pressbooks.pub/openmusictheory/chapter/simple-meter-and-time-signatures/) 中区分拍数、单位时值和拍的二分；[Other Rhythmic Essentials](https://viva.pressbooks.pub/openmusictheory/chapter/other-rhythmic-essentials/) 讨论复合拍的三分、休止和切分。库内等级只编码强弱顺序：首拍为 4，四拍组的第三拍为 3，其他拍为 2，单拍的二分点与复合拍内部单位起点为 1，其余为 0。

`bach269_pickup` 使用 [BWV 269 第 0 小节](../../Services/IO/fixtures/bwv269-pickup.musicxml)的 G4、D4、B3、G2，各声部均为 10080 divisions，即一拍。

## 复节拍、速度与序列

[Math.Meter.Layers](Layers.lean) 依赖 `Math.Meter.Grid`、`Math.Global.Indian` 和 `Math.Transformational.TotalSerialism`。`Grid.Hit` 在整数时轴上以同余定义击点；`coincidence` 判定两层相位之差能否被周期的最大公约数整除。[Math.Meter.LayerFamily](LayerFamily.lean) 将判据扩展到有限层族，`joint_iff` 判定是否存在共同击点，`first_joint_after` 和 `least_cycle` 分别求指定位置后的首次重合与最小回归周期。

同一文件 `Layers` 还在 `Musiclib.Transformational.Serialism` 下给出 `joint_period` 与 `minimum`。两个独立参数列在各自列内无重复时，共同周期恰为两列长度最小公倍数的倍数。周期 3 和 4 的两列到第 12 格才同时复位。

**来源与条件。** [第 30 章](../../PLAN4-Chapters30-38.md)对照节拍层、拍组与速度。`Track.fits` 采用等长整小节，各声部共享正时长的基本格与终点，声部之间允许小节长度不同。粗层的相位与周期须和细层相容。分段速度模型取正的每拍秒数，末段以外按单位斜率延伸。

## 延音、切分与和声节奏

[Math.Meter.Analysis](Analysis.lean) 导入 `Grid`。`Span` 记录事件区间，`Plan.splitVoice` 按小节拆分并保留事件序号和绝对起点。`Plan.split_duration` 核对总时长；`Plan.syncopations` 对持续越过的每个更强拍位各记一项。`release_excluded` 排除恰在强拍结束的音，`ties_and_releases` 比较延音和重新起奏。`harmonicRhythm` 合并相邻相同音级集合，`inversions_merge` 演示转位合并。

[Math.Meter.Syncopation](Syncopation.lean) 依赖 `Core.Ties` 和 `Math.Meter.Dissonance`。`Accent.plan_iff` 将 `held` 对应到 `Crosses`，`silent` 要求休止覆盖达到指定强度的拍位。`exclusive` 证明两种条件互斥；`held_scale`、`silent_scale` 比较时间单位变化前后的判定。

**来源与条件。** [MusicXML 4.0 的 tie 元素](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/tie/)描述声音延续的起止。拆分同一发音产生的音符之间才加延音线；休止只拆分。力度或重音记号造成的切分需要另外的判据。

Harlow 等的 [Harmonic Rhythm](https://iastate.pressbooks.pub/comprehensivemusicianship/chapter/6-4-harmonic-rhythm-tutorial/) 按和弦时值记录和声节奏。这里把同时发声的音投影到十二平均律音级集合，忽略重复音、音区和转位。首尾全休止省略，中间全休止保留为空集合。经过音或省略音会改变集合；分析结构和声时应先做和声化简。

## 节拍不协和

[Math.Meter.Dissonance](Dissonance.lean) 依赖 `Math.Meter.Analysis`。`Layer` 记录等距起音的周期和归一化相位。位移型要求周期相同而相位相异；分组型要求两周期互不整除。`grouping_iff` 在同相条件下将分组型对应到两层起点集合互不包含。`clash` 在有限时间窗核对两个不同声部的全部起音，每层至少出现两次，遗漏和额外起音都会改变结果。

**来源与条件。** Harald Krebs，*Fantasy Pieces*（1999），[第 2 章，22–62 页](https://academic.oup.com/book/8293/chapter/153906464)，区分同构层错位和不相容分组。此处采用同时出现、由起音直接标示并共享正时值单位的等距层。相邻时段之间的间接冲突及由力度、动机暗示的节拍层需要另给分层方法。
