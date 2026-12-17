# 从记谱音到实音的配器与演奏约束

## 模型条件与证据范围

本页来源对应 `Syntax.Instruments`。输入保留记谱事件、实音半音坐标、乐器参数和演奏方案；音域、指法跨度、换把时间、气量、频带权重与掩蔽阈值均为显式参数，除移调定义外不假定真实乐器的完整物理模型。文献用于移调、指法、织体、声学和演奏术语；Lean 定理只覆盖给定离散或有理参数及自拟短谱，实测演奏、音色、响度感知和个体差异需另有数据。

`Musiclib.Syntax.Instruments` 按原谱编号定位事件。检查一段连续演奏时，先从记谱音求实音，按乐器和音域列出逐音候选，再检查相邻动作能否连成整句。最后用统一校准的频带功率检查掩蔽。逐步判据见[乐器与配器](../README.md#乐器与配器)，实测方向和声级参考见[音频服务](../../Services/Audio/README.md)。

`line` 从 `Syntax.timeline` 取音符，保留原声部编号、含休止的事件编号和半开时间区间。`notes` 按原谱的声部顺序展开 `Core.Score`。

谱时以四分音符为单位，音高沿用 `Core.SpelledPitch.chromatic` 的半音坐标，中央 C 为 60。除 `Instrument` 明确处理移调的场合外，输入均用实音。

各例为自拟短谱，示例中的手指跨度、换把时间、音准容差、力度、气量、换声区及共鸣权重均为演示参数。判断针对给定的乐器、演奏者和执行方案，反例只排除该组条件。

## 配器与织体

[MusicXML 4.0 的 semitones](https://www.w3.org/2021/06/musicxml40/musicxml-reference/data-types/semitones/) 允许有限小数。[DecimalTransposition](DecimalTransposition.lean) 以整数自然音级和有理半音作坐标，把有符号整数除以十的相应次幂；八度改动分别加 7 级和 12 半音。`rangeEquiv` 把书写闭区间与实音闭区间一一对应，`sound_integral` 和 `written_integral` 核对整数移调。该模块只处理移调语义。

- [MusicXML 4.0 的 transpose](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/transpose/) 把移调定义为从记谱音得到实音所加的音程。`Ensemble.lean` 中的 `Instrument.sound` 按 `Core.Interval` 同时移动字母级数和半音数。`Instrument.range_iff` 给出实音音域与谱面音域的等价判据。例中降 B 单簧管记谱 C4 发 B♭3。维也纳交响乐音源库 [Clarinet in B♭](https://www.vsl.co.at/academy/woodwinds/clarinet) 的 Notation、Range 和 Sound production 各节列出向下大二度移调、实音 D3 至 B♭6 及音区划分。例中采用收窄的实音区间 50–82。
- Sandell（1995）研究同时发声的乐器组合与频谱因素对融合感的影响，见 [Music Perception](https://doi.org/10.2307/40285694)。`Part.power` 按实音和频带给定非负整数权重，`mix` 按线性增益相加。`Balanced` 在所有声部每次起音时检查正在发声的主声部在指定频带领先的最小差值。它假定音内权重恒定，未拟合感知响度、相位或掩蔽阈值。
- Brady 与 Hamm 的 [Texture](https://viva.pressbooks.pub/openmusictheory/chapter/texture/) 讨论主调音乐的节奏协调和复调音乐的声部独立性。`Texture.Homorhythmic` 要求两声部音符的起止逐一对应。`Accompanied` 检查旋律变化、伴奏覆盖和频带平衡。`Polyphonic` 选取两声部均有音高变化、且各自在对方的长音中另起一音的情形。这些局部特征可同时出现。`BrokenChord` 检查单声部音级集合恰好覆盖所给和弦，`PedalBass` 要求一个较低长音覆盖变化的上声部。
- [MusicXML 的 tremolo](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/tremolo/) 区分单音、双音及不定量震音。`Texture.Tremolo` 检查已经展开的等时值演奏音符，至少四次发音。两指定音相同表示反复单音，`strokes_elapsed` 给出总时值。

[Orchestration.lean](Orchestration.lean) 用实音半音坐标为长笛、短笛、降 B 单簧管、F 调圆号、降 B 小号、小提琴、中提琴、大提琴和低音提琴设置练习音域。奏法术语参照 Samuel Adler 的 *The Study of Orchestration*（第四版，2016）。音域端点、花舌至少一拍、拨弦至多两拍、泛音相对最低音的下限和可选乐器集合由本库设置。`doubles` 在移调后逐音逐时值比较，`tutti` 检查每个席位至少与另一席位同时发声一次。`blend` 只在两带合计非零时给出高频带份额。

`Calibration` 把主声部等级对应到探测功率减去静听阈后再除以掩蔽系数的值，伴奏等级对应带内掩蔽功率。探测功率超过静听阈时，`masking_boundary` 由 `MaskingModel.masked_iff` 推得零余量平衡下仅在等级相等时被掩蔽。`strict_clear` 对至少一个单位的余量排除掩蔽。

## 钢琴与弦乐

键盘指法按两次触键间的音程和手指跨度核对，弦乐器还需给出弦位或把位。若比较移调乐器，先按上节约定换算实音。

[Parncutt 等（1997）原文](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/parncutt_richard/Pdfs/PaSlClRaDe97_FingeringModel.pdf)表 1 与第 352 页 *Position-Change-Count Rule*（规则 4）用于[连续三音计分](../../PHASE1.md#乐句配写与演奏)。取第一音到第三音的有向半音差。落在两端指号的舒适区间内计 0 分。超出时，若中间音由拇指弹奏、音高位于两端之间且跨度超出实用区间，则计 2 分；其余换位计 1 分。这里将“之间”取为严格介于两音之间。按原表，右手指号递减时交换指号并反转音程，同指的所有界值均为零。相邻两音筛选使用 `reach` 的实用区间。

| 右手指号（原文） | 1–2 | 1–3 | 1–4 | 1–5 | 2–3 | 2–4 | 2–5 | 3–4 | 3–5 | 4–5 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| MinComf | −3 | −2 | −1 | 1 | 1 | 1 | 2 | 1 | 1 | 1 |
| MaxComf | 8 | 10 | 12 | 13 | 3 | 5 | 8 | 2 | 5 | 3 |

- Parncutt 等（1997）研究键盘指法的人体工学约束，见 [Music Perception](https://doi.org/10.2307/40285730)。[MusicXML 的 fingering](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/fingering/) 允许长音中途换指。`Keyboard.Finger` 用 0 至 4 对应拇指至小指。`Player.span` 按手和指对指定半音跨度。`holds` 将一次换指拆成两个连续的按键区间，`changeTime` 是换指点两侧需要的最短保留时间。同手同时按键须符合手指自然顺序。模型允许双手跨声部，未计黑白键几何及手掌碰撞。
- Lehtonen 等（2007）的[钢琴延音踏板分析](https://doi.org/10.1121/1.2756172)讨论踏板对音衰减及琴弦共振的影响。`Keyboard.Pedal` 处理一次完整的[延音踏板](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/pedal/)踩下和抬起。松键落在踏板区间内时，模型把发声截止点延至抬起时刻。`resonance` 仅累计踏板打开制音器时其他键对目标键的耦合权重。示例取高八度耦合，忽略半踏、重复击键和衰减包络。
- Radisavljevic 与 Driessen（2004）的 [Path Difference Learning for Guitar Fingering Problem](https://openalex.org/W2401547826) 讨论同一吉他谱面的不同指板位置。`Strings.Guitar` 接受任意弦数和调弦。示例从低至高编为 0–5，用 E2、A2、D3、G3、B3、E4，品号 0 为空弦。`reach` 指定手指相对把位可及的品距，`travel` 给出把位变化所需谱时。所有重叠音共用把位，空弦可不占手指，示例未纳入横按、推弦与滑音。
- 维也纳交响乐音源库 [Violin](https://www.vsl.co.at/academy/strings/violin) 的 Change of string and change of position、Bowing 和 Double stops 各节说明把位、弓向及相邻弦双音。`Strings.Bowed` 把空弦音、按音偏移、把位和音准容差都换算为音分。弓位沿弓毛离散计量，`minStroke` 和 `maxStroke` 可随音符改变。相接音要求弓位连续，休止允许重新放弓。双音限于同时起止、相邻两弦、同一弓程，各音及其音程分别检验误差。`interval_error` 证明两音误差上界相加给出音程误差上界，示例另设更严格的音程容差。

## 管乐、人声与乐句

一个休止提供的时间、乐句允许的换气位置和演奏者可用气量分别影响结果。声部中的休止仍占用原事件编号。

- Bouhuys（1964）的[管乐演奏者肺容量与呼吸模式研究](https://doi.org/10.1152/jappl.1964.19.5.967)比较不同乐器和演奏者。[MusicXML 的 breath-mark](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/breath-mark/) 标记换气位置。`Breath.run` 从满气开始，每音按单位谱时耗气量乘音长扣除气量。指定补气时，前音结束至本音开始的间隔必须达到 `inhale`，随后气量恢复到 `capacity`。`Wind` 按选定音区检查实音范围、力度和耗气率。示例仅选两个音区，未列出单簧管的全部音区。
- [Miller 等（1994）](https://doi.org/10.1159/000266309)讨论西方歌剧男声的换声区。`Breath.Singing` 接受歌者分别设定的高低声区和换声区，连续换声时至少有一个相邻音处于换声区。Hayes（2009）的 [Textsetting as constraint conflict](https://doi.org/10.1075/lfab.2.02hay) 讨论歌词与节奏的约束。`Prosody` 采用一音一音节，同一词内的重读音节须有较高的节拍权重与演唱重音之和。词界、词重音和拍点权重由输入给定。
- Cancino-Chacón 等（2018）的[演奏表现计算模型综述](https://doi.org/10.3389/fdigh.2018.00025)涉及速度、时值、力度、音准和运音。`Expression.play` 使用 `Math.Performance.VectorField` 中的 `perform` 逐声部累计时间。`shape` 先变换两端谱时，再平移起音、添加力度重音、用 `exp(logGate)` 缩放时长，并按实际起音计算线性渐强。`Phrased` 在演奏后的时间轴上检查所选乐句边界。`inhale` 要与变换后时间采用相同单位。示例中第二音起音为 9/4，第一音从一拍延至两拍后，原定的一拍换气时间缩至 1/4 拍。
