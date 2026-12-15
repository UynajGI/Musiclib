# Meter 模块与拍号来源

本页按 `Musiclib.Meter.*` 模块记录拍号、拍组、起音分析、切分和节拍不协和 API，并保留音乐理论和谱例定位。分层总览见[Math 模块索引](../README.md#循环节奏拍号与层)，事件/延音基础见[Core API](../../Core/README.md)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Meter/Grid` | `Signature`、`Plan`：拍号分组、拍位等级、小节定位 | `Core.Time` | `Math.Meter.Grid` |
| `Meter/Grouping` | `BeatGroups`：复合拍分组及分组时间位置 | `Meter.Grid` | `Math.Meter.Grouping` |
| `Meter/Subdivision` | 网格的共同细分和有理时值关系 | `Meter.Grid` | `Math.Meter.Subdivision` |
| `Meter/Layers` | `Track`、`coincidence`：不同周期网格的相位兼容和时间映射 | `Meter.Grid`、`Global.Indian`、`Transformational.TotalSerialism` | `Math.Meter.Layers` |
| `Meter/LayerFamily` | 多层节拍的公共周期与位置条件 | `Meter.Layers` | `Math.Meter.LayerFamily` |
| `Meter/Analysis` | `Plan.splitVoice`、`Plan.syncopations`、`harmonicRhythm`：按小节拆事件、检查跨强拍延音和和声变化 | `Meter.Grid`、Core 的 Score/Event 定义 | `Math.Meter.Analysis` |
| `Meter/Dissonance` | `Layer`、`grouping_iff`、`clash`：位移型/分组型节拍不协和与有限窗起音检查 | `Meter.Analysis` | `Math.Meter.Dissonance` |
| `Meter/Syncopation` | `Accent`：按拍位等级计算延音跨越强拍的切分 | `Core.Ties`、`Meter.Dissonance` | `Math.Meter.Syncopation` |

依赖列仅列源码直接导入的本库模块。各模块的理论定义和外部依据见下文。

逐拍复核时先列[原事件与延音](../../Core/README.md)，再按[节奏与节拍](../README.md#循环节奏拍号与层)计算层、相位和共同周期。一个弱拍起奏的音延续过强拍，强拍有声音而无新起音；把延续误记为重起会改变切分检查。比较演奏时间时另查[变速与摇摆](../README.md#和弦几何声学与演奏)。

3/4 和 6/8 都可占三个四分音符，前者按三拍组织，后者可分作两组各三个八分音符。总时长相等时，重音层和拍位仍需按分组核对。[节拍层的同余条件](../../PLAN4-Chapters30-38.md#30-节拍层拍组与速度)另处理多个周期共用击点的情形。

## 拍号与节拍位置

Gotham、Hamm 与 Shaffer 在 *Open Music Theory* 的 [Simple Meter and Time Signatures](https://viva.pressbooks.pub/openmusictheory/chapter/simple-meter-and-time-signatures/) 中区分拍数、单位时值与拍的二分。[Other Rhythmic Essentials](https://viva.pressbooks.pub/openmusictheory/chapter/other-rhythmic-essentials/) 说明复合拍的三分及延音、附点、休止与力度造成的切分。

`Grid.lean` 用分母的二进制指数和每拍包含的分母单位数表示拍号。`⟨2,[1,1,1]⟩` 表示 3/4，`⟨3,[3,3]⟩` 表示 6/8，`⟨3,[2,2,3]⟩` 表示一种 7/8 分组。

拍位的等级只表示强弱次序。每小节首拍取 4，四拍组的第三拍取 3，其他拍取 2，单拍的二分点及复合拍的内部单位起点取 1，其余取 0。

小节序号从 0 起，时间单位为四分音符。`Plan.Valid` 允许首小节缺前部、尾小节缺后部，中间小节必须完整。`Plan.locate` 返回小节序号和计入弱起前缺失时值的小节内位置。

`bach269` 逐声部采用仓库 [BWV 269 第 0 小节](../../Services/IO/fixtures/bwv269-pickup.musicxml) 的 G4、D4、B3、G2，四音各长 10080 divisions，即一拍。其余例子是为检验边界编写的短谱。

## 复节拍、速度与序列

[Layers.lean](Layers.lean) 复用上述拍号定义，每条声部可有不同的小节长度，所有声部共享正时长的基本格和全曲终点。`Track.fits` 取等长整小节，粗网格的相位和周期均须与细网格相容。`coincidence` 用 Bézout 等式处理双向无限整数时间上的两层相位。正的每拍秒数给出严格递增的分段线性时间映射，最后一段以外按单位斜率延伸。

序列部分沿用 `TotalSerialism` 的独立参数约定，允许各列长度不同并从任意偏移连续分段。`period_iff` 与 `minimum` 要求每列内部没有重复。周期 3 与 4 的两列在 12 处同时复位，6 只让第一列复位。上述参数选择与数学结论分别由谱面判据和一般证明给出。

## 延音、切分与和声节奏

[MusicXML 4.0 的 tie 元素](https://www.w3.org/2021/06/musicxml40/musicxml-reference/elements/tie/) 描述声音延续的起止。`Analysis.lean` 的输入采用一个连续发音对应一个 `Core.Event.note` 的约定。`Plan.splitVoice` 逐小节拆分，片段保留原事件序号和绝对起点。延音线只连接同一事件拆出的音符，休止只拆分。`Plan.syncopations` 每跨过一个更强的位置返回一项，音符在该位置结束或重新发音时不计入。力度、重音记号和休止产生的切分需另给判据。

Harlow 等在 [Harmonic Rhythm](https://iastate.pressbooks.pub/comprehensivemusicianship/chapter/6-4-harmonic-rhythm-tutorial/) 中按和弦持续时值记录和声节奏，合并转位。`harmonicRhythm` 以十二平均律音高类集合刻画垂直音响，合并相同集合，忽略转位和重复音。首末全休止区间省略，中途全休止保留为空集合。未经和声化简的经过音或省略音仍会改变集合。若分析目标是结构和声，输入应采用已经化简的声部。

## 节拍不协和

比较两个等距起音层，先查二者周期是否相同。周期相同而相位错开时查位移型，周期互不整除时查分组型。有限时间窗还要检查每层起音的次数和位置。

Harald Krebs，*Fantasy Pieces*（1999），[第 2 章，22–62 页](https://academic.oup.com/book/8293/chapter/153906464)，区分同构层错位和不相容分组。`Dissonance.lean` 只分析同时出现、由起音直接标示、共享正时值单位的等距层。`Layer` 记录周期和归一化相位。位移型要求周期相同且相位相异。分组型要求周期互不整除，`grouping_iff` 证明同相时恰好对应两层起点集合互不包含。`clash` 在给定时间窗核对两个不同声部的全部起音，每层至少出现两次，额外或遗漏起音均被拒绝。相邻时段的间接不协和、由力度或重复动机暗示的层，以及不同可整除周期之间的错位不在此判据内。
