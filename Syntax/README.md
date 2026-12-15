# Musiclib.Syntax：音乐句法库

[全库理论与证明范围](../THEORY.md) · [总导入入口](../Syntax.lean) · [记谱模型](../Core/README.md) · [数学模型](../Math/README.md) · [语料与原谱](../Services/Corpus/README.md)

`Musiclib.Syntax` 将音乐对象表示为可计算的数据，并针对显式给定的谱面、规则、时间单位、候选域和分析选择定义判定或构造。模块中的定理说明这些定义在 Lean 模型内成立；它们不自动验证未输入的谱本、历史惯例、听觉感受或实际演奏。各主题的文献依据、谱例版本、参数选择与适用范围记在相应的 `Sources.md`。

## 按 namespace 查阅

### 和声与整谱

### 对位与复调

### 旋律与曲式

### 归约与分组

### 历史记谱与各地传统

### 乐器与配器

### 风格与媒体

### 搜索与跨理论比较

下表按工作内容归纳 namespace。每行列出核心数据、判定或生成接口、可核对的定理与示例，以及直接导入路径。路径从项目根目录开始；链接指向对应源码。不同章节可以共享底层类型，但不会因此自动共享规则前提。

| 主题与 namespace | 数据结构 | 判定器、生成器与主要定理 | 示例与导入路径 |
| --- | --- | --- | --- |
| **和声与整谱** `Musiclib.Syntax`、`Musiclib.Syntax.Harmony` | `Functional.Analysis` 表示功能分析树；`Core.Score`、`Frame`、`SpelledPitch` 保留谱面、时值、声部与拼写；和弦标签及配置保留根音、转位、重复、省略。 | [Grammar](Grammar.lean) 的 `recognize_iff` 对接分析树与推导；[Language](Language.lean) 的 `parses_iff` 检查和弦列；[Harmony.Reflection](Harmony/Reflection.lean) 连接符号规则与逐音判据；[EnsembleChecks](EnsembleChecks.lean) 执行整谱规则和违规诊断。和声构造与候选枚举见 [FiniteSynthesis](FiniteSynthesis.lean)。 | `Examples.authentic`、`Examples.wrongSeventh` 对比相同外声部下的内声部七音解决；自然音、半音、转调、数字低音和连续低音见 [Harmony](Harmony/) 下各模块。入口 `import Syntax.Grammar`、`import Syntax.EnsembleChecks` 或具体 `import Syntax.Harmony.*`；逐条来源：[Harmony/Sources.md](Harmony/Sources.md)。 |
| **对位与复调** `Musiclib.Syntax.Counterpoint`、`Musiclib.Syntax.Polyphony` | `RuleSet` 存放硬约束与软罚分；`Voice`、`TimedEvent` 和 `Slice` 保留声部、事件索引与发声区间；卡农、赋格与主题关系保存入口、变换和占用窗口。 | [Alignment](Alignment.lean) 对齐同时发声事件；[SpeciesEvidence](Counterpoint/SpeciesEvidence.lean) 证明 `valid_iff`；[Cambiata](Counterpoint/Cambiata.lean) 与 [CambiataPassage](Counterpoint/CambiataPassage.lean) 检查局部及整段例外；[Free](Polyphony/Free.lean) 判定自由对位；[JointChoice](Polyphony/JointChoice.lean) 枚举合规的共同声部选择；[ArcConsistency](Polyphony/ArcConsistency.lean) 给出局部支持不足以推出全局解的反例。 | 示例包含第三类五音型、声部交换、比例卡农、双重赋格和奇环。入口 `import Syntax.Species`、`import Syntax.Polyphony.Free` 或 `import Syntax.Polyphony.JointChoice`；来源：[Polyphony/Sources.md](Polyphony/Sources.md)。 |
| **旋律与曲式** `Musiclib.Syntax.Phrase`、`Musiclib.Syntax.Form` | `Subject`、`Motive`、`Edit` 轨迹和带原位置的事件序列表达动机；`Idea`、`Subphrase`、`ParsedPhrase`、`Section` 表达分组与形式段落。 | [Transform](Phrase/Transform.lean) 生成移调、倒影、逆行和时值比例变换；[Edit](Phrase/Edit.lean) 枚举插入、删除、替换轨迹，`allMatches_iff` 刻画有预算的窗口匹配；[Correspondence](Phrase/Correspondence.lean) 的 `search_iff` 从保留音筛出变换；[Classical](Phrase/Classical.lean)、[Forms](Phrase/Forms.lean) 与 [Form/Parsing](Form/Parsing.lean) 判定乐句及曲式条件。 | 示例包括 C4–D4 动机的扩大、逆行编辑、加朗图式、平行乐段、二部曲式与奏鸣曲候选。入口 `import Syntax.Phrase.Edit`、`import Syntax.Phrase.Correspondence`、`import Syntax.Form.Parsing`；来源与模型限定：[Phrase/Sources.md](Phrase/Sources.md)。 |
| <a id="归约与分组"></a>**申克归约与 GTTM** `Musiclib.Syntax.Schenker`、`Musiclib.Syntax.Analysis` | 带原事件下标的归约树、基本线和低音、跨度区间、分组与偏好记录。 | [Schenker](Schenker.lean)、[TonalReduction](TonalReduction.lean) 与 [SATB](SATB.lean) 表示旋律、双声部和四部归约；[Analysis.Reduction](Analysis/Reduction.lean)、[Projectivity](Analysis/Projectivity.lean)、[HeadFormation](Analysis/HeadFormation.lean) 判定结构关系；[PreferenceOrder](Analysis/PreferenceOrder.lean) 排序偏好读法，[ConstrainedPreference](Analysis/ConstrainedPreference.lean) 组合显式约束与偏好。主要证据包括原谱回溯、`levels` 筛选和偏好并列保留。 | [BachSATB](BachSATB.lean) 提供带事件位置的巴赫片段；[Analysis.FullScore](Analysis/FullScore.lean) 与 [InterruptedLine](Analysis/InterruptedLine.lean) 给出 BWV 436 和中断线实例。入口 `import Syntax.Schenker`、`import Syntax.Analysis.Reduction` 或 `import Syntax.Analysis.ConstrainedPreference`；来源：[Analysis/Sources.md](Analysis/Sources.md)，GTTM 原文条款另见 [PLAN4-GTTM.md](../PLAN4-GTTM.md)。 |
| **历史记谱与各地传统** `Musiclib.Syntax.Global`、`Musiclib.Syntax.EastAsia`、`Musiclib.Syntax.Traditions` | 依模块分别保存唱名与调式、谱字与版本、调弦和指法、节奏周期、套曲次序、口传分句及合奏声部事件；这些对象不强制折算为十二平均律音级。 | 判定器包括 [Mensural](Global/Mensural.lean) 的有量记谱、[GongcheQin](EastAsia/GongcheQin.lean) 的联合谱字与指法选择、[Versions](EastAsia/Versions.lean) 的异读比较、[Raga](Global/Raga.lean) 与 [Sayr](Global/Sayr.lean) 的有向旋法路径，以及 [Muqam](Traditions/Muqam.lean)、[Pulse](Traditions/Pulse.lean)、[MergedResponse](Traditions/MergedResponse.lean) 的套曲与节奏/合奏检查。`origins_iff`、`alignment_iff` 等定理按各模型给出展开或对齐的充要条件。 | 示例覆盖圣咏、工尺与琴谱、日本/韩国谱本、印度旋法、木卡姆、爪哇合奏、西非节奏及 waiata 歌唱。入口按对象导入 `Syntax.Global.Mensural`、`Syntax.EastAsia.GongcheQin`、`Syntax.Traditions.Muqam` 等具体模块；来源分别见 [EastAsia/Sources.md](EastAsia/Sources.md) 与 [Traditions/Sources.md](Traditions/Sources.md)。 |
| **乐器与配器** `Musiclib.Syntax.Instruments` | `Instrument` 描述记谱音到实音的移调和音域；按时间线保留音符、休止及声部编号；指法、把位、弓位、气量和频带功率由各模块类型分别表示。 | [Transposition](Instruments/Transposition.lean) 与 [DecimalTransposition](Instruments/DecimalTransposition.lean) 转换谱音和实音；[Fingerings](Instruments/Fingerings.lean)、[Keyboard](Instruments/Keyboard.lean)、[Strings](Instruments/Strings.lean)、[Breath](Instruments/Breath.lean) 判定连续演奏可行性；[Allocation](Instruments/Allocation.lean)、[Texture](Instruments/Texture.lean)、[Orchestration](Instruments/Orchestration.lean) 检查席位、织体与给定频带模型。 | 示例包括降 B 单簧管移调、钢琴三音指法分数、吉他指板路径、弦乐换把和气息约束。入口 `import Syntax.Instruments.Transposition` 或 `import Syntax.Instruments.Playing`；来源与参数依据：[Instruments/Sources.md](Instruments/Sources.md)。 |
| **风格与媒体** `Musiclib.Syntax.Styles`、`Musiclib.Syntax` | `StyleProfile` 将整谱属性分成硬条件与加权偏好；风格模块保存和弦进行、节奏型、旋律落点、配器与媒体时间标记。 | [FiniteSynthesis](FiniteSynthesis.lean) 在给定有限候选域中搜索合规项；[Conditional](Conditional.lean) 将硬约束与有限 Gibbs 权重连接；[StyleProfile](StyleProfile.lean) 计算按曲计数的特征比例；[MediaTime](Styles/MediaTime.lean)、[Film](Styles/Film.lean)、[Game](Styles/Game.lean) 对齐媒体时钟、画面或交互事件。 | 示例含爵士导向音和落点、蓝调应答、流行/摇滚重复型、电子节拍以及电影与游戏同步。入口 `import Syntax.StyleProfile` 或 `import Syntax.Styles.MediaTime`；来源：[Styles/Sources.md](Styles/Sources.md)。 |
| **跨理论桥接** `Musiclib.Syntax.Bridges` | 共享事件索引、时间单位、观察映射和有限候选；各理论的原始对象仍由本领域模块定义。 | [Motion](Bridges/Motion.lean) 对齐和弦与声部运动；[Time](Bridges/Time.lean) 比较周期、细分和重复标记；[Readings](Bridges/Readings.lean)、[SharedScore](Bridges/SharedScore.lean) 将推导映射为谱并按同谱合并概率；[Recovery](Bridges/Recovery.lean) 检查给定观察能否恢复属性；[Cycles](Bridges/Cycles.lean) 比较循环音集与音程。 | 示例用两个不同功能树生成同一份表层谱，并说明最概然分析投影后未必是最概然谱。入口 `import Syntax.Bridges.Readings` 或 `import Syntax.Bridges.SharedScore`；条件与证据：[Bridges/Sources.md](Bridges/Sources.md)。 |

## 常用约定与边界

- 音符及事件位置按各对象中的列表索引计数；遇休止是否中断窗口，以具体判定器为准。时间单位通常沿用 `Core.Duration` 的四分音符单位；周期或历史记谱模块可另定义格号与周期，使用前应读模块来源说明。
- 通过定理表示对所列输入和假设的形式化结论。若输入有限候选，搜索与最优性结论仅针对该候选域；若声部、分段、中心或规则集由调用者提供，结论也依赖这些选择。
- 文献、历史原件与录音所能支持的判断范围由领域来源页说明。课程规则、离散模型和自拟谱例的形式化结果不扩展为对其他传统、版本或实际演奏的经验结论。

## 导入

按需导入具体模块可减少依赖面，例如：

```lean
import Syntax.Harmony.Score
import Syntax.Polyphony.Free
import Syntax.Phrase.Edit
import Syntax.Analysis.Reduction
import Syntax.EastAsia.GongcheQin
import Syntax.Instruments.Playing
import Syntax.Styles.MediaTime
import Syntax.Bridges.SharedScore
```

[Syntax.lean](../Syntax.lean) 汇总项目句法库中的常用入口。单独导入模块不等于导入 `Syntax.lean` 的所有依赖；若要在 Lean 工程中使用，应以 `lakefile.toml` 声明的库路径解析 `Syntax.*` 模块。
