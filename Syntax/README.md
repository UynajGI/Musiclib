# 音乐句法与作品分析

[全库理论与证明范围](../THEORY.md) · [导入入口](../Syntax.lean) · [记谱](../Core/README.md) · [数学模型](../Math/README.md) · [语料与原谱](../Services/Corpus/README.md)

`import Syntax` 导入句法库。检查四部终止只需导入 [Syntax.EnsembleChecks](EnsembleChecks.lean)：

```lean
import Syntax.EnsembleChecks
open Musiclib.Syntax.Harmony Musiclib.Syntax.Harmony.Examples

#eval cadenceTask.accepts authentic
#eval cadenceTask.accepts wrongSeventh
#check inner_parts_matter
#check seventh_diagnosis
```

两次判定依次返回 `true`、`false`。`inner_parts_matter` 比较两份谱，`seventh_diagnosis` 定位违规事件。若和声标记未知，可先用 [Language](Language.lean) 枚举功能树，再按给定偏好排序。

## 按命名空间查阅

下表每行给出一个可单独导入的模块。`open` 后的名称相对于 `Musiclib.Syntax`，例如 `open Musiclib.Syntax.Mensural`。

| `import` 后的模块 | 命名空间后缀 | 用途 |
| --- | --- | --- |
| `Syntax.EnsembleChecks` | `Harmony.Examples` | 比较四声部终止与七音解决 |
| `Syntax.Counterpoint.SpeciesEvidence` | `Counterpoint.Species` | 用 `valid_iff` 展开分类对位的条件 |
| `Syntax.Polyphony.JointChoice` | `Polyphony.JointChoice` | 枚举声部的共同选择 |
| `Syntax.Phrase.Edit` | `Phrase.Edit` | 用 `allMatches_iff` 核对编辑预算内的匹配窗口 |
| `Syntax.Form.Parsing` | `Parsing` | 解析曲式段落 |
| `Syntax.Analysis.ConstrainedPreference` | `Analysis.GTTM.ConstrainedPreference` | 按约束和偏好比较分组读法 |
| `Syntax.Global.Mensural` | `Mensural` | 检查有量记谱的时值替换 |
| `Syntax.EastAsia.GongcheQin` | `EastAsia.GongcheQin` | 联合选择谱字与指法 |
| `Syntax.Instruments.Transposition` | `Instruments.Instrument` | 转换记谱音与实音 |
| `Syntax.Styles.MediaTime` | `Styles.Film.MediaTime` | 比较时刻对应的媒体帧 |
| `Syntax.Bridges.SharedScore` | `Bridges.SharedScore` | 汇总生成同谱的多条推导的概率 |

| 查阅目的 | 阅读位置 |
| --- | --- |
| 由原谱核对和弦和声部进行 | [和声与整谱](#和声与整谱) · [对位与复调](#对位与复调) |
| 找回动机、乐段、归约和分析树 | [旋律与曲式](#旋律与曲式) · [归约与分组](#归约与分组) |
| 比较转写、流派、演奏和录音标注 | [历史记谱与各地传统](#历史记谱与各地传统) · [乐器与配器](#乐器与配器) · [风格与媒体](#风格与媒体) |
| 求解或比较不同解释 | [搜索与跨理论比较](#搜索与跨理论比较) |

## 和声与整谱

在[首页例子](../README.md#从一段四部终止开始)中，两份谱的女高音和男低音相同。`inner_parts_matter` 给出整谱判断的差异，`seventh_diagnosis` 将违规定位到女低音的 F4 → G4。要复查，先读[整谱题目](EnsembleChecks.lean)，再按下表找各条规则。

| 问题 | 需要保留的信息 | 模块 |
| --- | --- | --- |
| 一串和弦有哪些功能树？ | [功能树](Functional.lean)记录中心及调性；[整谱语法](Grammar.lean)核对派生和表层。[功能语言](Language.lean)的 `parses_iff` 有指定词汇，详见[理论来源](TheorySources.md)。 | [自然音和声](Harmony/Diatonic.lean) · [扩展](Harmony/Extensions.lean) · [分段](Harmony/Partitions.lean) |
| 同一和弦标签能否支持给定配音？ | 保留原拼写、实际最低音、声部排列、重复与省略；不能只数音级。 | [标签](Harmony/Labels.lean) · [配置](Harmony/Realizations.lean) · [声部写作](Harmony/PartWriting.lean) · [整谱](Harmony/Score.lean) · [判定对应](Harmony/Reflection.lean) |
| 一个和弦怎样进入下一个和弦？ | 指定调性、借用与变音、离调目标、是否回主调及各声部的解决方式。 | [半音和声](Harmony/Chromatic.lean) · [解决](Harmony/Resolutions.lean) · [终止](Harmony/Cadences.lean) · [转调](Harmony/Modulation.lean) · [调区路径](Harmony/Routes.lean) |
| 数字低音和挂留是否相符？ | 按所用底本读取低音、数字、变音和方向。严格挂留还要核对同一原事件是否延续。 | [数字低音](Harmony/FiguredBass.lean) · [连续低音](Harmony/Continuo.lean) · [低音教学](Harmony/Partimento.lean) · [巴赫末句](Harmony/Bach.lean) |

[和声来源](Harmony/Sources.md)列出 BWV 436 第 20 至 24 拍与末句的不同读法。和弦标签、配写实例和实际伴奏转写在记录中分别注明。

[导音减三和弦](Harmony/LeadingToneGrammar.lean)在原来的 I、IV、V 词汇上加入大调原位 vii°。检查树时读 `recognize_iff`，只给和弦列时读 `parses_iff`，关闭许可后用 `closed_generated_iff` 回到原语言。[实际四部配音](Harmony/LeadingToneVoicing.lean)核对根音与导音重复规则的冲突，以及保留原音域时关闭本库重复根音参数的正例；[调区路径](Harmony/TonalPaths.lean)逐区核对副属、共同和弦入口、SATB 和终止确认。

## 对位与复调

[RuleSet](RuleSet.lean) 规定硬规则和软罚分，[Alignment](Alignment.lean) 按原事件对齐声部。核验一处平行五度时，先固定声部顺序和规则集，再看[两套 R003 规则](../Services/Validation/README.md#r003-的两个规则集)。同一段自由节奏乐谱用于五类练习时，还需检验定旋律和每小节时值是否合适。

- **种类对位。** [练习](Species.lean)与[证据](Counterpoint/SpeciesEvidence.lean)分别给出规则及其逻辑刻画。`treatment_iff` 说明弱位不协和的许可条件；[冲突](Counterpoint/Conflicts.lean)和[窗口](Counterpoint/Windows.lean)定位不相容片段。交换声部另查[可逆对位](Counterpoint/Exchange.lean)。
- **同时发声。** [自由对位](Polyphony/Free.lean)、[装饰](Polyphony/Ornaments.lean)和[归约](Polyphony/Reduction.lean)处理音符进入、离开及中间音的作用。[声部窗口](Polyphony/Windows.lean)和[入口](Polyphony/Entries.lean)将局部条件带回总谱。
- **模仿与赋格。** [卡农](Polyphony/Canon.lean)和[比例卡农](Polyphony/ProportionalCanon.lean)分别检查相同时间单位及按比例改变的入口。[赋格答题](Counterpoint/Fugue.lean)区分守音与守调；[主题关系](Polyphony/Thematic.lean)、[双重赋格](Polyphony/DoubleFugue.lean)及[组合](Polyphony/Combination.lean)检查主题共现、插部与复现。
- **共同选谱。** [JointChoice](Polyphony/JointChoice.lean) 对有限候选检查所有声部对和整体约束。[ArcConsistency](Polyphony/ArcConsistency.lean) 的 `odd_cycle` 说明每条边上都有局部支持仍可能找不到共同选择。

[第三类五音音型](Counterpoint/Cambiata.lean)在第二音后跳进三度。`no_treatment` 由此排除旧规则中的经过音与邻音处理。核对教学谱例见[复调来源](Polyphony/Sources.md)，核对完整作品的入口、声部交换和伴奏窗口见[四重奏与赋格](../Services/Corpus/README.md#乐章与赋格)。

[整段第三类](Counterpoint/CambiataPassage.lean)逐处检查五音许可；[第五类时值](Counterpoint/FifthSpeciesDuration.lean)对照准备、同一事件的延续及解决时刻。[双重赋格的两种呈示](Polyphony/JointExposition.lean)分别核对两个主题和答题的起点，两种读法都要等呈示结束后才能结合。

## 旋律与曲式

[无保留编辑](Phrase/NoKeep.lean)单列纯删除与含替换的窗口判据。[相邻花唱组](Phrase/MelismaTone.lean)按音节纤维的首、末音与独立语音高度比较方向。

1. [旋律](Phrase/Melody.lean)保留音高、时长与走向。以[动机](Phrase/Motive.lean)为单位查[变换](Phrase/Transform.lean)、[稳定子](Phrase/Stabilizer.lean)和[比例](Phrase/Proportions.lean)。允许增删替换时，[Edit](Phrase/Edit.lean) 的 `allMatches_iff` 比较窗口、脚本与预算；[Correspondence](Phrase/Correspondence.lean) 的 `search_iff` 使用保留音确定变换候选。
2. 比较结构音和装饰前先指定允许使用的[装饰](Phrase/Ornament.lean)、[扩写](Phrase/Elaboration.lean)与[归约](Phrase/Reduction.lean)。[配词](Phrase/Lyrics.lean)按音节分组，`Tone` 核对组内走向。[图式](Phrase/Schema.lean)另看多声部的拍位与音级。
3. [古典乐句](Phrase/Classical.lean)、[形式功能](Phrase/Functions.lean)、[曲式](Phrase/Forms.lean)和[发展](Phrase/Development.lean)处理局部功能、重复和跨乐章回归；[覆盖](Phrase/Coverage.lean)追溯派生到原谱位置。见[资料与谱例](Phrase/Sources.md)。
4. [奏鸣曲](Form/Sonata.lean)核查副题实际移调。[派生](Form/Derivation.lean)、[段落](Form/Sections.lean)与[轮转](Form/Rotations.lean)保留重叠、调区和中间休止的选择。[解析](Form/Parsing.lean)和[读法](Form/Readings.lean)分别讨论候选枚举和歧义；有循环产生式时，`no_finite_list` 给出有限枚举的边界例。

## 归约与分组

**申克归约。** 从[单旋律](Schenker.lean)和[带原位置的归约](IndexedReduction.lean)开始；[双声部](TonalReduction.lean)还要核对基本线与低音的同时发声。[SATB](SATB.lean) 把四声部结构时刻连到原事件，[巴赫谱例](BachSATB.lean)给出实际下标。查[音区与中断](Analysis/Register.lean)、[层级支撑](Analysis/Hierarchy.lean)、[局部归约](Analysis/LocalReduction.lean)时，分别记录哪些音留下、为何留下、能否从下一层找回原谱。

**BWV 436。** [第 5–6 小节](Analysis/Continuity.lean)有具体删音顺序。[全曲](Analysis/FullScore.lean)的 `levels` 按事件变化、外声部起奏、外声部同时起奏且协和，从 224 格得到 75、60、44 个位置。[另一份分层记录](Analysis/Sources.md#bwv-436-全曲与局部归约)从 75 个事件边界依次选出 64、51 帧。两套筛选条件不同。逐步归约要另列删音理由、声部来源与支撑；末句的两种读法见[原谱复算](../Services/Corpus/reduction.py)。

**中断和休止。** [五帧枚举](Analysis/InterruptedLine.lean)按原位置找出两次起始和属支撑。[声部连续性](Analysis/InterruptionRests.lean)再查原谱事件。同样的五帧结构可以配连续发声，也可以在结构分界处有休止。

**调性音乐生成理论（GTTM）。** 分组、节拍、时间跨度和延长分别有结构条件。通过结构检查后，仍可能有多棵树。[偏好次序](Analysis/PreferenceOrder.lean)对给定线索列逐层保留并列最大项；[硬约束联合筛选](Analysis/ConstrainedPreference.lean)另把显式分组计数、节拍相位和具来源的特殊中心见证放入同一候选域，并比较筛选与排序的次序。

| 分析对象 | 核查方式 | 源码 |
| --- | --- | --- |
| 分组和节拍 | 比较边界、相邻间隔、覆盖和节拍相位。 | [Grouping](Analysis/Grouping.lean) · [GroupContext](Analysis/GroupContext.lean) · [GroupIntervals](Analysis/GroupIntervals.lean) · [节拍](../Math/Meter/Sources.md) |
| 结构树和中心 | 查跨度、投射性、中心来源和允许的特殊合成。`Policy` 指明采用的许可。 | [Reduction](Analysis/Reduction.lean) · [Projectivity](Analysis/Projectivity.lean) · [AugmentedSpan](Analysis/AugmentedSpan.lean) · [HeadFormation](Analysis/HeadFormation.lean) |
| 终止及延长 | 比较终止音对保留、区域归属、候选与角色。 | [CadentialRetention](Analysis/CadentialRetention.lean) · [CadenceFit](Analysis/CadenceFit.lean) · [RegionAttachment](Analysis/RegionAttachment.lean) · [RegionCandidates](Analysis/RegionCandidates.lean) · [ProlongationalRoles](Analysis/ProlongationalRoles.lean) |
| 偏好冲突 | 明列线索、适用域和权重。比较树的层次与偏好排序时保留分歧。 | [Preferences](Analysis/Preferences.lean) · [SpanContext](Analysis/SpanContext.lean) · [SpanPreference](Analysis/SpanPreference.lean) · [PreferenceOrder](Analysis/PreferenceOrder.lean) · [ConstrainedPreference](Analysis/ConstrainedPreference.lean) · [MarkedCues](Analysis/MarkedCues.lean) · [RuleCriteria](Analysis/RuleCriteria.lean) · [Optimal](Analysis/Optimal.lean) · [Comparison](Analysis/Comparison.lean) |

原规则与选定模型的区别见[分析来源](Analysis/Sources.md)和[GTTM 原文对照](../PHASE1.md#gttm)。全曲独立读法的收录情况见[阶段 13](../PHASE1.md#分项证据)。

## 历史记谱与各地传统

一份转写至少要说明谱本、参照音、时间单位和取用的规则。比较实演时还要对齐录音或逐音标注。频率表见[各地律制](../Math/README.md#各地律制)，原件和转写范围见[世界语料](../Services/Corpus/audit/world/README.md)。

| 对读对象 | 先查哪些条件 | 模块 |
| --- | --- | --- |
| 圣咏、六声音阶唱名与有量记谱 | 给定调式、音域、变音和转唱许可。指定时值层级与分割点后，才比较读法的总时值。 | [Chant](Global/Chant.lean) · [Solmization](Global/Solmization.lean) · [Mensural](Global/Mensural.lean) |
| 工尺谱、减字谱与地方音乐 | 同字同读时，全篇能否找到满足音区、调弦与连续动作要求的指法？ | [工尺](EastAsia/Gongche.lean) · [琴谱](EastAsia/Qin.lean) · [借读与指法](EastAsia/Practice.lean) · [整段选择](EastAsia/GongcheQin.lean) · [戏曲](EastAsia/Opera.lean) · [旋律](EastAsia/Melody.lean) |
| 日本与韩国谱本 | 区分段号、谱字、孔序、调弦和装饰。`origins_iff` 追溯展开段落，`alignment_iff` 检查两列谱字能否来自同一孔序。 | [版本](EastAsia/Editions.lean) · [异读](EastAsia/Versions.lean) · [传承](EastAsia/Transmission.lean) · [雅乐](EastAsia/Gagaku.lean) · [尺八](EastAsia/Shakuhachi.lean) · [三味线](EastAsia/Shamisen.lean) · [韩国传统音乐](EastAsia/Gugak.lean) · [散调](EastAsia/Sanjo.lean) |
| 南亚旋法 | 检查上下行、禁边、特征句及收束。舍去方向的音级集合会合并不同路径。 | [Grama](Global/Grama.lean) · [Raga](Global/Raga.lean) · [Alap](Analysis/Alap.lean) |
| 阿拉伯、土耳其与波斯旋法 | 在有向路径上核对枢纽音、音程表和分句；保留各自的终止条件。 | [Sayr](Global/Sayr.lean) · [Modal](Traditions/Modal.lean) · [RoutesWest](Traditions/RoutesWest.lean) · [Turkish](Traditions/Turkish.lean) · [ModalSkeleton](Traditions/ModalSkeleton.lean) · [Persian](Traditions/Persian.lean) · [Segah](Traditions/Segah.lean) |
| 木卡姆套曲 | 分别检查曲名与顺序、诗行、节奏周期、曲长和末音。 | [套曲](Traditions/Muqam.lean) · [节拍](Traditions/MuqamMetre.lean) · [版本转换](Traditions/MuqamTransfer.lean) · [Dastan](Traditions/Dastan.lean) · [名称对照](../PHASE1.md#muqam-names) |
| 合奏与领答 | 分轨记录和合并击点下，哪些许可延迟可以唯一恢复？ | [Pulse](Traditions/Pulse.lean) · [Ensembles](Traditions/Ensembles.lean) · [MergedResponse](Traditions/MergedResponse.lean) · [VoiceCycles](Traditions/VoiceCycles.lean) · [JavaCycle](Traditions/JavaCycle.lean) · [WestAfrica](Traditions/WestAfrica.lean) · [Clave](Traditions/Clave.lean) · [Accompaniment](Traditions/Accompaniment.lean) |
| 歌唱与口传 | 指定音节、起止、分行与重复规则。Davies 谱例的局部对读和整首歌的版本判断分开记录。 | [口传](Traditions/Oral.lean) · [歌唱](Traditions/Singing.lean) · [演奏](Traditions/Performance.lean) · [节律](Traditions/WaiataMetre.lean) · [分界](Traditions/WaiataBreaks.lean) · [收尾](Traditions/WaiataEnding.lean) · [Davies](Traditions/WaiataDavies.lean) · [音节内辅助音](Traditions/OralOrnaments.lean) |

具体版本和乐器配置见[东亚资料](EastAsia/Sources.md)，逐条计量与原文见[旋法、合奏和歌唱资料](Traditions/Sources.md)。

[旋法路径](Traditions/ModalPaths.lean)按段列举 Čahārgāh 和 Rast 的分支。[周期落音](Traditions/PathetCadence.lean)在可奏键集相同的情况下比较各位置的许可。[音节内辅助音](Traditions/OralOrnaments.lean)用 Davies 开头两小节的分组说明怎样保持各音节的实际时间边界。

## 乐器与配器

| 输入 | 核查问题 | 模块 |
| --- | --- | --- |
| 记谱音、移调量和音域 | 整数和小数半音下，实音和记谱音的音域怎样正逆对应？配器分工何时保留起音和延续？ | [Transposition](Instruments/Transposition.lean) · [DecimalTransposition](Instruments/DecimalTransposition.lean) · [Allocation](Instruments/Allocation.lean) · [Texture](Instruments/Texture.lean) |
| 候选指法与前后状态 | 单音可达时，连续演奏还有没有一条合法路径？连续三音如何计算换位分数？ | [Playing](Instruments/Playing.lean) · [Fingerings](Instruments/Fingerings.lean) · [PositionChange](Instruments/PositionChange.lean) · [Paths](Instruments/Paths.lean) · [Keyboard](Instruments/Keyboard.lean) · [Strings](Instruments/Strings.lean) |
| 气量、声区和乐句 | 给定消耗与补气规则，哪些位置允许换气或跨越声区？ | [Air](Instruments/Air.lean) · [Breath](Instruments/Breath.lean) · [Vocal](Instruments/Vocal.lean) · [Expression](Instruments/Expression.lean) |
| 频带功率与听阈 | 给定校准后，逐时刻核对掩蔽余量。只看起点可能遗漏渐强中的冲突。 | [Orchestration](Instruments/Orchestration.lean) · [Ensemble](Instruments/Ensemble.lean) |

手指跨度与奏法的选取依据见[乐器来源](Instruments/Sources.md)，声级、音色和空间模型见[声学与听觉](../Math/README.md#声学与听觉)。

## 风格与媒体

**和声、节奏与编配。** [爵士规则](Jazz.lean)以和弦成员和导向音为输入。[ModernJazz](Styles/ModernJazz.lean) 对读 WJD 的和弦标签，[Changes](Styles/Changes.lean)、[Bebop](Styles/Bebop.lean) 和 [Landing](Styles/Landing.lean) 核对进行、替代和旋律落点。三全音替代保留两个导向音，其余旋律音需重新核查。实际伴奏另查[GuitarSet](../Services/Corpus/README.md#吉他实奏伴奏)。

查[蓝调应答](Styles/Blues.lean)、[音高变化](Styles/Inflections.lean)、[流行歌曲](Styles/Pop.lean)、[摇滚音型](Styles/Rock.lean)时保留各自的句界与循环起点。比较[织体编配](Styles/Arrangements.lean)、[伴奏与重划小节](Styles/Flow.lean)、[重复](Styles/Pattern.lean)、[轮转](Styles/Rotation.lean)、[复节拍](Styles/Polymeter.lean)和[电子音乐](Styles/Electronic.lean)时区分相位、单位拍和实际增益。

**画面同步与解释。** 先把谱面时间换成演奏时间，再读[媒体时钟](Styles/MediaTime.lean)、[画面帧](Styles/Film.lean)、[交互切换](Styles/Game.lean)、[控制记录](Styles/Media.lean)和[动作](Styles/Gesture.lean)。[实播日志](../Services/Media/README.md)记录实际观测的帧和频峰。

故事顺序、音乐时间、指涉和评价另见[叙事](Analysis/Narrative.lean)、[多层时间](Analysis/MusicalTime.lean)、[符号](Analysis/Semiotics.lean)与[解释](Styles/Interpretation.lean)。同一个主题回归可有多套解释。选定作品、惯例和听者标注的证据见[风格与媒体来源](Styles/Sources.md)。

## 搜索与跨理论比较

给定规则集和完备的有限候选域，[FiniteSynthesis](FiniteSynthesis.lean) 能检查合规、最低罚分或无解。[条件分布](Conditional.lean)将权重与最优性联系起来。[StyleProfile](StyleProfile.lean) 区分出现次数和出现过该材料的作品数。计数和概率所用的样本空间见[理论来源](TheorySources.md)。外部求解器产生候选的流程见[作曲服务](../Services/Synthesis/README.md)。

| 比较对象 | 需要核对的共同输入 | 模块 |
| --- | --- | --- |
| 循环音集与音程 | 移调稳定子、差集和音程计数中保留哪些信息。 | [Cycles](Bridges/Cycles.lean) |
| 和弦、声部与运动 | 各项条件能否由同一组声部配对见证。 | [Motion](Bridges/Motion.lean) |
| 节拍与反复 | 时间单位、共同起点、周期和保留的标记。 | [Time](Bridges/Time.lean) |
| 读法、原谱与实际观察 | 确定从推导到谱面、从谱面到观察的映射，再按相同观察合并概率。 | [Readings](Bridges/Readings.lean) · [SharedScore](Bridges/SharedScore.lean) · [Recovery](Bridges/Recovery.lean) |

查[同谱比较的条件](Bridges/Sources.md)时，可同步对照[属性恢复判据](../Math/Observation.lean)：两份输入有相同观察而目标属性不同，就排除了仅靠这项观察恢复该属性的可能。
