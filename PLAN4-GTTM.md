# GTTM 归约规则与候选筛选（36.2）

本附录保存第四版任务 36.2 的 GTTM 规则编号、采用许可、偏好次序和原文定位。按[第四版索引](PLAN4-Index.md#时间与句法)查同组任务，按[归约与分组手册](Syntax/README.md#归约与分组)查当前定义，再从[BWV 436 记录](Syntax/Analysis/Sources.md#bwv-436-全曲与局部归约)回到事件。独立读法记录见[阶段 12–22 的分项证据](PLAN3.md#分项证据)。

[30–38 原著对照](PLAN4-Chapters30-38.md) · [第四版来源总表](PLAN4-Sources.md) · [理论范围](THEORY.md)

同一组和弦中，良构规则限定哪些事件能作中心，偏好规则比较合格读法。先查[规则编号](#四类规则的编号与条件)和[版本与页码](#版本与页码)，再查[筛选次序](#时间跨度偏好的次序)。

| 比较问题 | 声明与适用范围 |
| --- | --- |
| 稳定度和终止标记何时选出相同读法？ | [SpanPreference](Syntax/Analysis/SpanPreference.lean) 的 `order_iff` 以非空候选列为前提，比较 TSRPR 6、7 的两种次序。 |
| 如何比较多条线索？ | [阶段 54](PLAN6.md#验收记录)的 [PreferenceOrder](Syntax/Analysis/PreferenceOrder.lean) 用 `select_eq_lex` 将任意有限次序的逐层筛选化为字典序取最大，保留并列项。 |
| 能否先按偏好取最大，再检查硬约束？ | [ConstrainedPreference](Syntax/Analysis/ConstrainedPreference.lean) 的 `commute_iff` 要求可行域为空，或可行域中至少有一个全局最优项。 |

[第 36 阶段](PLAN4-Chapters30-38.md#36-申克分析与生成理论)的公开教学页可定位 **TSRWFR 3b 融合、3c 变换、3d 保留终止、4 两事件终止的直接从属关系，以及 PRPR 6 的四项或五项结构偏好**。下列编号按教学页记录。1983 年原书与 MIT Press 电子版的逐字校勘仍缺原页。名称空间为 `Musiclib.Syntax.Analysis.GTTM`。

### 从规则到声明

[LocalReduction](Syntax/Analysis/LocalReduction.lean) 依据第 III、IV 节分别检验直接从属边和最高两层筛选。`Retention.checkDirect_iff` 检验全部给定终止标注，`different_rules` 与 `unconstrained_pair` 区分山川的两音判据。`Interaction.shortlist_iff` 把区域内严格内点按给定层级分组，取最高两个不同层级并保留同级全部候选。`maximal_survives` 给最高层必入选，`tied_levels` 比较以中心次数分级时的并列与排除。

[ProlongationalRoles](Syntax/Analysis/ProlongationalRoles.lean) 按教学页第 IV 节分设四角色、五角色和任选一种的 PRPR 6 读法。`Roles.mem_reachable` 给有限边集上的可达性，`check_iff` 将检查与角色存在条件互推。`preferred_iff` 对同一有终止组的任意有限候选列保留所有满足者，若无人满足则全列保留。`tie` 处理并列。`direct_of_strict` 在沿每条边重要性严格降低时把 6e 的最重要展开收紧到直接子端，`Example.indirect` 给同级反例。第 6c 项的类别与第 6e 项的下属功能由分析者给定。`Example.alternatives` 和 `comparison` 在同一列七个和弦上分离两种读法，详见[蓝图](Blueprint/src/p4roles.tex)。

## 四类规则的编号与条件

按[分册中的转引版本](PLAN4-Chapters30-38.md#36-申克分析与生成理论)列出编号。每组规则内的数字均沿用左栏的前缀。良构条件限定输入，偏好比较候选；两种归约分别取树 `t`、`p`，共享分组 `g` 的表层。各版差异见[分支来源](Syntax/Analysis/Sources.md)与下文。

| 类别与编号 | 条件与比较对象 | 对应定义和证明 |
| --- | --- | --- |
| 分组 GWFR 1–5 | 1 连续；2 全曲成组；3 可含子组；4 相交则嵌套；5 子组穷尽划分。叶块非空，内部只取二分。 | [Group](Syntax/Analysis/Grouping.lean) 的 `contiguous`、`whole`、`split`；[出现位置](Syntax/Analysis/GroupIntervals.lean) 的 `nested`、`partition` 用半开区间区分同内容的不同出现。 |
| GPR 1–4 | 1 避免单音组；2a 休止或连线间隔，2b 起音间隔；3a 音区、3b 力度、3c 奏法、3d 时值的变化；4 比较上下级边界。 | [Group.NoSingleton](Syntax/Analysis/Preferences.lean)；[MarkedCues](Syntax/Analysis/MarkedCues.lean) 的 `count_pos`、`salient_descendant`，2a 的两个条件同时成立只计一次。 |
| GPR 5–7 | 5 兄弟组等长；6 时值序列平行；7 比较两种归约的稳定性。 | `Group.agree` 分别取事件数和时值列，`parallel_symmetric` 由 6 推出 5；[GroupContext](Syntax/Analysis/GroupContext.lean) 的 `grouping_iff` 取至少一项冲突权最小者。 |
| 节拍 MWFR 1–4 | 1 起音在最细拍格；2 上层拍点属于下层；3 二分或三分；4 层内等距。 | [Meter](Syntax/Analysis/Grouping.lean) 以自然数记格号，零相位，`nesting`、`strong_iff`。全段固定步长排除了分段变速。 |
| MPR 1–5 | 1 时值列相同则拍强轮廓相同；2 组首、3 起音、4 重音取强拍；5a–f 分别比较音、力度、连线、奏法、归约音、归约和声的持续时间。 | [MPR1 至 MPR5](Syntax/Analysis/RuleCriteria.lean)、`mpr5a`；5b–e 见 `GroupContext.marked_iff`，5f 的两种读法见[分组与节拍偏好](#分组与节拍偏好)。 |
| MPR 6–10 | 6 低音进入；7 终止末音；8 挂留强于解决；9 与时间跨度归约的冲突最小；10 各层二分。 | `MPR6`、`MPR7` 需要低音进入和终止标记；`suspension_conflict`、`least_conflict`、`binary_stride`。9 只在给定拍格列内比较。 |
| 时间跨度 TSSR 1–2 | 1 保留组；2 按拍格划分，2b 确定常规右界，2c 另取前拍与本拍之间的组界。 | [segments、TimeSpan](Syntax/Analysis/Reduction.lean) 对常规非空片段要求子树；[AugmentedSpan](Syntax/Analysis/AugmentedSpan.lean) 单列增广候选及其检查。 |
| TSRWFR 1–4 | 1 每跨度有中心；2 末端取段内事件；3a 普通继承，3b 融合，3c 变换，3d 保留终止；4 两事件终止的直接从属。 | `segment_head`、`inherited_head`；[形成许可](Syntax/Analysis/HeadFormation.lean) 与[直接边](Syntax/Analysis/LocalReduction.lean) 分开检查。山川表 2.5 的 4 另按双叶取末音。 |
| TSRPR 1–5 | 1 强拍中心；2a 协和、2b 接近局部主音；3a 旋律最高、3b 低音最低；4 平行跨度的中心位置一致；5 主支拍强不低于次支。 | `PrefersMeter`；[SpanContext](Syntax/Analysis/SpanContext.lean) 的 `common_iff`；`TSRPR3a`、`TSRPR3b`、`TSRPR4`、`metrical_stability`。两项和声评分外给。 |
| TSRPR 6–9 | 6 延长稳定；7 终止偏好；8 较大组的结构开端；9 全曲结构结尾优先于开端。 | [SpanPreference](Syntax/Analysis/SpanPreference.lean) 的 `six_iff`、`seven_iff`、`order_iff`；[RegionCandidates](Syntax/Analysis/RegionCandidates.lean) 的 `beginning_iff` 与 `SpanContext.nine_iff`。6b 和声进行另用 `TSRPR6b`。 |
| 延长 PRWFR 1–4 | 1 根中心；2 直接连接分强延长、弱延长、进行；3 连通；4 分支内部事件的依附限制。 | [branches](Syntax/Analysis/Reduction.lean) 的父端在前；`head_and_children`、`connection`、`connected` 和[投射性](Syntax/Analysis/Projectivity.lean)。 |
| PRPR 1–5 | 1 时间跨度重要性；2 同跨度；3.1–3.4 分支型、共同音、旋律与和声关系；4 父端稳定；5 平行归约。 | `PrefersSpan`、`prefersSpan_paths`；`RegionCandidates.checkTree_iff` 检查全部并列最高内点；`Whitehorne.PRPR3`、`stable_local`、`parallel_positions`。 |
| PRPR 6 与交互原则 | 6a–e 取四或五个结构角色。交互原则另检验区域内最高两层。 | [Roles.check_iff](Syntax/Analysis/ProlongationalRoles.lean)、`Interaction.shortlist_iff`；`Interaction.all_weights` 另判所有正整数权重下的共同最优。 |

`four_layers_iff` 把四层良构化为 `Matches`、`TimeSpan` 和 `p.surface = g.events`。这里 `Matches` 已要求两声部共享正时间单位、各事件正时长、起音严格递增且投影还原两声部。`joint_stability` 再把两项偏好化为拍强比较满分与 `BestHeads (importance t) p`。

只问 `Projective` 时，`projective_of_ordered` 和 `projective_of_weak` 分别处理起音严格递增与非降，后者允许同刻。若要求每次出现都有不同序号，`numbered_projective` 对任意树、任意起始序号按叶序编号。`Example.tied_order` 中四音同刻时投射性成立，按叶序得到 `0,1,2,3`；交换中间两项为 `0,2,1,3` 时失败。

## 版本与页码

Fred Lerdahl、Ray Jackendoff 的 [*A Generative Theory of Tonal Music*](https://doi.org/10.7551/mitpress/12513.001.0001) 初版于 1983 年。[全书著录](https://openalex.org/W4300914774)及下列三个电子版分项标年 1996。这里只核到分项书目和整章页码，未取得原书各条正文。文中更细的原书页码均随转引来源列出。

| MIT Press 分项 | 电子版页码 | 对照事项 |
|---|---|---|
| [第七章 Formalization of Time-Span Reduction](https://doi.org/10.7551/mitpress/12513.003.0009) | [146–178](https://openalex.org/W4248845609) | 时间跨度中心的形成、两事件终止的从属、终止偏好 |
| [第九章 Formalization of Prolongational Reduction](https://doi.org/10.7551/mitpress/12513.003.0011) | [211–249](https://openalex.org/W4242912301) | 延长区域、偏好及交互原则 |
| [Rule Index](https://doi.org/10.7551/mitpress/12513.003.0016) | [345–352](https://openalex.org/W4246896242) | 规则总索引，分条页码待核 |

公开教学资料为 Chromatone 的 [*Generative theory of tonal music*](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L1-L8)。页面标注 2021-11-13，所核文件固定在 2023-07-11 的提交 `e7a14e1`。首段指向英语维基百科并提及 1983 年原书。下文引号内的教学页措辞只归于该页，转录疑点按原样保留。

## PRPR 2 的跨度与从属

[教学页第 148 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L148)写明 “If there is a time-span that contains ei and ek but not ej”，并要求交换两端再检验。分析者给出区域两端和最重要的内点。与 [Whitehorne.local_parent](Syntax/Analysis/RuleCriteria.lean) 固定子树比较父端不同，[RegionAttachment](Syntax/Analysis/RegionAttachment.lean) 在全部子树中寻找见证，把展开解释为内点沿一条或多条边从属于相应端点，排除自身。

`witnesses_iff` 和 `check_iff` 分别判存在和双向约束。`exclusive`、`one_side` 要求时间跨度树表层事件无重复，才可由一侧有见证推出只需检查这一侧。`Example.repeated` 使转位事件重复出现，两个方向都有见证。`preferred_iff` 对任意候选列保留全部满足者，若无满足者保留原列。`Example.phrase_sides` 比较属和弦直接、间接从属末和弦与反向支配。蓝图 `thm:region-attachment`。

[RegionCandidates](Syntax/Analysis/RegionCandidates.lean) 从时间跨度树的表层取区域内点。两端须在表层，内点起音严格介于两端之间。重要性按外给自然数比较，`leaders_iff`、`leaders_nonempty` 选出所有最高分内点，有内点即有解。`checkTree_iff` 对每个并列者检查两个方向的蕴含式，`reading_region` 允许从相配的延长树取同一表层。`preferTrees_iff` 在有人选通过时保留全部通过者，否则保留原列。`Example.tied_region` 中两内点并列，只检验第一个会漏掉第二处违反从属条件的情形。并列时全部检查和按物理起音取严格内点是库内约定。

## PRPR 6 与交互原则

[教学页第 IV 节，第 145–157 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L145-L157)将 PRPR 6 称为 *Normative prolongational structure*。原句开头为 “A cadenced group preferably contains four (five) elements in its prolongational structure”。适用对象为有终止的组，比较该组的延长结构。`preferably` 表示偏好。四项和五项指下表中的结构角色，不能据此规定表层起音数或叶数。

| 教学页分项 | 角色、方向与相对重要性 |
|---|---|
| 6a | 延长结构的开端。 |
| 6b | 延长结构的结尾，由终止的一个成分构成。该项未指明取哪一个成分。 |
| 6c | 教学页将本项括起。开端的最重要直接展开向右分支。原文出现 “a right-branching prolongational” 和 “direct elaboration direct”，具体类别、措辞与选用条件待核。 |
| 6d | 开端的右分支进行，作为开端最重要或次重要的直接展开。页上写作 “(next) most important”。 |
| 6e | 终止第一成分最重要的展开为向左分支的“下属”进行。该项只写展开，未加 6c、6d 的直接性限定。 |

[Clarke（2017）§7.3、§10.6 注 36](https://doi.org/10.30535/mto.23.3.3)以具有结构开端与结构结尾的组解释 *cadenced group*，指向原书第 168–170 页。注 36 将 PRPR 6 的评论定位到第 248 页，所引句讨论时间跨度归约相对表层的抽象程度。[Whitehorne（2019）第 44–47 页](https://doi.org/10.18357/tar101201918926)明示转述 PRPR 1–5，第 47 页略去第六条与交互原则。

[RuleCriteria](Syntax/Analysis/RuleCriteria.lean#L257-L299) 的 `CadencedGroup pattern closes parent` 要求存在非空前缀和长度至少为二的后缀，二者拼成 `parent`，且后缀满足外给的终止型和结束功能。`cadential_head` 还假设 MPR 7、表层属于组的分段、该段满足 `CadencedGroup` 和 `TSRPR9`，由此推出中心起音在最高拍层且不满足 `TSRPR8`。PRPR 6 另需在延长树上识别开端、结尾、终止第一成分及各展开之间的重要性次序。现有 `CadencedGroup` 未记录这些角色。

### 交互原则的量化范围

- [Célestin Deliège（1983）第 170 页](https://doi.org/10.7202/1013901ar)将 PRPR 1 的时间跨度重要性与 PRPR 3 连接到区域某一端点的稳定性并列，分别引原书第 220、224 页。文中把交互讨论定位到第 227–232 页，例 13、14 对照莫扎特 K.331 第 1–4 小节。作者名据论文书目。
- 教学页第 157 行另列 *Interaction principle*。为形成足够稳定的延长连接，候选事件 `eₖ` 必须来自区域 `(eᵢ, eⱼ)` 内时间跨度归约所呈现的 “two most important levels”。这给出必要条件。区域中出现哪些层、同级如何并列、何谓足够稳定及原文有无例外，仍待原页。
- [Interaction.mem_links、all_weights、competing](Syntax/Analysis/RuleCriteria.lean#L626-L679) 取两端点之间严格按起音时刻居中的每个表层事件，分别连向两个端点。对任意候选边，在所有正整数权重下都使加权和最大的充要条件为两项各自达到最大。两项采用[中心出现次数与分支稳定分](Syntax/Analysis/Reduction.lean#L154-L164)。`competing` 在权重 1∶2、2∶1 时选出不同分支，1∶1 时并列。另用 `shortlist_iff` 筛出最高两层，`maximal_survives` 保留所有最高层候选。

## 时间跨度良构规则与特殊归约

[教学页 III，划分规则 2b、2c](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L112-L114)给常规区间的右界及增广区间的左界。[AugmentedSpan](Syntax/Analysis/AugmentedSpan.lean) 对任意同层相邻三拍、任意有限组界表按顺序筛选起音，含左端不含右端。多个组界落在前拍与本拍之间时全部保留。`Segmentation.split` 允许同时起音，`check_iff` 只对非空列要求子树。

[HeadFormation](Syntax/Analysis/HeadFormation.lean) 在任意直接下级列上给出带位置的来源见证，逐项检查原标记与中心。`mem_accepted` 刻画任意有限列的检验结果。`binary_retention` 把二叉保留还原为许可条件。`distinguishable_iff` 证明仅凭输出区分融合与变换当且仅当二者没有共同许可输出。例取第一项低音 C3 与第二项旋律 E5，和把第一项旋律 E4 提高八度得到同一中心。具体许可表与反例见[蓝图](Blueprint/src/p4headformation.tex)。下表缺项指对应原书的直接依据。

[教学页第 III 节，第 112–122 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L112-L122) 把时间跨度良构规则列为 TSRWFR 1–4。第 3 条以原书第 159 页为定位，只列各分项名称及共同前提。

| 教学页编号 | 已核对象和条件 | 现有证明与缺项 |
|---|---|---|
| TSRWFR 1、2 | 每一跨度 `T` 有中心，可为单事件或事件序列 `e₁–e₂`。若 `T` 不再包含下级跨度，中心取其中发生的事件。 | [segment_head](Syntax/Analysis/RuleCriteria.lean#L268-L272) 在 `TimeSpan` 假设下为每一已划分片段给出子树、单中心及其出现位置。双事件表示另见下文。 |
| TSRWFR 3 | 若 `T` 含下级跨度，取其全部直接下级常规或增广跨度 `T₁,…,Tₙ` 和相应中心 `e₁,…,eₙ`。教学页未将 `n` 限为二。 | [segments、TimeSpan](Syntax/Analysis/Reduction.lean#L9-L44) 取常规片段和二叉细分。教学页分段规则 2c 另列增广跨度，组界若在同层前一拍与本拍之间，增广跨度自该组界延至本拍常规跨度的终点。 |
| 3a *ordinary reduction* | 普通归约。[分册的 TSSR、TSRWFR 行](https://github.com/UynajGI/Musiclib/blob/cb44bc4c02c298fdaf4e8bba989ef8af2149fa7b/PLAN4-Chapters30-38.md#L92)据 Kietz 第 113–116 页采用从直接子树继承单中心的情形。 | [inherited_head](Syntax/Analysis/RuleCriteria.lean#L264-L266) 对任意二叉连接证明父中心等于左或右子树中心。 |
| 3b *fusion* | 融合。 | `fusion_sources` 取至少两个不同来源位置。原书输入选择、输出组合和依附关系待核。 |
| 3c *transformation* | 变换。 | `Forms.transformation` 取操作与非空来源列，`Policy.act` 给出允许的变换、作用对象与结果。原书具体限制待核。 |
| 3d *cadential retention* | 保留终止。 | 有两事件合为一个单位的图示依据。选取哪两个事件、何时允许保留、向上继承和与其他归约的取舍待核。 |
| 4 | 若两事件终止直接从属于跨度 `T` 的中心 `e`，末事件直接从属于 `e`，倒数第二事件直接从属于末事件。 | 按[父端在前的边约定](Syntax/Analysis/Reduction.lean#L87-L97)，`Retention.checkDirect_iff` 核对 `e → final` 和 `final → penult`。山川的末音判据另列。 |

[山川峻（2022）第 10 页表 2.5](https://doi.org/10.5281/zenodo.6015095)的第四条依[已有核验记录](Syntax/Analysis/Sources.md#归约规则的判据与来源362)取两音中的末音较重要。[Yamakawa.TSRWFR4、two_leaves](Syntax/Analysis/RuleCriteria.lean#L274-L282) 对树中每一表层长度为二的子树要求选末音，在双叶树上等价于选右。[Example.time_span_choice](Syntax/Analysis/RuleCriteria.lean#L590-L595) 给出满足 `TimeSpan` 且违反该要求的四和弦树。教学页第四条的前提要求两事件已有终止功能且整个终止直接从属于上级中心。两种表述所量化的对象和所需的边均有差异。

### 保留终止与偏好规则的区别

[Marsden（2005）第 412 页](https://doi.org/10.1080/09298210600578295)并列融合、变换和保留终止。[Rizo、Marsden（2016）§4 图 12 前段和图注](https://doi.org/10.1145/2970044.2970046)以两分支之间的连接表示保留终止，图注指向原书图 8.14。[Marsden、Tojo、Hirata（2018）§2 图 1 图示约定第 2 项](https://doi.org/10.1145/3273024.3273037)写明 “two pitch events are paired and treated as one event”。

[教学页第 132–134 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L132-L134) 另列 TSRPR 7 *Cadential retention*，只标第 170 页。[Clarke §7.8](https://doi.org/10.30535/mto.23.3.3)引第 167 页的初步表述，在跨度中心候选中强烈偏好形成终止的事件。§7.4 明示改写第 170 页的条件，要求至少两事件构成终止进行，末事件在跨度末尾或延至末尾，且存在可由该进行充当结构结尾的较大组。TSRPR 9 的比较对象为全曲中心候选中的结构结尾与结构开端，Clarke 引至第 174 页。库内 `TSRPR9` 检验给定树的中心是否恰在表层末位。

[CadentialRetention](Syntax/Analysis/CadentialRetention.lean) 的 `Retention.retain` 取指定二叉分界两侧的中心。`origins` 与 `accounts_for_surface` 对任意左右子树证明两位置严格有序、按位取回原事件，两个中心与两侧从属事件共同保留表层重数。`final_iff` 对普通单中心父树证明末位条件等价于选择右子树且右子树满足末位条件。`single_head_loss` 对任何允许 `(a,c)` 和 `(b,c)` 且 `a ≠ b` 的许可关系，排除仅凭表层与单中心恢复所有满足末位条件的许可对。`Retention.Example.repeated_dominant` 用自拟 V–V–I 举例，采用根音音级 7 到 0 和严格起音先后。3d 的许可由 `Policy.keep` 指定；第四条的两条直接边见 `Retention.Direct`，TSRPR 7 的原书偏好条文待核。

## 分组与节拍偏好

[Miura 等（2010）表 1、2](https://doi.org/10.2197/ipsjjip.18.263)的 GPR 2a、2b、3a–d 在 [MarkedCues](Syntax/Analysis/MarkedCues.lean) 中各计一分。休止与连线间隔任一达到严格局部最大即计 2a，二者同时成立也只计一次。`count_pos` 等价于带标记边界，`count_eq_iff` 给恢复原分数的充要条件。GPR 4 比较直接子组与本组，`salient_descendant` 将上界传递到全部后代。`Examples.salience_change` 给标记使原判定分别失效和成立的两例。等权、允许并列和标记取值为库内选择。

MPR 5f 分两读法。[Dodson 附录 1](https://doi.org/10.30535/mto.8.1.1)列归约和声持续时间，`duration_iff` 对所有有标记的起音对要求时长严格较长者拍强严格较高。[Temperley 图 2](https://doi.org/10.1017/S0261143000008710)列和声变化偏好，`root_pair` 用根音改变和第二音是否在最高层拍点近似。`root_only` 与 `duration_only` 固定起音 3、8 及和声时长 5、2，在四拍格、三拍格分别只通过一种。见[蓝图](Blueprint/src/p4markedcues.tex)。

[教学页第 75 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L75)的 GPR 7 对两种归约使用 “and/or”。[GroupContext](Syntax/Analysis/GroupContext.lean) 固定拍格和起音列，允许同一分组有多种合法的归约树对。以违规分支的叶数平方和度量两类冲突，分别比较时间跨度树中的拍强与延长树中的中心次数。`conflict_iff` 刻画两项严格反向排序，`tie_iff` 刻画两项分别相等。`mem_preferred` 和 `grouping_iff` 取至少一项达到全列最小的读法及其分组。`ExamplePair.strict_extension` 中两项冲突权为 (0,4)、(4,0)、(0,0)、(4,4)，前三项入选；原联合条件仅保留第三项。权重及取极小值属于库内比较方法。

[第 97 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L97)与 [Dodson 附录 1](https://doi.org/10.30535/mto.8.1.1) 分列 MPR 5a–f。`MPR5b` 至 `MPR5e` 依次按力度、连线、奏法及归约音的标记取起点。`marked_iff` 只比较同类有标记的起点，时长较长者要求拍强严格较高。标记缺失与时长为零不同。`marked_longest` 另要求根中心有标记且满足强拍偏好；`incompatible` 排除同一对起点上两个严格反向的时长次序同时合规。谱例及两种拍格的判别见[蓝图](Blueprint/src/p4groupcontext.tex)。

## 时间跨度中心与结构角色

[教学页第 127、133–134 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L127-L134) 对应 [SpanContext](Syntax/Analysis/SpanContext.lean)。TSRPR 2a 与 2b 分别在同一候选列比较内在协和度和与局部主音的亲近度。`common_iff`、`conflict_iff` 区分共同最优和冲突；存在共同最优时，`sum_iff` 才把两项相加的最优集等同于交集。两种评分及主音均外给。

TSRPR 8 要求至少一个较大的组在指定位置连续包含当前跨度，且有候选中心可作该组的结构开端。`eight_iff` 在适用时保留所有中心序号最小的候选，否则保留原列。`eight_endpoint` 另要求存在首位中心。TSRPR 9 只比较给定全曲的结构结尾与结构开端。`nine_iff` 在有结尾候选时淘汰只标开端的候选，保留没有标记或兼有两种角色的读法。`Example.relative_position` 和 `Example.structural_ending` 分别使优选中心不在首位和末位。参见[蓝图](Blueprint/src/p4spancontext.tex)。

[RegionCandidates](Syntax/Analysis/RegionCandidates.lean) 对 TSRPR 8 另按每个候选自身能否充当较大组的结构开端检验。`applies_iff` 说明原触发条件恰为至少一名候选合格。`beginning_iff` 仅在合格者中取序号最小的全部读法，无合格者保留原列；`all_eligible` 证明全体合格时两种算法一致。`Example.different_beginnings` 中仅属和弦合格，全列取最早者选首和弦，逐候选比较选属和弦。参见[蓝图](Blueprint/src/p4regioncandidates.tex)。

## 时间跨度偏好的次序

例中首、末中心的延长稳定度分别为 4 和 2，只有末中心带终止标记。先比较分数会留下首中心，先选终止则留下末中心。下面分列两条偏好的适用条件与并列结果。

[教学页第 126–134 行](https://github.com/chromatone/chromatone.center/blob/e7a14e12ca0b42ff9573d5892090b6899d824a73/content/theory/composition/generative/index.md?plain=1#L126-L134) 的 TSRPR 6 偏好使延长结构更稳定的中心。[SpanPreference](Syntax/Analysis/SpanPreference.lean) 固定拍格和分组，逐项给出合法时间跨度树与延长树的配对。`six_iff` 保留延长树得分最高的全部读法，`head_iff` 取其中心。配对和自然数评分外给。Clarke §5.4 的第 6b 条另比较和声进行；`Example.harmonic_tie` 给和声评分相同而延长稳定度不同的两棵树。

第 7 条取上引第 167 页的初步表述。`seven_present` 在存在终止中心时只保留这些读法，`seven_absent` 在没有终止中心时保留全列。另按 Clarke §7.4 的改写，`marked_iff` 要求与中心关联的某一片段含同声部起音严格递增的至少两个音，音级列符合指定进行，末音在终点前起音、延续至终点或更晚，且末音位置有较大组结束标记。`Example.duration_boundary` 中末音从时刻 3 延续到 5；将终点改为 6 或移除标记都会改变筛选结果。

`six_nonempty`、`seven_nonempty` 分别证明筛后非空与输入非空等价。给定非空候选列，`order_iff` 证明两种先后次序保留相同成员，当且仅当存在共同最优读法；此时 `intersection` 给出两个最优集的交集。空列两种结果均空且无共同最优读法。`Example.conflict` 交换次序改变所选中心，`Example.tied` 另给末中心配一棵得 4 分的树后，两个次序都保留该读法。见[蓝图](Blueprint/src/p4spanpreference.tex)。
