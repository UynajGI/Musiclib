# 第 30 至 38 阶段的来源、规则与证明范围

按 `c543f942400d08c906fe05f2b96c5d042d07fa90` 的[任务](PLAN4.md)、[索引](PLAN4-Index.md)和[来源对照](PLAN4-Sources.md)登记 38 项，供 52.1–3 复核。范围以各条列出的章节、规则、表格和谱例为界。文献年份、版本、原术语及原量词只取仓库已有记录；未录的版本或出版年记为未详。各节标明采用的理论传统，未细分学派时按研究对象归类。段末另列缺少正文的来源与待证问题。

下表“来源”列给原定义、规则或定位。只见书目、摘要、转引时标明层次。“证明”列的全称量词限于所列模型，`A ⇔ B` 分别登记 `A → B` 的必要条件和 `B → A` 的充分条件，例证只及给定输入。除明确引述的命题外，表内数学结论、数值参数与反例均为库内推论或选例。OMT 指 *Open Music Theory*；带源文件名和行号的条目沿用[快照 `a907aa0`](PLAN4-Sources.md#L239)，网页章节另列。

## 30 节拍层、拍组与速度

参见[节拍文献和谱例](Math/Meter/Sources.md)、[首批 30.1](PLAN4-Sources.md#L57)及[细分至速度](PLAN4-Sources.md#L238)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 30.1 | Krebs，*Fantasy Pieces*（1999）第 2 章，22–62 页：节拍不协和的分组与位移。另据 [MATHS 714 第 3 讲定理 2](PLAN4-Sources.md#L17)，同余式各模数至少为 2。 | [LayerFamily](Math/Meter/LayerFamily.lean) 令任意有限族共享整数格，周期为正整数，相位为整数。`joint_iff` 从共同击点推出每对周期的最大公约数整除相位差；反向以最小公倍数逐层合并。给一解 u，`joint_solutions` 得全解 u 加共同周期的整数倍；`first_joint_after` 含起点，`least_cycle` 在有解时取最小正周期。 | `three_layers` 为 9 + 36ℤ；第三相位 0 改为 1 使 6、9 两层失配。允许周期 1、重复层和空族，空族解为 ℤ，周期 1。 |
| 30.2 | OMT `meter.md` 6–19 行及 Gotham、Hamm、Shaffer 的 *Simple Meter and Time Signatures*、*Other Rhythmic Essentials*：三拍二分与二拍三分。数学依据为 Mathlib 4.34.0 `Rat.den_dvd`。 | [Subdivision](Math/Meter/Subdivision.lean) 对任意有限有理位置列，`integral_iff`、`valid_iff`：落格 ⇔ 各既约分母整除格数；`least` 取分母最小公倍数。另有正位置 t 时，`scaled`、`greatest` 以 t 为单位取最少 k 格，最大公步长为 t/k。[Grouping](Math/Meter/Grouping.lean) `uniform`、`same_grid`、`fills`、`replace`、`anacrusis`、`boundary` 比较树的叶时值、正 n 连音填满原段、从负时刻至零的弱起和后小节接收边界。 | 空列每拍最少一格；−1/2、1/3、3/4 需 12 格，2/3、4/3 最大步长 2/3。`six_eighths` 的 2+2+2 与 3+3 起音格相同、强弱不同；`uneven` 涵盖 2+2+3。 |
| 30.3 | OMT `rhythmicValues.md` 24 行、`syncopation.md` 6、10、14–16 行：同高延音与节拍预期错位。MusicXML 4.0 `tie` 记录声音延续起止。Krebs 同章：同构层错位和不相容分组。 | [Syncopation](Math/Meter/Syncopation.lean) `plan_iff`、`exclusive`、`held_scale`、`silent_scale`、`gains_scale`：任意正有理缩放同施于音符和拍格，延音跨严格内点，休止按外定阈值取左闭右开，强度差序列不变。等距层限归一相位；同周期异相为位移，周期互不整除为分组；`hit_scale`、`grouping_scale`、`displacement_scale` 比较同乘正整数前后。 | `tied` 同高两音连奏与在强位置重奏的发声区间相同，跨越判定相反；`rests` 比较休止端点。 |
| 30.4 | Desain、Honing（1993，[时间映射](PLAN4-Sources.md#L136)）：对速度倒数积分。库中直接取每拍秒数，停顿另设跳跃。 | [Tempo](Math/Performance/Tempo.lean) `Pieces.integrable` 对有限拼接、段内有连续延拓而分点任取的函数给可积性。任意闭拍段上可积且有公共正下界，`seconds_regular` 给连续严格递增，`seconds_inverse` 给像上存在且唯一的原像；`seconds_join` 给积分拼接。 | `tempo_change` 核变速；`stopped` 零速率段失单射；`pause_range` 在 a 处正跳 d 后严格递增，像排除 [a,a+d)。 |

## 31 动机、装饰与歌词

参见[动机和演奏版本](Syntax/Phrase/Sources.md)、[词曲约束](Syntax/Instruments/Sources.md)、[Zhang 与 Cross 的比较单位](PLAN4-Sources.md#L138)及[归约对照](PLAN4-Sources.md#L242)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 31.1 | Hutchinson，*Music Theory for the 21st-Century Classroom* 第 11 章，*Motive*、*Melodic Alteration*、*Fragment*：分割、移调、扩大与缩小。 | [Proportions](Syntax/Phrase/Proportions.lean) 对任意非空书写音列，首时值 d、e 均正；`proportional_iff`：唯一书写移调及正伸缩存在 ⇔ 按 e/d 缩放后形状相同。`adjacent_iff_relative` 双向换算相邻与相对首音的音程列。 | `short_intervals` 至多一音时音程列空，`proportion_examples` 取两音同轮廓异音程，`runs_rest` 检查同音和休止隔出的空段。 |
| 31.2 | Hutchinson 同章；Jenkins，*Im Zusammenhang des Zwölftonwegs sprechen*（2016）99–116 页区分精确重复、修改、发展性变奏。下列位置、编辑代价和稳定子为数学模型。 | [Transform](Syntax/Phrase/Transform.lean) `composition`、`inverse` 与 [Correspondence](Syntax/Phrase/Correspondence.lean) `source_follow` 复合逆行、倒影、移调、正伸缩及回查位置。`fixes_iff`：非空列固定 ⇔ 单位倍率候选入选四方向之一且总时值为零或倍率为一。[Edit](Syntax/Phrase/Edit.lean) `mem_bounded`、`allMatches_iff` 对给定变换、任意预算双向核 `Aligned`，保留计零，替换、删除、插入各一；`search_iff` 同时穷尽变换、窗口和轨迹另需源音逐个正时值、预算小于源长。 | `repeated` 从两个相同 C4 删一音有两条对应；`backward_edit` 逆行后替换可回查。`unbounded_rates` 可全删时任意倍率均配空窗。 |
| 31.3 | OMT `embellishingTones.md` 10、16、34、58 行：经过、邻接、倚音、准备音持续后下行解决。Badura-Skoda 的 *The Longer Trill*、*Pralltriller*、*Bach’s Mordent*，Neumann 的 *The Turn*，Harrison 的 *Appoggiaturas: Notation and Interpretation* 提供演奏背景；回音取上、本、下、本，倚音均分或 2:1 为选例。 | [单声部](Syntax/Phrase/Reduction.lean) 三音局部删除严格减长，`terminating`、`normal_form` 给终止和存在，`disjoint_steps` 只对分离步骤交换。[复调](Syntax/Polyphony/Reduction.lean) `contract_sound`、`contract_terminating` 对 `fits` 收缩保总长；两端稳定、删除不改相邻稳定性时 `Drop.invariant`、`unique_normal` 对经过、邻接、倚音、延留给唯一骨干。 | `short_unique` 与 `passing_fork`：C–D–E–F 删 D 到 C–E–F，删 E 到 C–D–F，均不可再删，四音最短。`Example.suspension` 分开持续与重奏，归约只删分析切片。 |
| 31.4 | Hayes，*Textsetting as constraint conflict*（2009）讨论词重音和节奏。Zhang、Cross 第 304 页 *Transition of notes*：I-I、E-E、E-I 比较相邻花唱组的首首、尾尾、尾首。 | [Lyrics](Syntax/Phrase/Lyrics.lean) `exists_iff`：n 音至 m 音节的保序满射存在 ⇔ m ≤ n 且 m=0 时 n=0；`unique_iff`：唯一 ⇔ n=m 或 m=1 且 n 正。衬词占位，另比较同词重音权重；`Tone` 约束同一音节内相邻音。 | `syllabic`、`melisma` 核等长和首尾延长；`tone_conflict` 跨拍延长满足重音却违反指定上行。 |

## 32 功能语法、半音和声与调区

参见[功能语法的分向证明](PLAN4-Sources.md#L69)、[扩展和声](PLAN4-Sources.md#L246)、[和弦、声部与调区](Syntax/Harmony/Sources.md#L44)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 32.1 | Rohrmeier，*Towards a generative syntax of tonal harmony*（2011）§3.2.1 规则 4–10 的 TR、SR、DR，§3.3.2 规则 20、22、23 选 I、IV、V。Lerdahl、Jackendoff（1983）158–159 页 TSRWFR 1、2、3a 为中心归约参照。 | [Functional](Syntax/Functional.lean) 固定大调与密集原位三和弦。[Language](Syntax/Language.lean) 对任意列按推导归纳得词形，反向按首 I 与属块构造树：`predominant_iff` 为非空 IV 串，`dominant_iff` 为非空的 IV* V 块串，`tonic_iff` 要求含 I 且每一极大 IV 串紧接 V。`mem_analyses` 双向核表层及推导，`parses_iff` 联结存在性；枚举全部非空二分和左右中心。 | `analyses_examples`：空列、IV–I 无解；IV–V–I 有解；I–I 两中心。 |
| 32.2 | Rohrmeier 同文 §3.2.2–3、§3.3.1–2，OMT `modalMixture.md` 6 行的同主音借用。另取 Hutchinson 的局部终止分类。 | [Extensions](Syntax/Harmony/Extensions.lean) 依次开放大小调、转位、七和弦、离调属、调式混合。固定调、标签、中心，离调属限相邻目标；`embed` 保旧推导，`old_readings`、`original`、`conservative` 给旧词汇逆向还原，`check_iff` 双向核验。 | `new_readings` 检验各级新增解释和错误目标；擦去调性后 C 小调 i 与大调借用 i 同谱。`plagal` 中 [Chromatic](Syntax/Harmony/Chromatic.lean) 可收 IV–I，功能树要求 IV 准备 V。 |
| 32.3 | OMT `alteredSubdominants.md` 12、26、58、64 行：那不勒斯常用四级低音并重复；德增六常用降六级低音，小调接终止四六保留一、降三级。Huron，*Tone and Voice*（2001）为声部进行听觉背景。 | [PartWriting](Syntax/Harmony/PartWriting.lean) 固定 SATB 音域、间距与解决；N⁶ 重复三音，意增六重复主音，原位属七可省五音重根音，`diminished_fifth` 排除导减七省五音。[Resolutions](Syntax/Harmony/Resolutions.lean) 给定键号、候选、后继及配置，`mem_survivors`、`unique_iff` 双向核筛选与唯一性；`distinguishes` 两异候选仅余其一 ⇔ 可行值不同。 | `resolution_pair` 同键 66、63、60、56 的升 F 上行至 G 或降 G 下行至 F；`other_resolutions` 核那不勒斯与减七。 |
| 32.4 | OMT `Modulation.md` 6、42、44 行：区分主音化与转调，枢纽须两调共有，原离调属改作新属不计枢纽。Rohrmeier §3.2.3 未区分三类局部调性变化。 | [Partitions](Syntax/Harmony/Partitions.lean) 对连续正时值四部谱、给定首末调和大调树，区内离调属接目标后略去该列，边界核共同和弦、等音或直接转换。`local_goal`、`structural_iff` 分开局部目标与正格终止确认。`Path.covers` 从路径得划分，`path_of_cover` 反向构造，`partitions_iff` 合并，`mem_choices` 仅筛给定表。 | `two_plans` 中 C 大调 I 兼 G 大调 IV，或在 C 内用 V7/V–V。限所列两方案，末调条件可给双解、唯一解、无解；`passing_only` 改未确认调区开关。 |

## 33 通奏低音、Partimento 与终止

参见[Fenaroli 原表定位](PLAN4-Sources.md#L18)、[采用的补音表](Syntax/Harmony/Sources.md#L75)、[数字低音及终止](PLAN4-Sources.md#L250)与[加朗风格图式](Syntax/Phrase/Sources.md#L33)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 33.1 | Fenaroli，*Rule of the Octave* 大编制表：四、六、七级上行为 6/5/3、6/3、6/5/3，下行 4/2、6/4/3、6/3。历史背景见 Sanguinetti，*The Art of Partimento*（2012，书评与书目），Sánchez-Kisielewska（2017）本科教学，Kang（2021）比较 Durante 与 Fenaroli。 | [Partimento](Syntax/Harmony/Partimento.lean) 固定大调自然低音和四部配置，下行四级补为 6/4/2、六级取 ♯6/4/3。`only_three_changes` 比表，`table_realizable` 逐级逐向构造；`intersection_iff` 就已通过一表的配置判反向，`common_iff`：存在共同配置 ⇔ 排除四、六、七级。 | C 大调下行低音 A 的升六度为 F♯，`descending_octave` 与 `rejects_missing_sharp` 对照缺升号。 |
| 33.2 | OMT `thoroughbassFigures.md` 29–31、37–39、49–60 行，空记号为 5/3，6 为 6/3；`bassoContinuo.md` 16–21、25–28 行论重复与声部进行。 | [Realizations](Syntax/Harmony/Realizations.lean) 对任意 n 个上声部、有限音域、固定低音及展开数字，`altered_interval` 核变音；`existing_iff`、`mem_columns`、`mem_settings` 双向对应音程覆盖、许省、含低音的重数界、非降声部与跨列约束。`prepared_iff` 对同高，`sustained_iff`、`held_resolution` 另给到四部谱的声部映射，核同一事件持续及解决。 | `impossible_preparation` 低音 C、G、G 配 E4、C5、B4，逐列有解而准备失败；`one_event` 区分持续与重奏。 |
| 33.3 | OMT `cadenceTypes.md` 10、12 行：正格 V(7)–I 低音五至一、完全正格末高音位置、半终止落原位 V。Caplin 回应例 5 的第 18、23 小节：回避及到达主和弦归下一句的读法。 | [Cadences](Syntax/Harmony/Cadences.lean) 固定两列、末调和句界。`full_iff`、`outer_iff`：原位完全正格通过 `Sonata.PAC` 另需前一高音七或二级；反推完整四部还需内声部合规。`closes_iff`、`shared_event`、`next_phrase` 区分到达句末、两句共享事件、已达完全正格而归下一句。 | `soprano_from_five` 高音五到一可过四部检查却不合外声部；`limits` 七音上行可过外声部。`other_endings` 查变格、半终止与阻碍。 |
| 33.4 | 同上和声及数字低音术语。OMT *Galant Schemas* 转述 Gjerdingen，*Music in the Galant Style*（2007）；Gotham，*Galant Schemas – Summary* 的 Meyer 表：上 1、7、4、3，下 1、2、7、1。 | [Labels](Syntax/Harmony/Labels.lean) 对固定版本、调与有限合规表，`agrees_iff`：实际标签可唯一解码 ⇔ 同标签时目标一致。`label_readings` 罗马数字定功能与根音，加转位定低音；`figures_shift` 同移调保数字覆盖，音域另核。[Elaboration](Syntax/Phrase/Elaboration.lean) `fit_move`、`replace_bass`、`passing_bass` 与 `Figured.replace_iff`、`Figured.insert_iff` 仅在原列合规时局部检查新增列和邻边。 | `collisions` 对照 C 大调 I、I⁶、vi⁶、IV⁶₄。Meyer 的 D3 换 D4 合规，换 D5 交叉；插入经过音后须还原阶段数。C3 至 E3 插 D3 配 6/4/3 可行、5/3 失败。 |

## 34 种类对位、模仿与约束

参见[教材版本和冲突诊断](PLAN4-Sources.md#L254)、[自由对位、卡农与赋格](Syntax/Polyphony/Sources.md)和[分项声明](PLAN4-Index.md)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 34.1 第一类 | OMT `speciesIntro.md` 32 行定位 Fux 方法；`firstSpecies.md` 8、16、18、41、45 行：一比一、声部位置、开头、连续完全协和。 | [Species](Syntax/Species.lean) 定旋律每音一小节，五类末小节单片。第一类须协和，起同度类或纯五度类、止同度类。`rhythm_iff` 与 [SpeciesEvidence](Syntax/Counterpoint/SpeciesEvidence.lean) `durations_iff`、`cantus_iff`、`endpoints_iff`、`parallels_iff`、`dissonances_iff`、`valid_iff` 双向核六条硬规则。 | 开头未按上下声部细分；平行只禁同类非静止同向完全协和。`leaps_iff` 是权重一的软项。 |
| 34.1 第二、三类 | OMT `secondSpecies.md` 6、26、40、58、68、70 行，`thirdSpecies.md` 6、28、48–58 行：二比一、四比一与弱位处理。 | `regular_iff`、`bar_iff`、`treatment_iff` 分别核节奏及处理。非末小节等分，首小节可先休一份；第二类取两侧协和、弱位新起、同向级进，第三类还许级进后返回。 | `Example.divisions` 比较两类许可；第三类未取连续不协和、双邻音和 *nota cambiata*。 |
| 34.1 第四类 | OMT `fourthSpecies.md` 6、10、14–16、38、44、52 行：首休、错半小节、弱拍准备、强拍挂留及下行解决。 | `tied_iff`、`final_iff` 核首、倒数第二与末小节例外；准备与挂留须同一事件，新定旋律音持续至解决。[Windows](Syntax/Counterpoint/Windows.lean) `same_event` 和 [Conflicts](Syntax/Counterpoint/Conflicts.lean) `least_width`、`shortest_spec` 在所有原诊断中最小化两声部证据闭区间长度和。 | C4、G4、C4 上的 C5 持续或重奏见 `suspension`、`shortest_conflict`；未普遍容许临时改用第二类。 |
| 34.1 第五类 | Herremans、Sörensen（2013）表 1 第 4–8 行与第 6435 页表 A.8 第 1–3 行分开可行条件与评分，按时值限制处理。 | `florid_iff` 限四等分起点的混合节奏；`Allowed` 取经过、邻接、挂留的并；`Conflict.diagnostics` 保留软硬诊断顺序。 | 八分音符及其余模板超出已核子集。 |
| 34.2 | 采用 OMT *Introduction to Species Counterpoint* 与 *Embellishing Tones* 的声部地位、平行和弱位经过背景，交换规则沿用库内 `Fugue.swap`。 | [Exchange](Syntax/Counterpoint/Exchange.lean) `standard`、`complementary`、`crosses`、`twice` 对八度、大十度、纯十二度及整数半音跨度比较交换前后音程。`treated_perform`、`parallel_perform`、`all_stages_iff` 逐前缀双向核音域、交叉、不协和处理与同向平行。 | `intermediate_crossing` 首尾合规仍可中途交叉；`three_octaves` 三个 C 两两合规，缺完整三和弦。 |
| 34.3 | 明尼苏达大学教材 *Composing Canons*：严格模仿；正比例、非等距入口和循环闭合为扩展。 | [Thematic](Syntax/Polyphony/Thematic.lean) `Canon.common_iff` 在 `Valid` 下，先行部和 n 个追随部公共时长为正 ⇔ n 倍延迟小于主题时长。[ProportionalCanon](Syntax/Polyphony/ProportionalCanon.lean) `proportional_iff`：非空有限入口逐个匹配、正比例时，公共重叠 ⇔ 每个起点早于每个终点。`reverse_twice` 复原，`invert_twice` 移调两轴差的两倍。 | `written_cycle`、`class_cycle` 在首时值正时皆需总倍率一，前者两坐标净移调为零，后者净半音为 12 倍数，见 `octave_return`；`phase_cycle` 另查延迟和为周期倍数。 |
| 34.4 | Goetschius，*The Double-Fugue*，第十五章 §161、165、167 述双主题结合、分别与同时呈示。守调答题选用[本库规则](Syntax/Counterpoint/Fugue.lean)：属音升纯四度，其余升纯五度。 | `tonal_shape` 对任意非空主题：相对书写音程不变 ⇔ 全为属音或全非属音；`real_shape` 统一移调恒保形。[Entries](Syntax/Polyphony/Entries.lean) `mem_placements`、`exposition_entries`、`stretto_iff`、`episode_iff`、`multiple_iff` 逐音比拼写、时值，入口计休止；联合查固定对题、严格重叠、连续移调片段、依次呈示、异声部同步再现和全谱 `Free`。 | `solo_conflict` 各自可选却无法分到不同声部；`episode_reprise` 第 16 拍成立，提前一拍失败。 |
| 34.5 | Freuder（1982）§4 定理 3：多于一顶点的连通图宽度一 ⇔ 树。Cooper、Živný（2017）摘要及弧一致性定义涉及逐邻点支持和保解删除。Mackworth（1977）仅书目。 | [ArcConsistency](Syntax/Polyphony/ArcConsistency.lean) 有限域、二元边严格增秩、每点至多一父。`prune_iff`、`decrease`、`stable` 同步双向删值保解，每次变化严格减候选总数；`complete` 由全解得终域逐个非空，反向按秩扩展。[Windows](Syntax/Polyphony/Windows.lean) `splice` 按前后边界交集拼接；`summary_iff` 以可续接集合是否相同判历史摘要充分性。 | `fifths_path` C–G–D；`odd_cycle` 三个布尔量两两不同，终域非空而无解。`last_pair`、`last_note_fails` 比较保留末二音和末一音。 |

## 35 古典曲式与形式功能

参见[古典乐句与段落](Syntax/Phrase/Sources.md#L48)、[教材、作品表格与五型转述](PLAN4-Sources.md#L262)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 35.1 | Caplin，*Classical Form*；OMT `themeFunctions.md` 12、22、24、36 行，`sentence.md` 6、12、27 行，`period.md` 13、42 行：呈示、继续、终止、乐句型与平行乐段。`hybridThemes.md` 10、27、40、42、48、53、71 行：四种混合型。 | [Classical](Syntax/Phrase/Classical.lean) 取轮廓节奏复现、主音低音、分裂或加密和前弱后强终止。[Functions](Syntax/Phrase/Functions.lean) `first_iff`、`excludes_sentence` 比较前句接继续与旧判据及乐句型；其余取前句接延长终止、复合基本乐思接继续或后句，均选完全正格结尾。[Development](Syntax/Phrase/Development.lean) `revision_chain`、`rewrite_preserves` 固定主音、对齐双声部及独立终止后段，任意次内部正时长扩缩保终止类别。 | `hybrids` 第二型取 I⁶–ii⁶₅–V–I 的低音三四五一，第三、四型取持续主音且无终止。`endpoint` 等长材料移到末尾可将完全正格改为半终止。 |
| 35.2 | Caplin 的 *Small Binary*、*Small Ternary*、*Slow-Movement Forms*、*Rondo Forms*；OMT `smallBinary.md` 8 行、`smallTernary.md` 8、18 行、`thematicFunctionInRondo.md` 6–12 行：主属往返、可选过渡与主调叠部。 | [Derivation](Syntax/Form/Derivation.lean) `coverage_iff`、`repeated_source` 与 [Sections](Syntax/Form/Sections.lean) `Design.check_iff`：给定双声部来源表、段落计划、重叠短于两侧时，派生与带来源和遍次的覆盖互推。二部容各段反复，三部可嵌套，变奏守低音，回旋有主题回归，通作各动机不同。 | `forms`、`nested`、`overlap_and_repeat` 比较嵌套、共列仅奏一次与反复回读。 |
| 35.2 协奏曲 | Chenghong Wang（2019）第 162 页表 I，Torelli Op.8 No.6 第一乐章，ritornello 的 A B A1 C A2 D A3。 | `torelli_bars` 将表内区间换为 19、2、15、11、16、14、16 小节，合计 93。`turns_roles` 证明任意轮次合奏与独奏交替。 | 表只核次序和长度。中间可移调、末段归主调、开头动机音程节奏保持及 C–G–C 例均为库内选取。 |
| 35.3 | Hurwitz-Keefe（2009）书评 251–254 页转述 Hepokoski、Darcy（2006）五型：无展开、第二轮直达主调副题、常规展开再现、回旋、协奏曲。Horton（2021）第一节另论第五型开头合奏转调。OMT `sonataRondo.md` 6、14、15 行。 | [Sonata](Syntax/Form/Sonata.lean) 与 [Rotations](Syntax/Form/Rotations.lean) `secondary_transposition`、`secondary_iff`、`unique_recap` 对非空副题比较相对音程、时值及相对调性位置与唯一书写移调。主部、过渡、中间休止、副题、终止、结束分列；二型排除展开中原样主调主部，五型限主调开头合奏。 | `two_boundaries` 在任一合规类型用重复主部兼过渡开头产生两种划界；`all_five`、`missing_pause` 区分五型接受与零休止拒绝。 |
| 35.4 | 取 35.1 的终止与 35.2 的主题回归，语法和秩界由库内定义。 | [Parsing](Syntax/Form/Parsing.lean) 给每标签有限规则、输入长度 n、秩低于 M，同长子边降秩。`Ranking.decreases`、`mem_parses`、`no_loss` 以 nM 加根秩加一为深度界，枚举入选 ⇔ 存在相应推导，允许空段。[Readings](Syntax/Form/Readings.lean) 固定首段、主音和两声部，`translates_iff`、`boundary_iff`、`common_iff`、`equivalent_iff` 比较保留分界的双向投影。 | `Cycle.no_finite_list` 同长自环不能有限列完。`divergence`、`multiple`：末组主和弦至完全正格与复现首段上声部音程节奏可互相分离，也可有共同多解。 |

## 36 申克分析与生成理论

版本依据：[申克分析](Syntax/Analysis/Sources.md#L108)、[GTTM 转引文献](Syntax/Analysis/Sources.md#L78)、[规则与谱例逐项核对](PLAN4-Sources.md#L268)、[Clarke 引文定位](PLAN4-Sources.md#L339)。Lerdahl、Jackendoff，*A Generative Theory of Tonal Music*（MIT Press，1983）第七、九章及原书索引供定位，规则内容沿用 Hirata、Tojo、Hamanaka 的 ISMIR 2007 教程、Kietz 所录规则及下表分项转引。区分良构与偏好，评分不参与良构定义。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 36.1 | Drabkin，*Heinrich Schenker*（2002）812–843 页；Humal，*The Voice-Leading Matrix as an Archetype of Tonal Counterpoint* 例 6，三、五、八度基本线和低音分解。Marsden（2010）§3.2–3.3、第 273 页表 1：二分与原子展开，可用概念休止、缩短和延迟，中断第二段要求 V 或 V7。 | [Hierarchy](Syntax/Analysis/Hierarchy.lean)、[Continuity](Syntax/Analysis/Continuity.lean) 与 [Register](Syntax/Analysis/Register.lean) 的 `Contract.retained`、`retained`、`support_order`、`origin`、`structural_support` 追溯任意合法收缩链的原号、次序、同帧低音与支撑。`decode_iff`、`fixed` 限拼写能确定八度时唯一恢复音高；单个非低音声部八度往返作耦合，中断限 3–2 接 3–2–1，两次二级配属低音及七级与五或四级内声。 | `transfer_loss`、`two_registers`、`paired`、`interrupted` 分开音高与来源：E4、E3 可有两种保留。未用概念休止。[BWV 436](Syntax/Analysis/Sources.md#L116) 第 5–6 小节 R278 另核外声部原号，错开 G3 与 D4 会破坏重叠支撑。 |
| 36.2 GWFR 1–5 | Hamanaka、Hirata、Tojo 第九章 §9.2 转引原书 345 页：事件连续、全曲成组、可含子组、相交则嵌套、子组穷尽划分。 | [GroupIntervals](Syntax/Analysis/GroupIntervals.lean) `contiguous`、`whole`、`split`、`locate`、`bounds`、`nested`、`partition` 对任意非空二叉分组按出现位置取半开区间，推出嵌套或不交、左右组无遗漏。`four_layers_iff` 分解四层条件。 | `repeated_position` 同内容同起音仍有不同位置；`Matches` 要求严格时序。 |
| 36.2 GPR 1–7 | Deligne（1983）141–183 页转述：避免小组、邻近性、变化、上层突出、对称、平行、归约稳定。Hamanaka §9.2 及 Miura 等（2010）表 1、2 区分 2a 休止或连线、2b 起音间隔、3a–d 音区、力度、奏法、时值。 | [Grouping](Syntax/Analysis/Grouping.lean) `BoundaryCue` 对四音中间休止、起音间隔、音区距离取严格局部最大；3d 左右各自同值、中间异值。`noSingleton_split`、`cueCount_pos`、`salient_descendant`、`parallel_symmetric` 用等权计数、事件数与时值列。`group_preferences` 在 GPR7 取两种稳定性共同成立。 | 2a 仅用自然数截断休止，3b、3c 需附标签，少于四音计零。原转引 GPR7 允许任一或两种稳定。 |
| 36.2 MWFR 1–4 | Fiorin、Delfitto（2024）转列起音落最小层、上层脉冲属于下层、二或三拍一强、层内等距。Rawbone、Jan 的转述区分基本拍及上一级全曲等距、下层相邻强拍间等距。 | `Meter.pulse`、`duple`、`triple`、`nesting` 取自然数刻度、零相位固定层及全段等距；`strong_iff` 最强层命中 ⇔ 步长整除。 | 局部等距但全段变速的拍格不在该版本内。 |
| 36.2 MPR 1–10 | Dodson（2002）§6 附录 1，第 15–16 页、注 89 引原书 347–348 页。1–4 为平行组、组首、起音、重音；5a–f 为音、力度、连线、奏法、归约音、归约和声的持续时间；6–7 低音与终止；8–10 *Suspension*、*Time-Span Interaction*、*Binary Regularity*。5.5 为 Dodson 增补。 | [RuleCriteria](Syntax/Analysis/RuleCriteria.lean) 中 `MPR5` 取输入时长，`MPR5f` 依 Temperley 图 2 用根音改变近似和声改变。`suspension_conflict` 要求挂留强于解决，`least_conflict` 限候选格表最小化冲突权，`binary_stride` 各层二分。`longest_head` 联合长音强拍与 TSRPR1 得最长音之一。 | `duration_conflict` 同两音换拍格改变偏好。挂留、解决皆最强拍与严格强弱要求冲突。 |
| 36.2 TSSR、TSRWFR | Kietz 113–116 页所录 TSSR 1–2、TSRWFR 1、2、3a 取常规跨度、单事件普通归约。山川峻（2022）第 10 页表 2.5 转引東条敏、平田圭二《音楽・数学・言語》（2017）129–167 页：有中心、叶是音符、中心从子树继承、两音取末音。 | [Reduction](Syntax/Analysis/Reduction.lean) `segments` 取组内非空起音段，`TimeSpan` 要求各段出现；`segment_head`、`inherited_head` 给中心位置、继承，`Yamakawa.two_leaves` 另核第四条。 | `time_span_choice` 普通良构未必选末音。未取增广跨度。 |
| 36.2 TSRPR | Hamanaka 等 §§9.5.2.2–6、9.6.2 转引 1、3a/b、4、5、8、9。原书 165 页 5 为 *Metrical Stability*；山川表 2.6 另作强拍与和声不稳定取舍。Clarke（2017）§§5.4、6.3、7.3–4、7.8 及注 24 涉及 1、2、2b、3b、4、5、6b、7–9。 | `PrefersMeter` 每子树选最强拍中心；`metrical_stability` 用叶数代替跨度长度加平方权，满分 ⇔ 每分支主支拍强不低于次支。`joint_stability` 在四层良构上另加两项偏好。 | 2、6b 和声评分外给，3a/b 极值与 8、9 端点由库选。7 在 ālāp 经改写。 |
| 36.2 PRWFR 1–4 | Gallagher（2019）转述原书 214–215 页：唯一中心、直接延长类型、递归连通、分支内部事件的依附限制。 | `head_and_children`、`connection`、`connected` 给原事件重排、强弱延长或进行及至根连通。[Projectivity](Syntax/Analysis/Projectivity.lean) `projective_of_ordered`、`projective_of_weak` 以严格内点核投射性，叶时刻严格递增或仅非降均足够。 | `numbered_projective`、`tied_order` 同时起音按物理时刻无需加序，按出现次数编号时交换编号可失败。 |
| 36.2 PRPR 1–5 | Whitehorne（2019）44–47 页图 7–12 转述重要性、同跨度、稳定连接、稳定父端和平行归约；3.1–3.4 取分支类型、共同音高、旋律距离方向、五度圈距离方向。Deligne 第 170 页及原书 220、224、227–232 页转述 1、3 的冲突，例 13、14 为 K.331 第 1–4 小节。 | [Preferences](Syntax/Analysis/Preferences.lean) 和 `RuleCriteria` 用中心次数、`Branch.stability`、音级交集、半音与五度圈最短距离。`prefersSpan_paths` 比较依赖链，`Whitehorne.stable_local` 要共同最优父端，`parallel_positions` 取同节奏同中心树形。`common_maxima`、`maxima_sum` 有共同最大值时和的最优集为交集。 | `attachment_conflict`、`direction_conflict` 分离各项。`Whitehorne.mem_rooted` 枚举给定表层与中心的树。图 13 限四音、首音为根、忽略展开类型；`Figures.twelve` 得 13 棵树、12 种有向依附，`same_hierarchy` 给同依附异树。 |
| 36.3 | Deligne 上引 PRPR1、3；权重、词典序与极大元为库内推导。 | [Optimal](Syntax/Analysis/Optimal.lean) `feasible_iff` 先筛硬约束；任意非空有限可行集上严格改善无环则 `maximal_exists`。`lex_iff` 两项有理评分逐次最优；`unchanged`、`interval` 保最优集 ⇔ 旧最优仍并列且其余严格落后。 | `threshold`、`tie` 比较 3 与 2+2w，w=1/2 并列；调换优先级或排除首候选会改变选择。 |
| 36.4 投影 | 同一跨度及声部，对照申克带原号归约和 TSRPR1 时间跨度中心。 | [Comparison](Syntax/Analysis/Comparison.lean) `commute_iff` 对幂等 s，s 与 g 交换 ⇔ g 保 s 的纤维关系及不动点集；`projects_iff` 常值中心投影 ⇔ 背景头与映回的树头原号相同。`same_tree` 或 `unique_beat` 的额外条件分别足够。 | `singleton` 单起音必交换；`two_attacks` 重奏 E4 可保留后音而拍格选首音；`two_pitches` E4–F4 可选跨度头却不能同法缩成一音。 |
| 36.4 ālāp | Clarke，MTO 23(3)，2017，Vijay Rajput 演唱 Rāg Yaman，10–12 页 §§5.3–5.10，APR1–3 依次比较可感时长、有 Sa 选 Sa、无 Sa 比功能。例 6 低 Ni 与 Sa 听感等长；§6.2 允许 Ni 依附前后 Sa。第 14 页 §7.4 论旋律终止。 | [Alap](Syntax/Analysis/Alap.lean) 无拍格，取同声部正时长候选。`longest`、`has_sa`、`no_sa` 对各偏好最优集取交；`final_tone` 外给旋律模式及外层终止原号，至少两音，末音位于或延至跨度末端。 | `conflict` 低 Ni、Sa 取 3、1 冲突，3、3 共同选 Sa；`melodic` 的自拟两音与原文 Ga–Re–Sa、低 Ni–低 Dha–Sa 分列。 |

## 37 爵士、蓝调与流行音乐

参见[爵士与流行音乐书目](Syntax/Styles/Sources.md#L11)、[实测区间、表格与谱例](PLAN4-Sources.md#L283)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 37.1 | Lavengood，*Substitutions* 的 *Tritone Substitutions* 例 4。Cecchetti 等（2023）673 页图 1(c)《Satin Doll》ii–V 与降 vi–降 II。Biamonte 仅题录。 | [Jazz](Syntax/Jazz.lean) `tritone_substitution` 对任一根音相差六半音的属七交换三、七音。[ModernJazz](Syntax/Styles/ModernJazz.lean) `tritone_line`、`reharmonize_iff`：两组实际配置均合规、指定扩展均实奏、非空旋律逐音在两集合交内 ⇔ 允许重配。两侧独立任取九、升十一、十三音；只有升十一增加另一根音。`shell_exists`、`sharp_exists` 默认省根、五音，三七音必奏，音高严格递增至多 127，跨度至多 16；默认音阶可行 ⇔ 未请求升十一，增添音级 6 后任意扩展列可配。 | C7 配 52、54、58，G♭7 配 52、58、60。`sharp_line`、`extended_voices` 对照旋律 0、4、6、10 加入 2 失败，以及改为根音或五音必奏的失败。 |
| 37.2 调区 | OMT `appliedChords.md` 20–24 行以调内大小三和弦为主音化目标，`modalMixture.md` 20 行借同主音小调四级 fa–le–do。WJD 固定版第 222 条第 8–13 小节有九个标记。 | [Changes](Syntax/Styles/Changes.lean) `leads_iff`、`play_iff`、`follows_iff`、`preserves` 取十二音级，检查 ii7–V7、连续属七或借用 iv7–V7 接指定大七及接续终点。`period_iff`、`first_return` 任一起点、任一方向大三度循环三步首返。 | `WJD.melid222` 只核 E♭、G、C♭ 两步。`chart` 自行续第三步回 E♭，`borrowed_sixth` 核 iv7 的降六级。 |
| 37.2 落点 | O’Donnell，*Master the Bebop Scale in Jazz Improvisation* 的 *The basic Bebop Scale*、*Getting started* 取拍头和弦音与弱拍趋近；Pinheiro 关于 Charlie Haden 行走低音研究图 16 前比较强拍与连接音。 | [Bebop](Syntax/Styles/Bebop.lean)、[Landing](Syntax/Styles/Landing.lean) 在自然数音高上用 `mem_approaches`、`solo_iff`、`enclosure_iff`、`guide_iff`、`mem_walks` 分别双向核许可。包围两音须分别能接强拍并彼此不超跳进界；导向音七升一、四降三，行走低音取四拍。 | `walk_extreme`、`unreachable`：G7 至 Cmaj7 从 43 到 60 虽满足总位移 17，逐步界 5、5、5、2 迫使中间 48、53、58；58 不合音阶和趋近条件。目标 48 可用 43、45、47、49。 |
| 37.3 蓝调 | Hughes、Lavengood，*Blues Harmony* 的 *12-Bar Blues* 例 1；*Blues Melodies and the Blues Scale* 的 *Phrase and Lyric Structure* 及教学论文转述 Keil：歌词 AAB 可配不同旋律。Cutting，*Microtonal Analysis of “Blue Notes” and the Blues Scale*，Results、表 2、3：15 份演奏共 1101 音，以各自平均主音为零。 | [Blues](Syntax/Styles/Blues.lean) 限每小节一属七、呼句两次完全相同；`answer_iff` 比较答句从呼句结束起能否放下，`bass_unique` 低音型随根音移调。[Inflections](Syntax/Styles/Inflections.lean) `grid_iff`、`inflection_iff` 用 0.1 音分格及八度移位，实测闭区间为 256.8–359.1、562.6–606.3、1006.7–1071.7 音分。 | `asymmetric`：均值 319.1、582.8、1037.9 周围任一公共半径都不能复现实测命中集。容纳 256.8 至少需 62.3，却也纳入 380.0。 |
| 37.3 歌曲 | Hughes、Lavengood，*Verse-Chorus Form*、*Four-Chord Schemas*；OMT `popRockForm-functions.md` 40、42、55、57、70 行：主歌歌词变化、副歌固定、桥段对比。 | [Pop](Syntax/Styles/Pop.lean) 选同曲异词主歌、同曲同词副歌及异旋律桥段。[Rotation](Syntax/Styles/Rotation.lean) `displacement`、`heard_iff`、`labelled_iff`：给定可行旋转 k，另一偏移 d 可行 ⇔ d−k 是和声、重音、歌词边界及所取功能列共同周期；`anchor` 唯一段首固定偏移。 | C–G–Am–F 两遍，重音在 1，歌词边界在 1、5，移四小节只保和声和歌词边界。`three_roles`、`information_loss` 同和声可有三种段落功能。 |
| 37.4 说唱 | Adams（2009）2–3 页第 4、8 段：韵脚位置、重读位置、句法与小节、每拍音节数；提前滞后另属发音。Gran 转述 Ohriner 的韵类编号。 | [Flow](Syntax/Styles/Flow.lean) 外给句法、重音和韵类。`crossing_iff` 相邻同句起音跨节 ⇔ 左开右闭区间含小节线。`positions_scale`、`count_scale`、`carries_scale`、`accompaniment` 给音节、伴奏、周期、相位同时乘任意正整数时的保持量。 | 时刻 3、4、5 首尾押韵，前二同句，小节长 4 跨节，改为 3 则否；单改格长可改变相位。 |
| 37.4 摇滚与金属 | Fender 的 *Standard Tuning*、*How to Play Some Notes on Your Guitar*、*What Is a Power Chord?* 供指型背景；*Compound Meter and Time Signatures*、*Twentieth-Century Rhythmic Techniques*、McCandless，*Metal as a Gradual Process* 第 7 段起供周期背景。 | [Polymeter](Syntax/Styles/Polymeter.lean) 按十六分音符取正周期吉他首击、军鼓击点、人声重音。`returns`、`bar_iff` 复用 30.1，已知共同击点后加小节线可对齐 ⇔ 两周期最大公约数整除相位差；`all_scaled`、`period_scale` 同比细分无额外共同击点。 | `alignment`、`rebar`：吉他周期 12，军鼓 16 相位 4，人声 10 相位 6，三者在 36 模 240 同步；可合零相位 12 格小节，不能合零相位 16 格小节。 |

## 38 十二音、频谱、随机音乐与电子音乐

参见[原书及论文定位](PLAN4-Sources.md#L20)、[行变换与电子音乐](Math/Modern/Sources.md)、[全参数序列](Syntax/TheorySources.md#L23)、[随机声群](Math/Expectation/Sources.md)和[房间响应](Math/Sound/Sources.md)。

| 编号 | 来源、原定义或规则 | 证明、量词与条件 | 边界或反例 |
| --- | --- | --- | --- |
| 38.1 | Lev，*Sums and differences along Hamiltonian cycles*，定理 2 的证明及 RD-path 讨论。选遍历群元素的路径，相邻有向差不计尾至首。 | [AllIntervals](Math/Transformational/AllIntervals.lean) `complete_iff`：任意 n 大于 1，存在遍历循环群且 n−1 个相邻差取遍非零元的列 ⇔ n 偶。必要性由差分和、取负置换、首尾异点得 `last_interval` 末首差 n/2；充分性 `alternating_bijective`、`even_all_intervals` 用 0,1,−1,2,−2,… 前 n 项。 | `complete_twelve` 对接十二音，`alternating_twelve` 给构造，`odd_seven` 排除七阶。 |
| 38.2 序列 | Babbitt，*Some Aspects of Twelve-Tone Composition*（1955，2011 文集 38–47 页），另据 *Milton Babbitt and ‘Total’ Serialism* 的作品史背景。 | [Serialism](Math/Transformational/Serialism.lean) `forms` 取 P、I、R、RI。[Rows](Math/Modern/Rows.lean) `reblock_comp`、`reblock_forms`、`same_block` 对保同块关系的置换按逆像读列，允许整块互换。`marginal` 任意列置换保边缘计数；`marginal_iff` 有限下标、单射列上保全部计数反推双射。`pairing` 两单射列的重排仍逐项配成原对 ⇔ 置换相同。 | `crossed` 保边缘但配对改变；`two_blocks` 四项两块整体反转可行，交换中间两项失败。 |
| 38.2 相位 | Reich，*Music as a Gradual Process*（1968，2004 文集 34–36 页）；Hartenberger，*Clapping Music*（2016）153–167 页：渐进过程和相位偏移。 | `rotationAction`、`returns`、`first` 在正 n 格逐轮移 d 格，首返为 n/gcd(n,d)；`sync`、`first_sync` 同步 ⇔ 轮数为两首返周期最小公倍数的倍数。 | `interlock`：12 格移 2 与 8 格移 1，单独周期 6、8，首个共同回归在第 24 轮。 |
| 38.3 | Chowning，*The Synthesis of Complex Audio Spectra by Means of Frequency Modulation*（1973）526–534 页；Puckette，*The Theory and Technique of Electronic Music*（2007）为合成与采样背景。 | [Spectralism](Math/Acoustics/Spectralism.lean) 选有限阶对称边带频率绝对值、每全音 200 音分等分、半格向上。[Spectral](Math/Modern/Spectral.lean) `partial_order` 基频大于两倍共同误差界时相邻分音保序；正参考频率、正格数下 `merge` 同格 ⇔ 量化相等，`pitch_strict_iff` 有序两频严格保序 ⇔ 不同格。`alias_iff` 复指数采样相同 ⇔ 频差为正采样率的整数倍；`in_band` 限一采样率宽的半开频带时单射。 | `quarter_grid` 0 与 24 音分合并，25 取 50。载频 220、调制 110 Hz，一阶边带在 8000 Hz 采样可辨；220 Hz 采样时 110 和 330 Hz 混叠。 |
| 38.4 曲式 | Norris，*Markov Chains*（1997）为有限状态过程背景。曲段模型用非负、行和至多一的矩阵，缺额为当步终止概率。 | [Chance](Math/Modern/Chance.lean) 对任意步数与起止状态 `reachable` 正概率 ⇔ 有该长度正权路径；`rule_iff` 反推许可路径有正概率需每条许可边正权。`support` 判定存活。`termination`、`total_probability` 每个初态可达缺额行 ⇔ 所有初态存活概率趋零，累计终止概率趋一。 | `refrain_coda` 自返 1/2、入尾声 1/4、直接结束 1/4，恰经零步、一步终止为 1/4、3/8。`unbounded` 单状态几乎必然终止却无统一步数界。 |
| 38.4 声群 | Xenakis，*Formalized Music* 修订版（1992）第 1 章 *Free Stochastic Music*，《Achorripsis》泊松计数例；Last、Penrose，*Lectures on the Poisson Process*（2017）。 | [Xenakis](Math/Expectation/Xenakis.lean) 选半开有理窗只计起音，齐次泊松模型参数为速率乘时长。`correlated`、`independent` 扩到有限个平方可积计数，总方差为各协方差之和；两两独立时为各方差之和。 | `two_clouds` 独立同方差两层得 2v；`duplicate_count` 复制同一非退化计数得 4v。 |
| 38.5 | Puckette 同书、Smith，*Physical Audio Signal Processing* 为背景；Allen、Berkley（1979）*Image method for efficiently simulating small-room acoustics* 以脉冲响应卷积得混响。 | [Tape](Math/Modern/Tape.lean) 整数时轴，`splice_assoc` 中段非负，`rewind` 固定反向轴。`commute_iff` 正整数插零倍率 m 与延迟 d 对所有信号沿用旧延迟交换 ⇔ md=d。`shift_fir`、`stretch_fir`、`stretch_loop` 有限卷积与时移交换，伸缩须同步调整延迟；`causal_fir` 非负抽头延迟充分。`causal`、`linear`、`stable` 正延迟反馈、输入绝对值至多 M、反馈绝对值 r 小于一，输出界 M/(1−r)。 | `old_delay_fails` 延迟 3 再二倍伸缩脉冲到 6，反序沿用 3 到 3。`singular` 零延迟单位反馈无解，`signal_nonlinear` 输入绝对值控制增益时叠加前后为 4、2。 |

## 正文未得与转引范围

以下按[已有核对说明](PLAN4-Sources.md#L7)区分资料状态。“未录”指冻结提交没有给出逐页正文判断。没有原文陈述的项目不补拟原作者量词。

| 编号 | 资料状态与缺项 |
| --- | --- |
| 30–32 | 已定位 Krebs 第 2 章、OMT 各行、Rohrmeier 规则及 Zhang、Cross 第 304 页。MATHS 714 讲义年份、Hutchinson 开放教材固定版次、装饰演奏文献各页与 Hayes 的逐条约束未录。Zhang、Cross 的比较对象保留原首尾组合。 |
| 33 | Sanguinetti（2012）仅有书评与书目。Fenaroli 以所列大编制表为准；Kang 所比较的 Durante 表未按音级逐条录入。Gotham 取具体图式表，Gjerdingen（2007）据 OMT 转述。 |
| 34–35 | Fux 原著未逐页核对，五类按两套所列来源分列。Mackworth（1977）正文未得，Cooper、Živný 限摘要和弧一致性定义。Caplin 限所列章节与回应例。Hepokoski、Darcy（2006）五型据书评转述，Horton 的异例另列。 |
| 36 | 《自由作曲》正文待核。GTTM 按转引文献，Whitehorne 第 47 页省略 PRPR6 与相互作用原则。Deligne 第 170 页无数值裁决公式；Clarke §10.6 注 36 只定位原书第 248 页评论。Marsden 第 412 页列 fusion、transformation、cadential retention，三项编号及良构条件待核；Zaradzki（2025）第 676 页注 15 仅类比 PRPR2。 |
| 37–38 | Biamonte 仅核题录，Gran 转述 Ohriner，Keil 据教学文献转述。WJD 只核指定九个和弦位置，Cutting 只取 Results 和表 2、3。Lev 限定理 2 证明及 RD-path；Norris、Puckette、Smith、Last 与 Penrose 等未录逐章定理对照。其余列出的章节只覆盖所指规则和谱例。 |

## 最小待证陈述与依赖

以下从已记录的范围差异中提取单项问题，按库内问题表述。31.2 是参数穷尽范围，37.3 是样本外核验条件，其余各项需先补原规则或明确两套规则的参数。已证任务及其限定域见上表。

| 编号 | 最小问题 | 所需资料与依赖 |
| --- | --- | --- |
| 31.2 | 全删除预算下，给定任意零保留轨迹，哪些变换参数仍可匹配该窗口？`search_iff` 已覆盖逐音正时值且必有保留音的情形。 | `Aligned` 的保留与替换条件、`unbounded_rates`；不能只取有限倍率样本。 |
| 31.4 | 对两个相邻的非空花唱组，分别判 I-I、E-E、E-I 的音高方向与所给声调比较是否一致。 | 第 304 页的组间比较、`Underlay` 的纤维首尾及独立的语音输入；组内 `Tone` 只核单组。 |
| 33.1 | 对固定音级和方向，列出同一四部配置同时满足 Durante 与 Fenaroli 的条件。 | 先补同调同方向的 Durante 原表、变音与补音约定，再对照 `intersection_iff`。 |
| 34.1 | 对第三类的单个 *nota cambiata* 候选，逐音判许可并比较 `treatment_iff` 的接受集。 | 教材该变体原条款、起音与弱位证据。Fux 版另需先核对应段落。 |
| 35.3 | 对同一第五型入口，分开判固定主调合奏与可转调合奏何时允许该轮转。 | Horton 第一节异例的调区、边界与 [Rotations](Syntax/Form/Rotations.lean) 的主调条件；需先核原著的入口规则。 |
| 36.2 | 分别核定 PRPR6 的比较对象、相互作用原则的适用条件；对每一种特殊归约，判一个父节点与子节点给定时能否合法继承中心。 | 先取原书条文、版本与编号，再分别接 `RuleCriteria`、`TimeSpan`。Whitehorne 省略项及三种特殊归约都不能由普通二叉继承直接补出。 |
| 37.3 | 给定一份额外演奏的主音基准与音高列，哪些采样点落入已录三簇？ | 需该演奏的基准、原始音高及量化约定；`grid_iff` 只判已给区间，样本外分布另需数据。 |
