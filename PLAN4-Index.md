# 第四版理论逐项对照

[计划正文](PLAN4.md)同编号条目给出完整量词、假设、反例要求和验收条件。这里逐项列出采用的对象、现有依据及证明边界。[来源与命题](PLAN4-Sources.md)另列原文版本、条文、对应方向及提交。表内定理名指已写入正式模块的声明，构建和验收状态仍以对应提交的记录为准。只列模型或书目时，该项尚待证明。文献定位与库内推论分列，未标明章节的原著仍待核正文。

## 23–29　音高、代数和声部匹配

| 编号 | 假设与依据 | 声明、范围与待证方向 |
| --- | --- | --- |
| 23.1 | [书写音高](Core/Pitch.lean)，升降量及八度任取整数。Meredith 2006 两坐标需平移原点 | `coordinates` 双射，`unique_between` 唯一移调，`applyTo_comp` 复合，`same_key`、`same_class` 区分键号与模十二。`written_examples` 核对等音及负八度 |
| 23.2 | [逐声部扫描](Syntax/RuleSet.lean)，时值非负有理数，区间左闭右开 | [mem_align、pairs_nodup](Syntax/Alignment.lean) 对所有声部给出正长交集及索引对唯一性。`sweep_examples` 含零时值、空声部、同拍结束和不同结尾 |
| 23.3 | Hudak 等（1996）[§2–4，472–473 页](https://doi.org/10.1017/S0956796800001805)，顺序按前段时长推迟。库内取正时值，忘掉轨号、休止，保留总长、拼写和重数 | [same_sound、Equivalent.combine、two_tracks](Core/Sounding.lean) 对两种解释证明音符多重集相等及组合封闭，连续两音保留轨号时轨数不同 |
| 23.4 | 反复取[有限嵌套](Core/Repeats.lean)，共同段奏两次、一二房各一次。展开后指定[同拼写正时值连音链](Core/Ties.lean)，短倚音从随后主音借时 | `Passage.expand_length`、`Passage.read_position`、`Passage.body_twice` 记录原位及轮次。`Ties.terminating`、`Ties.normal_form`、`Ties.unique_normal` 与 `Ties.sound_preserved` 给逐链合并的唯一正规形及逐时发声不变。`Passage.tied_play` 连接展开与合并，`Ties.reattack` 对照起音与音符多重集。[short_grace_iff、borrowed_boundary](Syntax/Phrase/Ornament.lean) 要求两正份额和为一、前短后长 |
| 24.1 | [五限](Math/Tuning/FiveLimit.lean)，整数素数指数，系数非全零用于核秩 | `steps_image`、`steps_kernel`、`kernel_saturated`、`syntonic_steps` 给像、秩二自由核、饱和性和音差条件。`temperament_kernel` 覆盖有限输入坐标的多生成元推广 |
| 24.2 | [整数音差矩阵](Math/Tuning/Temperament.lean)，列数有限，矩阵乘积另需输入坐标有限 | `matrix_saturation`、`kill_columns`、`quotient_torsion_free_iff`、`change_coordinates` 给饱和化、调律核、商模挠元与整基变换。`doubled_comma`、`rational_span_double` 证明 u 与 2u 有理张成相同，而只取 2u 时 u 在整数商中阶为二 |
| 24.3 | [等分误差](Math/Tuning/Approximation.lean)，周期比大于一、频率比与步数为正，仿射代价权重非负 | `period_step`、`two_closest`、`weight_interval_iff`、`weight_cover` 给半步上界、等距双解及非空有限候选的最优区间覆盖。`optimal_iff`、`energy_optimal` 和 `boundary_weights` 覆盖两权非负且允许同时为零。`errors_glb`、`errors_least_iff`、`fifth_unattained` 取全部正分母，误差下确界为零，恰在某个正整数倍为整数时取到，纯五度取不到 |
| 24.4 | [五度圈](Math/Tuning/Fifths.lean)，以八度为一，十二个五度取相对纯律的带符号偏差 | `closes_iff`、`pythagorean_meantone` 为十一个纯五度或三分之一音差中全音五度补足余量。`spread_optimal` 对任意 m>0 个可调五度给最大绝对误差下界，`four_adjusted` 是自拟取等例。`neidhardt_amounts`、`neidhardt_closes` 取 [Farup 式 (13)](https://doi.org/10.1080/17459737.2013.847978) 的 Neidhardt 一号良律。`drift_free_iff` 要求选定根到各顶点的双向路径 |
| 25.1 | [音阶](Math/Tuning/Scale.lean)。Carey 与 Clampitt（1989）[良构](https://doi.org/10.1525/mts.1989.11.2.02a00030)及[勘误](https://doi.org/10.2307/746152)，Clough 与 Douthett（1991）[最大均匀](https://doi.org/10.2307/843811)，均为书目定位 | [generated_injective](Math/Tuning/FiveLimit.lean) 给截取互异的充要条件。[cyclic_neighbor、dense_even、small_wellFormed、pair_properties、four_six、filled_pair](Math/Tuning/Comparison.lean) 给相邻正步长和至少两音下的最小反例。模 2 全集良构且最大均匀但无 Myhill 性质，模 4 的 {0,1} 良构且有 Myhill 性质但非最大均匀，模 6 的 {0,1,3,4} 最大均匀但非良构。`myhill_iff_coprime` 与 `wellFormed_of_coprime` 适用于至少两音的最大均匀音阶。[wellFormed_of_myhill、noncoprime_myhill](Math/Tuning/Myhill.lean) 对任意至少两音的 Myhill 音阶推出良构，模 4 和模 6 的反例排除原音阶与环境音级数必互素的推论。引理 7.1 的原句仅据 [Harasim 等所取 2020 在线稿](PLAN4-Sources.md) |
| 25.2 | [非空循环音阶](Math/Tuning/Modes.lean)，带主音，按移调分类。有限移位的模数为正 | `transpose_iff`、`gap_iff`、`gap_least`、`mode_count` 给调式数等于循环步长最小正周期 d。`stabilizer_count`、`limited_iff` 给平移稳定子阶 k/d 及有限移位判据，`omitted_example` 取 {0,1,6,7}，有两个调式，稳定子为 {0,6}，与[梅西安七种](Math/Transformational/Messiaen.lean) 异轨。`inversion_distinct` 给区别倒影与移调的主音例 |
| 25.3 | Euclid 传统与 Guido 的《Micrologus》，依版本分开外框、接合、终止与吟诵音 | 待选律比表并证明跨度乘积和内部分割歧义，另查教会调式的重叠许可 |
| 25.4 | 六声音阶唱名及有量记谱，固定谱线、比例、二分三分与减值语境 | 待证全部唱名路径判定、有理拍解释和删去语境的歧义 |
| 26.1 | Mandereau 等 2011，正阶循环群、计数测度、未归一化负指数 [DFT](Math/SetTheory/Fourier.lean) | `dft_correlation`、`homometric_iff`、`correlation_twelve` 双向联系逐差计数和逐频等模。`spectral_tetrachords` 排除移调倒影同轨 |
| 26.2 | 十二音级集取移调、移调倒影、可逆仿射或逐差计数相同的关系。按基数取轨道数值表时群为含 24 个元素的移调倒影群。代表先选含零、最大音级最小者，再按升序列从左或从右比较。给同基数代表表及后置标志时，先主组后附组，组内按六项音程向量递减 | [canonical_iff、classification_complete、classification_count、orbit_examples、affine_not_homometric](Math/SetTheory/Orbits.lean) 给任意双射编号下的规范分类。[unique、equal_iff、same_orbit、complement_iff、five_twenty、six_partners](Math/SetTheory/Orders.lean) 给两种排列、取补及实例。[ways_card、expand_card、fixed_count、burnside、all_sizes](Math/SetTheory/Cardinality.lean) 以完整循环计数。[catalog、classification_card、serial_inj_iff、consecutive、four_note_order、z_pair](Math/SetTheory/Numbering.lean) 连接规范分类与轨道商，刻画无重复连续编号。music21 的 223 行软件表逐行复核记录在来源表 |
| 26.3 | 正阶循环群，补集公式在整数中计算。[六音组合性](Math/SetTheory/HexachordalCombinatoriality.lean) | [correlation_complement、half_complement、distinct_complement、weighted_complement、dft_weighted](Math/SetTheory/Fourier.lean) 给出整数及加权公式，六音集与补集同距而移调倒影异轨 |
| 26.4 | Kakarala [作者稿定理 2](https://arxiv.org/abs/0902.0196)，有限循环群，第一个指示函数的变换处处非零。Keleti 与 Kolountzakis（2006）[书目定位](https://doi.org/10.61091/ojac-104) | [bispectrum、triple_iff_translate、zero_ambiguity、phase_extension_iff](Math/SetTheory/Triple.lean) 给非零谱重构和一般相位延拓判据。`same_triple`、`missing_phases` 中 {0,1,3,4,5,8} 与 {0,3,4,5,7,8} 的非零偶频处谱值均为零，三阶相同但非平移，二者由倒影 I₈ 相连。`third_distinguishes` 用三阶计数区分二阶相同的四音集 |
| 27.1 | Fiore 等 2013，[GIS](Math/Transformational/GIS.lean) 与群同态 | `equivariant_iff`、`based_unique`、`Preserves.comp`、`Preserves.bijective_iff` 给右作用、基点延拓、复合与可逆条件。`left_mul`、`left_iff` 以取逆转换左右作用，`noncommuting` 区分倒影与移调的乘法次序 |
| 27.2 | [K-net](Math/Transformational/KNet.lean)，可逆边标签与指定根到各顶点的双向路径，根输运为单位元 | [Route.sound、Routes.solutions、Routes.solvable、Routes.fundamental](Math/Transformational/Holonomy.lean) 给解集与根处公共不动点集的双射。沿树边的输运满足父子关系时仅需检查非树边。`self_loops` 检验倒影与移调自环 |
| 27.3 | [三和弦](Math/NeoRiemannian/Duality.lean)，给定词汇及固定反射轴 | `dualCentralizers` 针对已有作用。待逐类查闭合、稳定子和共同音，联结 32.1 的终止规则 |
| 27.4 | [Tonnetz](Math/NeoRiemannian/Tonnetz.lean)，整数格、指定生成元和有限群置换 | 待求格投影核、最短词及不变函数维数与轨道数的对应 |
| 28.1 | Tymoczko 书目，[声部进行](Math/Geometry/VoiceLeading.lean)，正有限指数，按声部置换取商 | `minDist_zero` 给零距条件，`distance` 在置换商上定义。其他等价及重复音稳定子待逐项比较 |
| 28.2 | Hall 1935 定理 1，两配置声部数相同，位置保留重音，阈值非负 | [bounded_iff_hall、obstruction_iff、minDist_iff_hall](Math/Geometry/Matching.lean) 处理存在性、阻碍和最大距离。`unison_tritone` 的临界值为 6 |
| 28.3 | [测地线](Math/Geometry/Geodesics.lean)，圆周周期 12，分别取总位移和最大位移 | [max_match_iff、max_lift_iff、sum_lift_iff](Math/Geometry/VoiceLeading.lean) 刻画并列解。`max_geodesic` 给常速路径。`tritone_arcs` 区分 0 至 6 的两条弧。`dyad_optima` 比较 (0,a) 至 (0,a+5)，a=2 时最大位移并列，2<a≤3 时两种最优配对相反 |
| 28.4 | 多和弦路径，固定声部、音域、交叉与增减员代价须分别标明 | `minDist_le` 给单段最优。待证无记忆拼接条件及有跨段约束的失败例 |
| 29.1 | [Bjorklund](Math/Rhythm/Bjorklund.lean)，正周期、击点数在一与周期之间 | `phaseCut_spec` 给旋转，`word_maximallyEven` 给最大均匀性。[maximallyEven_iff_rotation、common_rotation、bjorklund_rotations](Math/Rhythm/ScaleRotation.lean) 刻画任意非空循环音阶与同参数欧几里得节奏的平移关系，含正逆序。[euclidean_periods、boundary_periods、rhythm_eight](Math/Rhythm/MetricalPeriods.lean) 给两种支集最小正周期 n/gcd(n,k) 与稳定子阶 gcd(n,k)，全休止与全击点允许所有平移。文献见 [Morrill 推论 4.2](https://doi.org/10.1017/S0004972722000909) |
| 29.2 | [Vuza](Math/Rhythm/Vuza.lean) 两个子集，任意正阶与自然数覆盖重数 | `tiling_iff_convolution`、`spectral_tiling`、`spectral_cover` 连接唯一表示、零频基数与其余频率乘积。模四见 `tiling_examples` |
| 29.3 | [铺砌对轨道](Math/Rhythm/TilingOrbits.lean)，正模数、独立平移、同一单位倍乘与交换因子 | `related_equivalence`、`invariants` 证明等价关系和铺砌、两因子非周期性及 Vuza 条件保持。`unique_least`、`canonical_iff` 按两个升序列表的字典序取唯一代表。`different_orbits` 为模 16 等基数异轨例，两例都含周期因子 {0,4,8,12} |
| 29.4 | [循环群铺砌](Math/Rhythm/Replacement.lean)，替换前已有唯一覆盖，固定第二因子 | `replacement_iff`、`replacement_spectrum` 比较新增与删去部分的卷积、固定因子非零谱支集上的变换。`composite_iff` 先合并两个因子。`replacement_period` 给模 6 覆盖保持而首因子新增周期 2 的例子。`pairwise_not_enough` 中模 8 三因子两两无重叠，合并后 3 重复、7 缺失 |

## 30–38　时间与乐理语法

| 编号 | 假设与依据 | 声明、范围与待证方向 |
| --- | --- | --- |
| 30.1 | [节拍层](Math/Meter/LayerFamily.lean)，有限族、整数相位、正整数周期，同一计时单位 | `joint_iff`、`joint_solutions`、`first_joint_after`、`least_cycle` 给逐对相容、全解、含端点首解与最小正周期。`three_layers` 同时核对失配 |
| 30.2 | [BeatTree](Core/Time.lean)，有理时值、拍组及弱起 | `triplet_duration` 处理等分例。待求共同最小细分，区分同格异层级与变拍边界 |
| 30.3 | [Krebs 分组和位移](Math/Meter/Sources.md)，指定强拍和起音 | `mem_align` 给事件交集。切分量、比例细分及连音重奏差异待分开证明 |
| 30.4 | [Desain、Honing 1993](https://doi.org/10.1080/07494469300640081) 的时间映射及速度倒数积分。[每拍秒数](Math/Performance/Tempo.lean)有限分段连续、各点有公共正下界 | `Pieces.integrable`、`seconds_regular`、`seconds_inverse` 和 `seconds_join` 给连续、严格单调、像上唯一逆与拼接。`tempo_change`、`stopped`、`pause_range` 检验变速、零段和正跳跃 |
| 31.1 | [动机与旋律](Syntax/Phrase/Sources.md)，非空且首时值正的书写音列 | [proportional_iff、adjacent_iff_relative](Syntax/Phrase/Proportions.lean) 以首时值比及相对首音的音程刻画唯一移调伸缩。`short_intervals`、`proportion_examples`、`runs_rest` 处理最短同轮廓反例、同音及休止分段 |
| 31.2 | Schoenberg 的动机发展，[动机窗口](Syntax/Phrase/Motive.lean)，保留原位置 | `occurrence_iff` 给现有窗口判据。待推广到插入截短、群作用稳定子及有界编辑枚举 |
| 31.3 | 单声部取三音局部删除，书写装饰收缩沿用 [fits](Syntax/Phrase/Ornament.lean)，复调取[稳定两端间的不协和切片](Syntax/Polyphony/Ornaments.lean) | [Ornament.terminating、Ornament.normal_form](Syntax/Phrase/Reduction.lean) 给终止及正规形存在，`short_unique`、`disjoint_steps`、`passing_fork` 给最短四音不合流及分离可交换。[contract_sound、contract_terminating](Syntax/Polyphony/Reduction.lean) 给倚音、回音等展开收缩的终止和总长保持。同文件 `Drop.invariant`、`Reduction.terminating`、`Reduction.normal_form`、`Reduction.unique_normal` 对经过、邻接、倚音、延留给序无关骨干。延留只删分析切片，`Example.suspension` 对照跨拍同一事件和重奏 |
| 31.4 | 有序音符向音节的保序满射，另给重音、同音节内声调走向和衬词。[Zhang、Cross 第 304 页](https://doi.org/10.1080/09298215.2021.1974490) 的 I-I、E-E、E-I 比较相邻花唱组 | [exists_iff、unique_iff、syllabic、melisma、tone_conflict](Syntax/Phrase/Lyrics.lean) 含两列均空、首尾延长和等长分配。跨拍实例满足重音而违反指定上行 |
| 32.1 | Rohrmeier 2011，固定大调与 [Realizes](Syntax/Functional.lean) 密集原位 I、IV、V | `tonic_iff`、`parses_iff`、`mem_analyses` 刻画含 I 且每一极大 IV 段紧接 V，`analyses_examples` 检验缺解与双中心 |
| 32.2 | [逐级词汇](Syntax/Harmony/Extensions.lean) 从[原三和弦树](Syntax/Functional.lean)依次开放大小调、转位、七和弦、离调属与同主音调式混合。固定调、叶标签、中心方向，离调属限相邻二叶并核目标 | `check_iff`、`embed`、`old_readings` 给逐级嵌入和旧词汇读法集合相等。`surface_lift`、`original`、`conservative` 保持原大调全部推导。`new_readings` 列五次增读和错误目标，擦去调性后借用和弦可与原小调和弦同音。`plagal` 对照[另一判据](Syntax/Harmony/Chromatic.lean)的 IV–I |
| 32.3 | [等音重拼](Syntax/Harmony/Modulation.lean)逐声部保持键号，给定候选拼写、后继标签表与后继四部配置，按[实奏与进行](Syntax/Harmony/PartWriting.lean)检查 | [same_keys、mem_survivors、unique_iff、distinguishes](Syntax/Harmony/Resolutions.lean) 给筛选与两候选消歧条件。`diminished_fifth` 证明导减七和弦必有五音，`opposite_motion` 比较德国增六升四级与属七七音在高声部的方向，后者须离开原音。`Example.resolution_pair`、`Example.other_resolutions` 对照同键号两种解决、那不勒斯和弦与减七 |
| 32.4 | [调区路线](Syntax/Harmony/Routes.lean) 的大调功能树。非空区块含连续正时长四声部列，区内离调属须接目标，树略去离调属列。区间交界按[枢纽或直接转换](Syntax/Harmony/Modulation.lean)检查，起调与末调条件另给 | [local_goal、structural_iff、forward、Path.covers、path_of_cover、partitions_iff、mem_choices](Syntax/Harmony/Partitions.lean) 证明全谱划分与从首至尾的图路径双向对应，筛选保留输入表内全部合法方案。`Example.two_plans` 在五列谱的两候选中按末调给双解、唯一解与无解。`Example.passing_only` 比较是否允许未获终止确认的调区 |
| 33.1 | [Fenaroli 表](Syntax/Harmony/Sources.md)，固定大调自然低音且同一配置通过一表 | `only_three_changes` 给表差异。`intersection_iff`、`table_realizable` 和 `common_iff` 证明两方向各级均有配置，若同时通过两表则恰排除第 4、6、7 级 |
| 33.2 | [数字低音](Syntax/Harmony/FiguredBass.lean) 用展开后的音程表，固定低音与任意 n 个上声部各自有限候选集。允许省音与指定拼写重数上下界独立，重数含低音 | [altered_interval、existing_iff、mem_columns、mem_settings](Syntax/Harmony/Realizations.lean) 联合变音、覆盖、音域、次序和跨列检查。`prepared_iff` 取同高，`sustained_iff` 对给定 `part : Fin n → Fin 4` 检查见证声部在指定区间的持续事件。`held_resolution` 给持续与解决条件。`Example.impossible_preparation` 三列各有配置但无准备解，`Example.one_event` 对照同音重奏，`Example.omission_and_doubling` 对照省略和重复 |
| 33.3 | [终止](Syntax/Harmony/Cadences.lean) 以相邻两列的[四声部规则](Syntax/Harmony/PartWriting.lean)和[标签判据](Syntax/Harmony/Chromatic.lean)联合检查。给定句尾与后句起点，允许共用一个事件。原位属至主及末调固定时比较[外声部判据](Syntax/Form/Sonata.lean) | `full_iff`、`bass`、`outer_iff` 证明完全正格满足外声部判据还须前一高音为导音或上主音。`ending_append`、`closes_iff`、`shared_event`、`next_phrase` 给句尾、重叠和回避。`Example.limits`、`Example.soprano_from_five`、`Example.other_endings` 区分错误七音、五级起始、变格、半终止与阻碍 |
| 33.4 | 固定版本、调、合规四声部与给定有限分析表。罗马数字取和弦种类及所含级数信息，转位另列。根与实奏低音均保留拼写、略去八度。移调同时作用于主音及各声部 | [agrees_iff、label_readings、collisions、spelling_shift、bass_shift、above_shift、figures_shift](Syntax/Harmony/Labels.lean) 比较唯一还原与通奏低音移调。[fit_move、replace_bass、bass_length、passing_bass、meyer_passing](Syntax/Phrase/Elaboration.lean) 对固定阶段表证明移调、首个低音替换与经过低音的时值、归约和长度条件。`Figured.head_iff`、`Figured.replace_iff`、`Figured.insert_iff`、`Figured.prefix_iff`、`Figured.passing_column` 给已合规四部列中内部替换、插入时的局部约束 |
| 34.1 | [五类对位练习](Syntax/Species.lean)，定旋律每音一小节。非末小节分别取一、二、四等分、错半拍连线、四等分网格混合，末小节单片。教材差异见来源表 | `rhythm_iff` 给小节判据。[treatment_iff、dissonances_iff、valid_iff、leaps_iff](Syntax/Counterpoint/SpeciesEvidence.lean) 给三种不协和处理、六条硬性规则和独立软项。[Window.same_event、Window.interval_iff、Window.shortest_spec](Syntax/Counterpoint/Windows.lean) 取同一声部时间线的事件索引与相邻切片。[Conflict.diagnostics、Conflict.interval_iff、Conflict.least_width、Conflict.shortest_spec、Example.suspension、Example.shortest_conflict](Syntax/Counterpoint/Conflicts.lean) 保留原诊断次序，对各诊断所查原事件求最小闭区间，再按两声部区间长度之和选最短 |
| 34.2 | [半音跨度](Syntax/Counterpoint/Exchange.lean)，整声部移调或将原低声部升降指定半音数后互换，固定上下界、弱位经过处理与平行纯音程规则 | `standard`、`complementary`、`crosses`、`twice`、`treated_perform`、`parallel_perform`、`all_stages_iff` 按变换序列每个前缀给出联合判据。`intermediate_crossing` 说明只查首尾会遗漏交叉。`three_octaves` 中三个 C 两两合规却违反完整三和弦要求 |
| 34.3 | [Canon.Valid](Syntax/Polyphony/Canon.lean) 固定进入间隔与时长。[比例卡农](Syntax/Polyphony/ProportionalCanon.lean) 要求非空有限入口族在实际声部上匹配，比例为正 | [Canon.common_iff](Syntax/Polyphony/Thematic.lean) 取追随数乘延迟小于主题时长。`Canon.proportional_iff` 取每个起点严格早于每个终点。`reverse_twice`、`invert_twice` 给逆行和倒影复合。`cumulative` 合成有限移调增减值链，`written_cycle` 与 `class_cycle` 在首音时长为正时分别判定拼写和音级闭合。`phase_cycle` 另查周期。`Example.octave_return` 区分两种音高条件 |
| 34.4 | [答题](Syntax/Counterpoint/Fugue.lean) 仅属音级作守调调整。入口按声部号、事件偏移和连续相同音符匹配，进入时刻含先前休止 | [unique_transpose、tonal_shape、real_shape](Syntax/Polyphony/Thematic.lean) 对非空主题给唯一移调判据，守调答题保持原形要求全为属音或全非属音，守音恒同形。[mem_occurrences、mem_placements、exposition_entries、stretto_iff、presentation_iff、episode_iff、multiple_iff](Syntax/Polyphony/Entries.lean) 对照固定对题、严格重叠、同声部连续移调、依次呈示、异声部同步再现与整谱 `Free`。`solo_conflict` 单独有解但异声部合选失败 |
| 34.5 | [有限森林](Syntax/Polyphony/ArcConsistency.lean)，二元边按秩严格递增，每点至多一父，候选域有限。[窗口](Syntax/Polyphony/Windows.lean) 的边界状态集有限 | `Network.prune_iff`、`Network.decrease`、`Network.stable`、`Network.complete` 给同步双向删值保解、候选总数轮内稳定及终域逐个非空的充要条件。`Network.odd_cycle` 是全域非空却无解的三点环。`Windows.splice` 取前向与后向边界集的交，`Windows.last_pair`、`Windows.summary_iff`、`Windows.last_note_fails` 证明三音规则保留末两音充分，并刻画可省略的历史信息 |
| 35.1 | [乐句](Syntax/Phrase/Classical.lean)、[改写序列](Syntax/Phrase/Development.lean)与[功能](Syntax/Phrase/Functions.lean)。固定主音，前中后三段对齐，中段正时长，后段独立有终止 | `cadence_append`、`revision_chain`、`rewrite_preserves` 证明任意次内部扩缩保持终止。`endpoint` 的等长改写将完全正格改成半终止。`first_iff`、`excludes_sentence`、`hybrids` 给四类混合型、原判据对应和乐句型互斥 |
| 35.2 | [原段落](Syntax/Phrase/Forms.lean)、[谱面来源](Syntax/Phrase/Coverage.lean)、[派生](Syntax/Form/Derivation.lean)与[七类曲式](Syntax/Form/Sections.lean)。给定双声部来源表、段落计划和重叠列数，重叠严格短于左右两段 | `coverage_iff`、`repeated_source`、`Design.check_iff` 证明带来源和遍次的逐列覆盖等价于派生并保持回读来源。`Ternary.bridge`、`no_return`、`tutti_contour`、`turns_roles` 约束过渡、通作材料与合奏独奏交替。`forms`、`nested`、`overlap_and_repeat` 核正反谱例 |
| 35.3 | [副题再现](Syntax/Form/Sonata.lean)、[主题移调](Syntax/Polyphony/Thematic.lean)、[五型](Syntax/Phrase/Development.lean)及[轮转](Syntax/Form/Rotations.lean)。原副题非空，逐音保留相对音程、时值和音级相对调性位置 | `secondary_transposition`、`secondary_iff`、`unique_recap` 给唯一书写移调。`opening_trace`、`two_boundaries` 对任一合规类型证明同一材料串允许主部重复处两种过渡起点，`all_five` 与 `missing_pause` 核五型及零休止反例 |
| 35.4 | [有限解析](Syntax/Form/Parsing.lean)的终结判据、每个标签的有限规则表和有界秩。允许空段，任一同长子边须降秩。[两套分段语法](Syntax/Form/Readings.lean)固定首段、主音与两声部事件 | `Ranking.decreases`、`mem_parses`、`no_loss` 给终止界、可靠性、完备性。`Cycle.no_finite_list` 给同长自环反例。`translates_iff`、`boundary_iff`、`common_iff`、`equivalent_iff` 刻画读法投影和共同边界，`divergence`、`multiple` 核正格与回归的双向分歧及共同多解 |
| 36.1 | 《自由作曲》及[层级模型](Syntax/Analysis/Hierarchy.lean)，固定或可移动音区 | `Reading.endpoints` 检查端点。待逐规则证明归约链保留关系及转移歧义 |
| 36.2 | [二手文献的 GWFR1–5、GPR1–7、MWFR1–4、MPR5、TSRPR1、5、PRWFR1–4、PRPR1、3](PLAN4-Sources.md)。[分组](Syntax/Analysis/GroupIntervals.lean) 按列表位置取半开区间，[二叉归约树](Syntax/Analysis/Projectivity.lean) 按时刻取严格内点，固定二分或三分拍格 | `Group.nested`、`Group.partition`、`four_layers_iff` 给良构依赖。`projective_of_ordered`、`projective_of_weak` 覆盖严格递增与非降时刻，同时起音无需另排序。[偏好](Syntax/Analysis/Preferences.lean) 取边界线索计数、时值平行、严格长音强拍、父端重要性与稳定度。`group_preferences`、`common_maxima`、`maxima_sum` 刻画各组中心与共同最优分支。`duration_conflict`、`attachment_conflict` 给冲突例。原书逐页、TSRPR5 与其余偏好待核 |
| 36.3 | 非空有限读法，严格改善关系无环，另定硬约束和权重 | 待证极大元、并列冲突和保持最优集的权重区间 |
| 36.4 | 固定起音与声部，[归约文献](Syntax/Analysis/Sources.md)及 Clarke 的 ālāp 分析 | 待查两种层级投影交换条件及最小分歧例，跨传统前提另列 |
| 37.1 | [属七与省略规则](Syntax/Jazz.lean)和[实际配音](Syntax/Styles/ModernJazz.lean)。十二音级，根音相距六半音，两列指定扩展各任取九、升十一、十三音，可重复。旋律非空，指定扩展须实奏，两组配置均按同一规则检查 | `tritone_substitution` 给三音与七音交换。`mem_dominant_content`、`mem_shared`、`tritone_line` 给逐音充要条件，只有升十一音能增加对方根音。`reharmonize_iff`、`shared_extensions` 给一般和弦判据及特例。`extension_allowed`、`voiced_subset`、`shell_exists`、`sharp_exists` 刻画省去根、五音时的存在性。`sharp_line`、`extended_voices` 核实奏、必奏根音或五音和错误旋律 |
| 37.2 | [爵士](Syntax/Jazz.lean)，指定目标调区与允许趋近音 | 待证明 ii–V–I、次属链、借用、大三度循环的终点以及 Bebop 与行走低音的落点条件 |
| 37.3 | [蓝调](Syntax/Styles/Blues.lean)与[流行](Syntax/Styles/Pop.lean)，分别保留重音和歌词边界 | 待证明和声循环的旋转条件及同循环异功能的歧义 |
| 37.4 | Adams 说唱节奏分析及[摇滚](Syntax/Styles/Rock.lean)，各声部周期与韵脚另给 | `joint_iff` 给共同击点。跨节拍相位、韵组和重记谱不变量待核 |
| 38.1 | Lev 的 RD-path，循环群阶数大于一，首尾不闭合 | `complete_iff`、`last_interval` 给偶数阶充要性与末首差为半阶。`alternating_twelve`、`odd_seven` 验证正反例 |
| 38.2 | [十二音行](Math/Transformational/Serialism.lean)及[全参数序列](Math/Transformational/TotalSerialism.lean)，按位置和值域分开操作 | `forms` 给四种行变换。待证循环及分割组合、边缘计数与配对差异、相位首返 |
| 38.3 | [频谱材料](Math/Acoustics/Spectralism.lean)，指定误差、带宽和采样率 | 待证分音量化保序及合并、边带和采样混叠的可辨识性 |
| 38.4 | [随机声群](Math/Expectation/Xenakis.lean)，有限状态过程与独立或相关起音 | 待分开几乎处处终止与步数有界，证明可达性及总起音方差 |
| 38.5 | [电子音乐](Syntax/Styles/Electronic.lean)，有界反馈、固定增益或信号控制增益 | 待证时移、伸缩与卷积的交换、因果和稳定条件，检验动态增益的非线性 |

## 39–44　律学、谱字和跨地域传统

| 编号 | 假设与依据 | 声明、范围与待证方向 |
| --- | --- | --- |
| 39.1 | 《吕氏春秋》及《後漢書》卷九十一，[管长倒数](Math/Global/Chinese.lean)，递推延至自然步号 | `octave_ratio`、`octave_equiv_iff`、`jingfang_octaves` 证明八度等价恰为同一步，六十律是有限限制 |
| 39.2 | 《律吕精义》与[律高资料](Math/Global/Sources.md)，精确根式及截位值分开 | `zhonglu_comma` 给纯五度相生不闭合。待查原书截位、音分和累计误差 |
| 39.3 | [旋法](Syntax/EastAsia/Melody.lean)，律位、宫位、主音及职能分开 | `cadence_rotate` 给指定终止变换。清乐、雅乐、燕乐及同集异主音待逐版核对 |
| 39.4 | 《新唐书·礼乐十二》及[律名次序](Math/Global/Sources.md)，明确忘掉的名称信息 | 待证带名与轨道计数、二十八调多种映射下的可恢复性及犯调判别 |
| 40.1 | [工尺谱](Syntax/EastAsia/Gongche.lean)，两表成功共译且上字相同 | `shift_iff`、`shared_shift`、`uniform_iff` 给恒差、全乙下移十二及无乙不移，空串任意。外部字表、借字与多值指法待补 |
| 40.2 | 《梅庵琴谱》与[理想弦](Syntax/EastAsia/Qin.lean)，同弦、十三正徽 | `mirror_harmonic`、`pressed_length` 给泛音与按音长度。待证镜像按音七徽条件及合法指法路径 |
| 40.3 | [戏曲](Syntax/EastAsia/Opera.lean)，按曲种固定板眼、句格、板腔和字位 | `stretch_xipi` 给既有扩拍例。任意正整数倍率下的联合保持与加减字逆向待证 |
| 40.4 | [单音加饰](Syntax/EastAsia/Melody.lean)，倚音时值正且小于本音，组界和本音有标记 | `reduce_grace` 处理一组。整句恢复、删标记唯一性及南音和丝竹的支声起音差异待核 |
| 40.5 | [侗族大歌](https://ich.unesco.org/en/RL/grand-song-of-the-dong-ethnic-group-00202)与 Ingram 脚注 11 后，持续低声部仅为常见情形 | 待给定谱段和领唱众和关系，再查共同时间线可实现性 |
| 41.1 | [雅乐](Syntax/EastAsia/Gagaku.lean)与[版本](Syntax/EastAsia/Editions.lean)，指定调、遍数一至三 | `edition_unique` 给《越天乐》源合规且目标属律类的充要条件。一般段落反复与移调交换待证 |
| 41.2 | [尺八](Syntax/EastAsia/Shakuhachi.lean)及[三味线](Syntax/EastAsia/Shamisen.lean)，流派、调弦与修饰分列 | `alignment_iff` 比较同开孔数序列。待查异音轨迹及都节核音分组歧义 |
| 41.3 | 《乐学轨范》与[玄琴](Syntax/EastAsia/Gugak.lean)，弦、徽、音名、调式区分 | 待给井间谱格内有理细分、并记次序和合并保留的拍点 |
| 41.4 | [散调](Syntax/EastAsia/Sanjo.lean)，带重复和段号的七段、八段划分 | `origins_iff`、`origins_expand`、`compare_outlines` 给来源与展开例，任意划分同演奏判据待证 |
| 42.1 | 《舞论》后世读法与[印度音表](Math/Global/Indian.lean)，次序与精确比值分开 | `shruti_grid` 为所选表。待查版本间跨度、非等距及连续滑音 |
| 42.2 | [拉格路径](Syntax/Global/Raga.lean)，固定上行、下行及读法 | `path_sound` 给路径方向。待补含特征句、禁行与停驻的有限接受等价及同集异向例 |
| 42.3 | 卡纳提克母音阶分组及派生拉格，核音与连续 gamaka 分开 | 分组公理待核。待证 72 种互异穷尽、两种计数和轨迹保骨干关系 |
| 42.4 | [末击计一](Math/Global/Indian.lean)，周期和次数为正，间隔非负 | `repeated_return` 给正整数句长存在与最大公约数整除条件，`fixed_gap_mod` 取三次。南印度分组另核 |
| 43.1 | [Maqām](Math/Global/Maqam.lean)及[Sayr](Syntax/Global/Sayr.lean)，指定 jins 中心、连接位置和终止 | 待证枢纽必要性、共同音不足例及 24 格、53 格与比值间的保路径映射 |
| 43.2 | [土耳其 Rast](Syntax/Traditions/Turkish.lean)与阿拉伯 `rast53`，同主音且固定两表 | `opening_separation`、`mapped_opening` 证明首段必经 17，映入另一表必须改动该音。待求共同路径充分条件 |
| 43.3 | [波斯旋法](Syntax/Traditions/Persian.lean)，主音与旋律同移、时值固定 | 待证指定 forud 回归保持，分开 dastgāh、radif 和 guše 中的停驻及回归 |
| 43.4 | UNESCO Shashmaqom 与中国非遗十二木卡姆，分别取器乐引子与 nasr、三组套曲 | 待按各自层次建立展开、段间次序、终止与不可互换条件 |
| 44.1 | [巴厘互锁](Math/Global/Gamelan.lean)，逐格互斥，固定目标声部与休止数 | `complementary_iff`、`splits_iff`、`split_count` 给掩码存在和每个休止格的两种选择。爪哇 pathet 与锣周期另核 |
| 44.2 | [西非领答](Syntax/Traditions/WestAfrica.lean)，给定钟型、领句及轮换规则 | `joint_iff` 可处理周期层。待证答句分解与移位，另选中非、埃塞俄比亚及南部非洲材料 |
| 44.3 | [clave](Syntax/Traditions/Clave.lean)、[伴奏](Syntax/Traditions/Accompaniment.lean)和 Horniman 排箫 M25-1990 | 待分别求 son、rumba、samba、bossa nova、探戈的循环轨道和稳定子，另证排箫音域与分声关系 |
| 44.4 | Inuit Vocal Games 的半拍与吸呼、Te Ara 的 Māori 吟诵音和辅助音 | 两种歌唱的单位分别为呼吸次序与音节配音，待证交替可满足性及分节保旋律条件 |
| 44.5 | 大陆东南亚、太平洋、澳大利亚及美洲原住民，限可引用的公开歌种资料 | 各传统的来源及可区分的两种结构读法待逐项建立 |

## 45–52　声音、观察和理论交叉

| 编号 | 假设与依据 | 声明、范围与待证方向 |
| --- | --- | --- |
| 45.1 | [弦位移与气柱声压](Math/Sound/Modes.lean) 长度和波速为正，固定弦端及开管端取零值，闭管端取零空间导数。归一 Haar 复 $L^2$ 在周期 $2L$ 取反对称系数，在 $4L$ 取对称系数且偶次为零。弦刚度及阻尼非负，[双振子](Math/Sound/Scene.lean) 等质量、原有刚度相同，连接弹簧刚度非负 | [fixed、open_pipe、stopped_pipe](Math/Sound/Waves.lean) 逐模态验证方程和边界，[full_orthogonal、half_orthogonal](Math/Sound/Orthogonality.lean) 给正交积分。[sine_expansion、stopped_expansion、pair_values](Math/Sound/Expansion.lean) 给单边模态展开与信号平方积分。[pinned、stiff_string、round_string、first_partial、ratio_to_first](Math/Sound/Stiffness.lean) 对位移和弯矩均为零的简支弦区分柔弦基频与首分音。[energy_deriv、strict_iff、damped_mode、normal_iff、mode_values](Math/Sound/Oscillator.lean) 给二次式导数、指数衰减模态和耦合特征值。二次式对任意 $\lambda$ 定义，$\lambda=k/m≥0$、$m>0$ 时为机械能的 $2/m$ 倍。`Scene.split_iff` 刻画分裂 |
| 45.2 | [虚拟音高](Math/Sound/VirtualPitch.lean)，正频率、有限非空正整数阶、任意正振幅。近似拟合逐分音限绝对误差 | [gcd_fundamental、order_fundamental、missing_iff、order_examples](Math/Sound/Resonance.lean) 给最大公约频率、缺失条件及三组阶数。`exact_compatibility` 处理零误差，`bounded_compatibility` 对 $g≥l>0$ 的候选和分音 $x$ 检验整数阶 $1≤n≤⌊(x+ε)/l⌋$。`small_compatible` 覆盖 $0<g≤ε$，`mistuned_100Hz` 比较 3 Hz 容差和零容差 |
| 45.3 | 线性模态固定频率、相位及阻尼。同介质同向行波、共同正阻抗、正面积、非空等时采样窗。分音权重另按均方根振幅平方归一化 | [modal_linearity、opposite_phase、PressureWindow.mean_square、superposition、additive_iff、opposite_sources、level_equivalence](Math/Sound/Levels.lean) 给交叉项、抵消和正参考值声级。直接相加强度当且仅当同窗乘积和为零。[centroid_gain、variance_scale、bandwidth_gain、bandwidth_scale、descriptors_gain、Envelope.rise_invariant](Math/Sound/Gain.lean) 规定正增益、正频率比及任意时移，沿用 [centroid_scale](Math/Sound/Timbre.lean) |
| 45.4 | [房间响应](Math/Sound/Room.lean) 的因果离散卷积。逐路径正整距离、非负方向声压比，输入有界、路径增益绝对值受几何列控制。扩散场弱吸收近似，体积、面积及声速为正 | [arrivals、same_direction、cancellation、reflection_tail、reaches、unique_time、shorter_iff、finite_decay_iff](Math/Sound/Propagation.lean) 给叠加和相消。输入绝对值至多 $M$、第 $i$ 路绝对增益至多 $Ar^i$ 且 $0≤r<1$ 时，保留前 $n$ 路的逐采样统一尾界为 $AMr^n/(1-r)$。混响时间随吸声量严格递减。吸声系数在闭区间 `[0,1]` 内，有限过阈当且仅当吸声严格为正 |
| 46.1 | [Sethares](Math/Acoustics/Sethares.lean) 的指定 `narrow` 核族，双谱有限、振幅频率为正，比率正且至少一对重合 | `cross_derivatives`、`cross_alignment_minimum` 给充分窄带下的双侧导数界和严格极小。`wide_band_counterexample` 与 `unaligned_counterexample` 分别删去一个条件 |
| 46.2 | 正频率及正振幅有限谱、闭区间 `0<a≤b`。谐波模板选固定两阶，调律目标为正。共同周期要求两基频各走正整数周。无穷分音改用可和正振幅序列 | [cross_continuous、finite_optima、common_iff、shortest_iff、octave_comparison](Math/Acoustics/Criteria.lean) 给三种连续评分的极值与共同周期正有理比条件，同源纯音在 `[1,2]` 的粗糙度、二比一模板、纯五度误差、最短周期分别选择 `{1}`、`{2}`、`{3/2}`、`{1,2}`。[rectangular_tail、rough_tail、harmonic_tail](Math/Acoustics/Tails.lean) 给与频率比无关的误差上界 `AB−AₘBₙ`，其中 `Aₘ,Bₙ` 为两列前缀振幅和，`A,B` 为总和 |
| 46.3 | [矩形通带](Math/Sound/Hearing.lean) 包含边界，功率平方根压缩。静听功率非负，掩蔽系数与[前后向衰减率](Math/Sound/Scene.lean) 为正 | [bandPower_pos_iff、bandPower_strict_iff、compressed_iff、wider、masked_simultaneously、louder_masker、temporal_gain](Math/Sound/Masking.lean) 给严格增量、压缩与增益条件。带内功率乘掩蔽系数和时间衰减后加静听阈值，探测功率须高于静听阈且不高于所得总阈。`fixed_threshold` 给共同放大后失去掩蔽，`no_static_decoder` 用 `asymmetry` 的同谱异序反驳静态解码 |
| 46.4 | 有限精确谐波频率支集，两接收器远场水平正弦投影和逐角度给定的双耳级差。严格共起音划分恢复声源要求不同源起音相异。两帧各有两声部，连接关系任取。双耳与起音文献见[来源表](PLAN4-Sources.md) | [greatest_decodes、octave_ambiguity、directions_iff、frontal、left_right、front_back、onset_partition、onset_collision](Math/Sound/Identification.lean) 给最大公约频率的唯一解码、低八度、镜像与起音混淆。[solutions、unique_iff、coherent_iff、crossing](Math/Sound/Streams.lean) 给声部轨迹多重集的全部解。已有一种连接可行时，唯一性等价于另一连接不合条件或有一帧两音相同 |
| 47.1 | [谱面按声部号与事件编号区分音符](Syntax/Instruments/Ensemble.lean)。动作类型非空，状态可无限。单个正长踏板区间和给定发声截止，弦数为正，打击乐每手有恢复时长。气量非负、初始满气，允许处可补满，逐音耗气非负 | [trace_iff、complete_iff、both_iff、blocks_iff](Syntax/Instruments/Paths.lean) 在 [Walk](Syntax/Polyphony/Windows.lean) 上恢复方案。[pedal_path、fret_path、bow_path、hand_path](Syntax/Instruments/Playing.lean) 与 [wind_path、vocal_path](Syntax/Instruments/Vocal.lean) 分别给路径判据。[Air.full_iff、refill_iff](Syntax/Instruments/Air.lean) 给分段条件并接入原 [Breath.run](Syntax/Instruments/Breath.lean) 的严格时间和速率要求。[mem_rows、nodup、path、unrestricted、major_triad](Syntax/Instruments/Fingerings.lean) 单列右手相邻指法 |
| 47.2 | [乐器](Syntax/Instruments/Ensemble.lean) 以整数级数与半音记移调，按实音半音坐标给闭音域。[倍奏](Syntax/Instruments/Orchestration.lean) 要求两席有效。任意调弦表把域内实音拼写送至正频率。织体以主旋律、低音、内声部标记功能，另记乐器和奏法，实音带起音、时长和重数。拆分按书面音高分派，其余音换成等长休止 | [sound_iff、rangeEquiv、in_compass_iff、concert_iff、octave_change、octave_sound、doubles_iff、octave_double、decode_iff、enharmonic、unequal_thirds、piccolo](Syntax/Instruments/Transposition.lean) 给音域内拼写往返、倍奏和可实现频率唯一解码的条件。[forget、reassemble、multiplicity、sections_iff、elapsed、split_ensemble、sustained_frame、Example.same_frames、Example.different_entries](Syntax/Instruments/Allocation.lean) 保留标记音符多重集。对照四音复调与六音同节奏，任意非负有理时刻的发声音高多重集均相同 |
| 47.3 | 单声部按时间顺排，音内权重恒定、各项贡献为自然数。无掩蔽结论另需余量至少为一，并在主音活跃的每一时刻满足 `Calibration.above`、`leadScale` 与 `backScale` | [latest_onset、balanced_iff、clear_throughout、crescendo_missed](Syntax/Instruments/Orchestration.lean) 将任意自然数余量的全程检验化为起音检验。主音 1、伴奏 2t 时起点合格，3/4 时失败 |
| 47.4 | 同一整数拍格，三组等长有限折点列各自在开单位区间内严格递增。[Groove](Math/Performance/Groove.lean) 的摇摆比在 1 到 3 之间。[VectorField](Math/Performance/VectorField.lean) 对事件两端施加同一时间映射。起音和重奏的双向判定要求单射，缩放后保留句末要求原时长正且时间映射严格递增 | [Grid.ordered、Grid.realizes、Grid.map_marks、Grid.single、Grid.warp_comp、Grid.warp_inverse、Grid.warp_strict、Grid.beat](Math/Performance/Breakpoints.lean) 给折点表示、复合、逆及拍格保持。[phrase_end、simultaneous、reattack_iff、gate_reattack、gate_end、timing_commute_iff、gate_order、affine_gate、crescendo_order、end_beat、ratio、ticks、two_marks、short_triplet、rubato_swing](Math/Performance/Transform.lean) 判定句末、同时起音、同音重奏和时长与渐强变换的次序。缩短一半与三连音摇摆交换次序分别得 2/3 拍与 1/2 拍 |
| 47.5 | [演奏事件](Math/Performance/VectorField.lean) 取四个实坐标。局部解取自治场在正时长初值点为 $C^1$。全时解取逐状态时间连续、逐时刻对状态有统一 Lipschitz 常数、范数全局有界的时变场，初值时刻为零。交换判据取给定的全时自治流、全局 Lipschitz 生成场和处处可微的变换。自由连续轨迹的采样集为任意实数子集，光滑扰动取有限采样集 | [positive_local、global_solution、same_sample、commute_iff](Math/Performance/Trajectories.lean) 给局部正时长、全空间全时唯一解、共同采样唯一性及微分交换判据。[ambiguous_iff、pulse_zero、smooth_alternative、score_map、score_iff、same_score、crescendo_shift、two_notes](Math/Performance/Sampling.lean) 以不稠密刻画连续轨迹的采样歧义，有限起音的非负平方乘积扰动保持整谱输出。渐强与起音平移在任一参数为零且仅在此时交换 |
| 48.1 | [TPS](Math/Cognition/TPS.lean)，十二大调各七级，五度坐标加 k，音级加 7k | `tps_triangle_inequality` 限当前空间。待证明平移律及小调与混合调式的度量边界 |
| 48.2 | [暗示与实现](Math/Expectation/Implication.lean)，反号、比例与分段偏好分别指定 | `assess_transpose` 给移调保持。待查反号、扩大和局部最优失效 |
| 48.3 | [信息论](Math/Cognition/InfoTheory.lean)，有限非空字母表及支集覆盖，单位比特 | `entropy_max_iff`、`cross_strict` 给上界等号和严格交叉熵不等式。[entropy_chain、Listening.observations](Math/Cognition/Projection.lean) 处理条件熵与三类观察。[data_processing_eq、kl_processing、mutual_nonneg、mutual_processing](Math/Cognition/Processing.lean) 处理相对熵重构等号、无限值及互信息 |
| 48.4 | [Gibbs 分布](Math/Cognition/Ensemble.lean)，非空有限允许集、实值代价、正温度 | `free_energy_minimum` 为极小性。唯一性、零温并列极限和投影前后差异待证 |
| 48.5 | [条件选择](Syntax/Conditional.lean)，固定上下文、回退与混合，概率语法另定终止条件 | `mode_iff_optimal` 限指定候选集。待证归一化、回退终止、派生总质量与表层合并 |
| 48.6 | [声群](Math/Expectation/Xenakis.lean)，齐次有限强度泊松起音，正时长独立同分布且独立于起音 | 待证窗口计数、同时发声音及音对期望、独立叠加及条件化失效 |
| 49.1 | [协调图](Math/Topos/CoordinationImage.lean)，固定地址、具名观察族和标识像 | `injective_iff`、`surjective_iff`、`unique_on_image` 给单射满射及唯一恢复。`SingleLeg.strict` 在像外合并两个坐标 |
| 49.2 | [模地址](Math/Topos/ModuleAddress.lean)，通常的有单位环、左模和半线性部分加偏移。Mazzola 作者稿第 13 页 | `Change.ext` 另需标量同态相等，`same_points_distinct_scalars` 给反例，`namedEquiv`、`named_pull_yoneda` 处理变址。脚注 4 特设空模的箭头待核 |
| 49.3 | [形式空间](Math/Topos/Forms.lean)，有版本名称、无环有限依赖 | 待证明拓扑排序无关和改名条件，分开原五类、后记四类和时间窗构造 |
| 49.4 | 小范畴上的类型值预层。层的对照取两点空间，开集为空、单点和全集，另取离散空间 | [powerSubobject、power_natural、powerSections](Math/Topos/Power.lean) 给预层幂对象及自然性。[truthOpens、sheafify_at_point、internalThree、rawTwo、discreteSections、discreteRaw、discreteTruth](Math/Topos/TerminalPower.lean) 给终对象两种幂的整体截面在谢尔宾斯基空间分别为三值、二值，在离散底上等价。离散底上任意预层的 `rawPower` 层化在每个开窗给出逐点子集族 |
| 49.5 | 递归函子、范畴大小与保持性待分别指定 | 待证明良基递归、初代数、终余代数及自指方程无解或多解 |
| 49.6 | [局部作品](Math/Topos/Basic.lean)，给定覆盖及双重、三重交集 | 待核下降与唯一性，分开固定名称、逐窗改名和同构类 |
| 50.1 | [符号学](Syntax/Analysis/Semiotics.lean)，仅合法生成过程及可实现痕迹 | [possible_refinement、allows_iff、reception_iff](Math/Observation.lean) 给意图像包含判据。`decoder_iff`、`context_iff`、`context_resolves`、`Example.strict_refinement` 给纤维判据与语境消歧。`intention_allowed`、`reception_exact` 及 `empty_convention` 区分允许意图、唯一解释及空解释，`Example.receiver_disagrees` 给双向不包含的实例 |
| 50.2 | [分析文献](Syntax/Analysis/Sources.md)，固定惯例与段落位置，比较线索、许可和排斥 | 待证解释集合单调性或反例，保留审美与情绪的多评价序 |
| 50.3 | [音乐时间](Syntax/Analysis/MusicalTime.lean)及[画面](Syntax/Styles/Media.lean)，区分谱序、叙事、帧和循环 | `simultaneous_return`、`Screening.displayed_order` 处理既有时序。量化碰撞及两类回归分离待核 |
| 50.4 | 保向参数化路径及分通道观察，固定合奏同步条件 | 待证连接、反向、同步和可从单通道恢复的节奏属性 |
| 51.1 | [观察](Math/Observation.lean)，任意函数及其像，不要求非空 | `unique_factor_iff`、`refine_observation`、`enharmonic_loss` 及 50.1 给恢复与丢失。终止、轨道和声源实例待补 |
| 51.2 | 24–26、29、39 的有限循环群同构与调律商，区分集合和重数 | `homometric_iff` 给同一群内判据，跨群变换律和商映射合并例待核 |
| 51.3 | 27、28、31–36 的带拼写多声部片段，声部与调性边界固定 | `inner_parts_matter`、`analyses_examples` 给内声部与双中心例。几何最短违背对位及可传递条件待补 |
| 51.4 | 30、40–44、47、50，保留强拍、循环原点及重音 | `repeated_return`、`split_count`、`warp_comp` 分别处理回归、分声和时间复合。板眼、tāla、互锁的联合交换待证 |
| 51.5 | 有限推导分布、遗忘映射与纤维求和，允许多种解释指向同一谱 | [Distribution.push、entropy_chain、projected_mode、merged_readings、reading_costs](Math/Cognition/Projection.lean) 给质量、熵和无损众数判据。概率 4/12、3/12 的解释合并后超过单一 5/12 |
| 52.1 | 23–50 各阶段，原著正文、二手引文与目录页分列 | [来源对照](PLAN4-Sources.md) 列出首批六项版本和模型差异。余下未定位原文的版本仍待核 |
| 52.2 | 按作品章节、方向、原量词和反例拆分 | 首批六项已按方向登记。其他章节待取得正文后补原命题与逐条对应 |
| 52.3 | 公共入口 `Musiclib`、正式声明与新增假设 | 本表逐号列现有范围和待证方向，验收仍需远端构建、公理与蓝图检查 |
| 52.4 | 现有传统目录、可引用资料和独立理论问题 | 40.5、43.4、44.3、44.4 已列文献入口。44.5 的材料、新领域编号和结项清单待核 |
