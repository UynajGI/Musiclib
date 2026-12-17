# Musiclib 理论范围与模型条件

[首页](README.md) · [Core](Core/README.md) · [Math](Math/README.md) · [Syntax](Syntax/README.md) · [Services](Services/README.md) · [阶段 54](PHASE1.md#v6)

[Musiclib](Musiclib.lean) 导入 Core、Math 和 Syntax。查一条声明时，先看它对哪些对象量化，再看结论是等式、充要条件、存在性还是特定谱例的判定。例如，[四部终止](Syntax/EnsembleChecks.lean)的 `inner_parts_matter` 比较两份固定谱；[观察模型](Math/Observation.lean)的 `unique_factor_iff` 则对任意观察函数和目标属性给出唯一恢复的充要条件。

[按领域查结论](#按领域查结论) · [模型条件](#模型条件) · [已知反例](#已知反例) · [来源与证据](#来源与证据) · [阶段 53](#阶段-53-的证明结果) · [阶段 54](#阶段-54-的证明结果)

## 按领域查结论

### Core：从谱面到可计算事件

[Core](Core.lean) 中的 [Frequency](Core/Frequency.lean) 用正实数表示频率。[Pitch](Core/Pitch.lean) 将音级表示为 `ZMod n`（`n ≠ 0`），将书写音高 `SpelledPitch` 表示为字母、变化量和八度。`Interval.between` 同时计算自然音级差与半音差，所以 C4 → C♯4 和 C4 → D♭4 相差的半音数相同，音程名称却分别为增一度和小二度。

[Time](Core/Time.lean) 中 `Duration` 是非负有理数，`TimePoint` 是有理数。`Score` 包含声部列表，每个 `Voice` 包含有序的 `Event` 列表。时值类型允许零；需要正时值的定理另列假设。

[ScoreTree](Core/ScoreTree.lean) 表示顺接和并行。[逐轨解释](Core/AlgebraicScore.lean)顺接片段时将短轨补休止。若叶节点时值为正，分轨和逐轨解释得到相同的总时长与[音符多重集](Core/Sounding.lean)。每个音符保留起音、时长和书写音高，重合的音符按重数计入。

[延音](Core/Ties.lean)区分延续与重新起音。[反复](Core/Repeats.lean)记录轮次和原位置；[跳转](Core/JumpRules.lean)在每次转换都严格降低同一个良基量时排除无限合法轨迹。

### Math：集合、变换、声音和观察

[Math](Math.lean) 的分类定理依赖所选等价关系，存在性定理依赖对象的定义域。下表按[数学手册](Math/README.md)的主题列出典型声明。

| 领域 | 输入与结论 |
| --- | --- |
| 集合与变换 | [ForteClassCount](Math/SetTheory/Forte.lean) 将十二音级的 4096 个子集按移调、倒影分成 224 类，包括空集和全集。[有限移位](Math/Transformational/Messiaen.lean)只考虑有非零移调周期的集合，按移调分成 17 类。[大小三和弦](Math/NeoRiemannian/Duality.lean)另有 P、L、R 与移调、倒影的对偶。 |
| 律制与音阶 | [等分律的误差排序](Math/Tuning/WeightedRanges.lean)依赖目标音程和权重。对含 `k ≥ 2` 个音的循环音阶，[良构性](Math/Tuning/GeneratorSpectrum.lean)等价于等步长或满足 Myhill 性质。Myhill 要求每个非零且不足一周的级距恰有两种跨度；[最大均匀性](Math/Tuning/Scale.lean)要求同级距的跨度相差至多一。 |
| 各地律制 | [历史律表](Math/Global/Sources.md)分别给出音高格、单位和版本。[卡纳提克音阶](Math/Global/CarnaticEdges.lean)同时检查音级归属和上下行有向边。 |
| 节奏与节拍 | Vuza 卡农要求每个拍位有唯一的和表示，且两个因子均无非零周期。对 `n > 1`，[存在性判据](Math/Rhythm/Classification.lean)为 `¬ GoodShape n`，即阶数不属于列出的六种算术形式。[最小阶](Math/Rhythm/Minimum.lean)为 72，另有[枚举证书](scripts/README.md#核对节奏卡农证书)。[节拍层与分组](Math/Meter/Sources.md)按起音、相位和周期检查。 |
| 和弦空间 | [最短进行](Math/Geometry/VoiceLeading.lean)在指定等价关系和代价下求距离。[声部匹配](Math/Geometry/Matching.lean)给出配对；检验[声部运动](Syntax/Bridges/Motion.lean)时须用同一配对检查进行规则。 |
| 声学与听觉 | [harmonic_ratio_minimum](Math/Acoustics/Sethares.lean) 对有限谐波谱、正振幅和谱内指定序号，在频带充分窄时给出粗糙度的严格局部极小。[传播与掩蔽](Math/Sound/Sources.md)还涉及阻抗、距离、反射和时间间隔。 |
| 演奏与信号 | [演奏时间变换](Math/Performance/Transform.lean)将拍位映到演奏时刻，逆变换及误差界分别使用单调性或导数界。[现代音乐与信号](Math/Modern/Sources.md)区分参数重排、循环相位和采样。 |
| 认知与概率 | [调性空间](Math/Cognition/TPS.lean)在 84 个大调和弦语境中检查三角不等式。[探测音预测](Math/Expectation/Probes.lean)依据指定评分表计算误差；[声群统计](Math/Expectation/MarkedClock.lean)分别计算起音、同时发声和无序音对的期望，假设见[概率模型来源](Math/Expectation/Sources.md)。 |
| 地址与局部作品 | [时间窗](Math/Topos/AddressWindows.lean)上的赋值在交叠处一致时可以粘合。[按群作用取商](Math/Topos/OrbitDescent.lean)后，局部同轨和全局同轨的条件不同。[unique_factor_iff](Math/Observation.lean) 刻画目标属性 `P` 在观察 `q` 的值域上有唯一恢复函数的条件：对任意 `x, y`，`q x = q y` 蕴含 `P x = P y`。 |

### Syntax：音乐模型与作品规则

[Syntax.lean](Syntax.lean) 把 Core、Math 对象用于音乐句法和实例检查：

- [和声](Syntax/Harmony/LeadingToneGrammar.lean) 定义功能和弦列、导音减三和弦许可、四部配音、解决、调区路径和终止条件。
- [对位与复调](Syntax/Counterpoint/CambiataPassage.lean) 定义五类对位、cambiata、延留、卡农、赋格和整体候选域；局部声部对的合法性不自动推出全局配写存在。
- [旋律与曲式](Syntax/Phrase/Edit.lean) 记录动机编辑、变换、歌词和曲式分段，并保留原事件对应。
- [归约与分组](Syntax/Analysis/InterruptedLine.lean) 区分结构中断、插入事件、实际休止、删音和偏好次序；候选读法、硬约束和偏好可以分别筛选。
- [历史记谱与各地传统](Syntax/Global/Chant.lean)、[Syntax/EastAsia](Syntax/EastAsia/GongcheQin.lean) 和 [Syntax/Traditions](Syntax/Traditions/ModalPaths.lean) 固定谱字、调弦、行进、装饰、落音和收束条件。
- [乐器与配器](Syntax/Instruments/PositionChange.lean) 按音域、候选动作、相邻转接和校准检查连续演奏；[风格与媒体](Syntax/Styles/MediaTime.lean) 按句界、重音、演奏时间和媒体帧对齐。

模块总览和源码索引见 [Syntax/README.md](Syntax/README.md)。

## 阶段 54 的证明结果

[阶段 54 的 14 项任务](PHASE1.md#验收记录)均已验收。下表用声明短名定位源码；完整命名空间和证明依赖见[阶段蓝图](Blueprint/src/p6.tex)。

| 编号 | 证明入口 | 条件与结论 |
| --- | --- | --- |
| 54.1 | [LeadingToneGrammar](Syntax/Harmony/LeadingToneGrammar.lean) | 大调原位 `vii°` 可作属功能；`parses_iff` 刻画可派生的有限和弦列，关闭许可时恢复原语言。 |
| 54.2 | [JointExposition](Syntax/Polyphony/JointExposition.lean) | `successive_iff` 把先后呈示化为原判据。两主题同时进入且答题同起时，先后呈示判据失败。两种呈示都须完成后才能进入结合段。 |
| 54.3 | [CambiataPassage](Syntax/Counterpoint/CambiataPassage.lean) | 五音型只许可第二音的例外。在新规则判定无违规的前提下，`old_iff_uncovered` 刻画何时仍满足原规则。 |
| 54.4 | [InterruptedLine](Syntax/Analysis/InterruptedLine.lean) | `detect_iff` 将五帧枚举与递增索引对应。插入帧保留识别，实际删音另给归约链。 |
| 54.5 | [PreferenceOrder](Syntax/Analysis/PreferenceOrder.lean) | `select_eq_lex` 将逐项筛选化为字典序取最大。候选非空时，重排同一批线索前后的结果相同，当且仅当两种次序至少共有一个最优项。 |
| 54.6 | [ModalPaths](Syntax/Traditions/ModalPaths.lean) | `mem_readings_iff` 将每一读法与分段派生对应。Čahārgāh 可选是否经过 Moḵālef，Rast 的两种下行在指定音表下互斥。 |
| 54.7 | [PathetCadence](Syntax/Traditions/PathetCadence.lean) | 给定各位置许可表，`lima_nem_iff` 刻画能区分 lima 与 nem 的落音；同步正整数细分保留候选集。 |
| 54.8 | [LeadingToneVoicing](Syntax/Harmony/LeadingToneVoicing.lean) | `readScore` 成功时，`readback_plan` 和 `readback_origins` 分别恢复任意长度计划的时长与标签、四声部原事件。再有 `profileReading xs = true` 时，`readback_adjacent` 给出相邻列时间连续与导音解决。改变解决低音的八度可保留功能树却使解决失败。 |
| 54.9 | [FifthSpeciesDuration](Syntax/Counterpoint/FifthSpeciesDuration.lean) | `original_event` 追溯挂留的原事件。加上准备起点和延留时限后，弱位许可不变，整段许可严格收紧。 |
| 54.10 | [InterruptionRests](Syntax/Analysis/InterruptionRests.lean) | 给定四声部前景，`unbroken_iff` 表明指定声部在中断时间窗内逐时刻发声当且仅当没有正长重叠的休止。相同删音可对应不同的发声情况。 |
| 54.11 | [ConstrainedPreference](Syntax/Analysis/ConstrainedPreference.lean) | 分组分支数、节拍相位和中心许可共同限定可行域。`commute_iff` 表明筛选与取偏好最大项可交换，当且仅当可行域为空或含有全局最大项。 |
| 54.12 | [ModalSkeleton](Syntax/Traditions/ModalSkeleton.lean) | 删音保留三段骨干、段端点和两段上行枢纽 17、48 时，保持逐音正时值和返回分支（Rast 经 48，Acemli 经 44）。主音、基线与候选共同移调任意整数格时，`recognizes_transpose_iff` 给出识别的双向保持。 |
| 54.13 | [OralOrnaments](Syntax/Traditions/OralOrnaments.lean) | `insertion_iff` 要求折返音距吟诵音一格，音节总长至少三格。合并保留骨干子列、歌词、音节边界、总格数和末音。吟诵音、原句与归约句共同移调任意整数步时，`Reduces.translate_iff` 给出归约关系的双向保持。 |
| 54.14 | [TonalPaths](Syntax/Harmony/TonalPaths.lean) | 相邻调区时间连续，后区入口非 `.stay` 且通过连接检查。严格模式（`r.passing = false`）下，`path_strict_block_cadence` 给出每个区块（含首区）内的完全或不完全正格终止；`path_strict_each_region_has_cadence` 给出相邻区块中后区的同一结论。同谱末两列可读作 C 大调的 V7/V–V 或 G 大调的 V7–I。 |

## 阶段 53 的证明结果

[阶段 53](PHASE1.md#v5) 已完成 15 组问题。下表按编号列出定理的条件和结论，证明依赖见[蓝图](Blueprint/src/p5.tex)。

### 记谱与数学结构

| 编号与证明 | 条件与结论 |
| --- | --- |
| 53.1 [乐谱跳转](Core/JumpRules.lean) | 发声和静默转换均使同一良基量严格下降时，无无限合法轨迹，每个输出都能追溯原位置。非出口均可继续时存在通向出口的轨迹。 |
| 53.2 [循环嵌入](Math/Tuning/CyclicEmbedding.lean) | 从保持且反映循环序的单射构造严格递增提升 `p(j+k)=p(j)+n`。每个 `0≤i<k` 的顺向音程谱等于 `span s j i` 的取值集合。 |
| 53.3 [生成链](Math/Tuning/GeneratorSpectrum.lean)与[共同音程词](Math/Tuning/IntervalWord.lean) | `k≥2` 时，良构等价于等步长或满足 Myhill 性质。音数与周期互素时排除等步长。相同起点次序的共同音程词双向保持良构性和 Myhill 性质。 |
| 53.4 [紧群三阶相关](Math/SetTheory/CompactEvaluation.lean) | 设 `r,s` 是紧 Hausdorff 群上的复可积函数。若 `r` 在每个连续不可约酉表示上的傅里叶矩阵均可逆，三阶相关在积 Haar 测度下几乎处处相等当且仅当存在同一个 `x` 使 `s(g)=r(xg)` 几乎处处成立。[平移不变性](Math/SetTheory/CompactTriple.lean)无需谱条件。另见[Kakarala 定理 2](PHASE1.md#kakarala-theorem-2)和[循环群](Math/SetTheory/Triple.lean)。 |
| 53.5 [唯一和表示](Math/SetTheory/AbelianTiling.lean) | 任意有限交换群中，每个元素恰有一个有序和表示，当且仅当两集基数之积等于群阶且每个非平凡特征处两傅里叶系数之积为零。 |
| 53.6 [地址与时间窗](Math/Topos/AddressWindows.lean) | 在小地址范畴中固定地址求值，再取时间窗上的全函数层。二元积比较映射可逆，保持标识的配对与投影复合。 |
| 53.7 [局部作品](Math/Topos/OrbitDescent.lean) | 群作用与限制交换时，交窗同轨等价于两窗可选严格相容代表并粘合。固定右窗代表后，全局同轨由右窗稳定子判定。C–E–G 与 G–E–G 可局部匹配却全局不同轨。 |

### 乐句、配写与演奏

| 编号与证明 | 条件与结论 |
| --- | --- |
| 53.8 [无保留音的编辑](Syntax/Phrase/NoKeep.lean) | 纯删除要求合法起点、零窗长、删除数等于源长且不超预算。一般无保留脚本在两侧消耗、窗口和预算合规时，匹配等价于每次替换的两音确实不同。 |
| 53.9 [花唱与声调](Syntax/Phrase/MelismaTone.lean) | 保序满射下相邻音节的末首端点相邻。首首、末末、末首比较分别与独立的语音升、平、降方向核对。 |
| 53.10 [第三类对位](Syntax/Counterpoint/Cambiata.lean) | 两种方向的五音 *nota cambiata* 均从第二音跳进三度，违反旧 `Weak` 的级进要求。整段许可见 54.3。 |
| 53.11 [工尺与古琴](Syntax/EastAsia/GongcheQin.lean) | 指法列可被枚举当且仅当存在全篇一致的借读表且各次转接合法。同一谱字在不同位置分别可奏时仍可能冲突。 |
| 53.12 [卡纳提克上下行](Math/Global/CarnaticEdges.lean) | 命中母表且上下行各自的有向边均许可，等价于存在遵守禁边的派生音阶实现两列。 |
| 53.13 [合并领答](Syntax/Traditions/MergedResponse.lean) | 延迟唯一当且仅当 `P ⊆ U` 且恰有一个许可延迟使回答覆盖 `U ∖ P` 并包含于 `U`。 |
| 53.14 [连续三音指法](Syntax/Instruments/ThreeNoteWindows.lean) | 按 Parncutt 规则四对所有完整三音窗评分，与[保留最近两音的状态机](Syntax/Instruments/PositionChange.lean)逐项同分，故总分相同。 |
| 53.15 [小数半音](Syntax/Instruments/DecimalTransposition.lean) | 有理半音与整数自然音级坐标上的正逆移调互逆，诱导书写和实音闭音域的双射，并与整数接口一致。 |

## 模型条件

同一条规则在不同版本中可能有不同的输入。下表列出当前声明固定的条件，以及改用其他模型时需明确的选择。

| 领域 | 当前条件 | 改用其他模型时的选择 |
| --- | --- | --- |
| 历史记谱 | [圣咏](Syntax/Global/Chant.lean)与[唱名](Syntax/Global/Solmization.lean)检查给定许可；[有量记谱](Syntax/Global/Mensural.lean)证明所选读法下的时值和替换。 | 按时期与底本确定变音、比例、时值层和分割点。 |
| 功能和声与低音 | [功能语法](Syntax/Harmony/LeadingToneGrammar.lean)在 I、IV、V 之外可选原位 vii°；配音与调区路径另查原事件和相邻列。 | 指定转位和产生式。对照 Durante 与 Fenaroli 时，选取同调、同向的原表和补音约定。 |
| 复调与曲式 | [复调](Syntax/Polyphony/Sources.md)区分第三类五音例外、第五类延留时限及两种双重赋格呈示；[奏鸣曲](Syntax/Form/Rotations.lean)检查五种教学方案。 | 指定连续不协和音、装饰性解决、赋格调性布局和第五型开头合奏的转调许可。 |
| 申克与 GTTM | [层级分析](Syntax/Analysis/Sources.md)分开检查三度线中断、休止和删音。偏好比较固定节拍、分组、中心许可和优先次序。 | 指定其他基本线、候选层级的产生方法和偏好次序。 |
| 节拍与风格 | [节拍](Math/Meter/Sources.md)中部分层要求直接起音、同时或等距；[风格](Syntax/Styles/Sources.md)按给定句界和重音检查。 | 明确相位、切分、跨拍即兴和风格例外的许可。 |
| 各地谱本与演奏 | [东亚](Syntax/EastAsia/Sources.md)与[其他传统](Syntax/Traditions/Sources.md)固定谱字、调弦、分句与落音许可。Rast 删音保留逐音正时值，音节内归约保留每个音节的总格数。 | 选择具体版本的 pathet 落音表、旋法分句、口传装饰和伴奏分声。 |
| 乐器与连续演奏 | [指法与配器](Syntax/Instruments/Sources.md)按候选、转接和校准筛选；演奏时间的误差界依赖导数界或 Lipschitz 条件。 | 指定可同时完成的动作、离拍点和摇摆比的平均方法。 |
| 声场、听觉与信号 | [声学](Math/Sound/Sources.md)规定阻抗、反射衰减、混响过阈与时间掩蔽；[信号处理](Math/Modern/Sources.md)取有限边带、指定采样与有界反馈。 | 改变传播几何、阻抗、衰减函数或边带截断时，重新核对误差界与可辨识条件。 |
| 预期、调性与声群 | [认知与概率](Math/Expectation/Sources.md)固定调性词汇、特征和概率模型。带标记时钟的计数定理依赖强度及联合独立假设。 | 指定支持集、听者反应变量和相关起音、时长的联合分布。 |
| 叙事与跨理论比较 | [叙事](Syntax/Analysis/Narrative.lean)给定指涉和解释惯例；[同谱比较](Syntax/Bridges/Sources.md)固定匹配关系和观察函数。 | 选定感知通道、声部配对及观察保留的属性。 |

## 已知反例

| 问题 | 反例与结论 |
| --- | --- |
| 从半音坐标能恢复哪些记谱信息？ | [enharmonic_loss](Math/Observation.lean) 中的 C♯4 与 D♭4 半音坐标相同，音级相同，字母不同。[reattack](Core/Ties.lean) 中的同音重奏与长音在起音记录上有别。 |
| 音程向量能否确定集合类？ | [ZRelationExists](Math/SetTheory/Basic.lean) 给出向量相同而移调、倒影轨道不同的集合。 |
| Myhill 性质能否推出互素或最大均匀？ | [noncoprime_myhill](Math/Tuning/Myhill.lean) 取模六的位置 0、1、2。一级距有 1、4 两种跨度，二级距有 2、5 两种跨度。音数与周期的最大公因数为 3，一级距的跨度差为 3。 |
| 梅西安七种调式是否穷尽有限移位音集？ | [有限移位分类](Math/Transformational/Messiaen.lean)去掉空集和全集后仍有 15 个移调类。 |
| 局部合法能否推出整体合规？ | [odd_cycle](Syntax/Polyphony/ArcConsistency.lean) 的三个非空候选域通过局部删减却没有共同解。[inner_parts_matter](Syntax/EnsembleChecks.lean) 中两份谱外声部相同，整谱判定不同。 |
| 谐波比何时给出严格局部极小？ | [Sethares](Math/Acoustics/Sethares.lean) 分别展示单分音、宽带和未重合的反例。 |
| 静态观察能否恢复听觉标签？ | [no_static_decoder](Math/Sound/Masking.lean) 中改变延迟而保持静态输入，掩蔽判定随之改变。 |
| 最可能的推导是否产生最可能的乐谱？ | [reversal](Syntax/Bridges/SharedScore.lean) 中多条推导对应同一份谱，合并概率后排序反转。 |
| 底层空函数能否确定变址？ | [Indexed.distinct](Math/Topos/EmptyAddress.lean) 中不同标量同态对应同一空函数。比较箭头时须保留标量同态。 |

## 来源与证据

定理的内核证明、原文来源、谱本版本、录音、语料和人工意见是不同证据层。声明条件应先读 `.lean` 文件，再读对应蓝图和来源手册。构建、公理审计和蓝图引用检查见 [scripts/README.md](scripts/README.md) 与 [Blueprint/README.md](Blueprint/README.md)。

服务复核入口：

- [Services/IO](Services/IO/README.md)：MusicXML、JSON 与 Lean 总谱的交换和回读。
- [Services/Validation](Services/Validation/README.md)：规则集、违规位置和罚分。
- [Services/Synthesis](Services/Synthesis/README.md)：有限候选域、配写、形式证书和模板。
- [Services/Audio](Services/Audio/README.md)、[Services/Media](Services/Media/README.md)：音频、演奏和视频复算。
- [Services/Corpus](Services/Corpus/README.md)：固定语料、原谱审计、作品/听者留出。
- [Services/Formalization](Services/Formalization/README.md)：论文命题覆盖、版本核对和独立审阅记录。

阶段归档：

| 阶段 | 内容 |
| --- | --- |
| [0–5](PHASE1.md#v1) | 记谱、集合、调律、卡农、和弦几何、对位、作曲和原谱核查。 |
| [6–11](PHASE1.md#v2) | 声学、变换网络、曲式、各地传统、演奏和预期的研究目标与实现。 |
| [12–22](PHASE1.md#v3) | 约定理论部分 13/13；原计划 25/32，停止的人工和实证事项保持原记录。 |
| [23–52](PHASE1.md#v4) | 130 个任务编号及其来源、分支理论、跨理论比较和文献核对。 |
| [53](PHASE1.md#v5) | 15 组理论问题的定义域、证明、反例和蓝图。 |
| [54](PHASE1.md#v6) | 14 项调性和声、复调、层级分析和各地传统的已验收证明。 |
