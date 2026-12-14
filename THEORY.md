# Musiclib 全库理论与证明范围

[首页](README.md) · [按领域查结论](#按领域查结论) · [待证命题](#待证命题) · [阶段 53 的证明结果](#阶段-53-的证明结果) · [模型条件](#模型条件) · [已知反例](#已知反例) · [来源与证据](#来源与证据)

[Musiclib](Musiclib.lean) 导入 [Core](Core.lean)、[Math](Math.lean) 和 [Syntax](Syntax.lean)。三份手册分别列出[记谱对象](Core/README.md)、[数学模型](Math/README.md)与[音乐句法](Syntax/README.md)的全部模块。[蓝图](Blueprint/README.md)按证明依赖组织，[服务](Services/README.md)按输入材料和复核方法组织。研究阶段只用于追溯版本与验收记录。

## 按领域查结论

| 研究问题 | 已有结论与关键假设 | 详细入口 |
| --- | --- | --- |
| 同一段音乐有哪些等价写法？ | 叶节点取正时长时，分轨和逐轨解释的总长及发声音符多重集相同。延音和重奏可在同一时段发声，起音记录有别。有限反复可追溯轮次和原位置。 | [记谱与发声](Core/README.md) · [交换格式](Services/IO/README.md) |
| 哪些音集或三和弦能互相变换？ | 十二音级集合按移调和倒影分 224 类；有非零移调周期的集合按移调分 17 类。两个数字所用的集合范围和作用群都不同。大小三和弦另有 P、L、R 与移调、倒影的对偶。 | [集合、音网与 GIS](Math/README.md#集合与变换) |
| 怎样比较律制和音阶？ | 等分律的误差排名取决于目标音程和权重。对最大均匀音阶，音数至少为二时，Myhill 性质等价于音数与周期互素。 | [纯律、等分律与音阶](Math/README.md#律制与音阶) · [历史律表](Math/README.md#各地律制) |
| 一个节奏能否无重无漏地铺满周期？ | 两个因子都无非零周期的 Vuza 卡农最小阶为 72；对每个 `n > 1` 已有分类。击点均匀、周期复归、节拍分组各有独立判据。 | [节奏与节拍](Math/README.md#节奏与节拍) · [证书](scripts/README.md#核对节奏卡农证书) |
| 最短的声部进行是否合规？ | 最短匹配先固定取商关系和代价。加入声部身份、平行进行和解决条件后，要用同一配对逐项复核。 | [和弦空间](Math/README.md#和弦空间) · [声部运动](Syntax/Bridges/Motion.lean) |
| 哪些写法满足和声与复调规则？ | 四部终止、数字低音、五类对位、卡农、赋格分别检查拼写、时值和原事件。给定完备的有限候选域，可以证明域内最优或无解。 | [和声](Syntax/README.md#和声与整谱) · [复调](Syntax/README.md#对位与复调) · [配写](Services/Synthesis/README.md) |
| 乐句与作品结构怎样对应原谱？ | 动机编辑记录音符对应，曲式允许比较分段读法，归约保留原音来源。GTTM 的结构检查和偏好比较分别进行。 | [动机与曲式](Syntax/README.md#旋律与曲式) · [申克与 GTTM](Syntax/README.md#归约与分组) |
| 同一谱字、旋法或周期怎样跨版本对读？ | 工尺谱的共用字可在同一参照下比较音级和八度，尺八可核孔序，散调可追溯段号。旋法另需方向、调弦、转调许可和收束。 | [历史记谱与各地传统](Syntax/README.md#历史记谱与各地传统) · [版本和演奏](Services/Corpus/audit/world/README.md) |
| 从谱面能推到哪些声音和听觉量？ | 分音重合在指定窄带条件下给出粗糙度的严格局部极小。传播模型给出距离和反射的影响，掩蔽检查还需时间间隔、频带和校准。 | [声学与听觉](Math/README.md#声学与听觉) · [乐器与配器](Syntax/README.md#乐器与配器) · [测量](Services/Audio/README.md) |
| 演奏、风格和画面如何对时？ | 保持总时长且延迟非常数的可微变速有加速和减速。摇摆、力度、参数重排、帧对齐和双阈值转场依各自的时间单位及次序检查。 | [演奏与信号](Math/README.md#演奏与信号) · [风格与媒体](Syntax/README.md#风格与媒体) |
| 如何计算调性距离、预测和声群统计？ | 84 个大调和弦语境的距离满足三角不等式。惊奇度、熵和条件分布按支持集计算；起音计数、同时发声数与无序音对数有不同的期望。 | [认知与概率](Math/README.md#认知与概率) · [作品和听者留出](Services/Corpus/README.md#听者刺激和作品留出) |
| 如何从局部作品或观测恢复结构？ | 时间窗交叠一致时可粘合音级赋值。观察值能唯一确定目标属性，当且仅当每组具有相同观察的输入都给出相同属性。 | [音乐拓扑斯](Math/README.md#地址与局部作品) · [同谱比较](Syntax/README.md#搜索与跨理论比较) |

## 待证命题

**53.4 紧群上的三阶相关重构。** 设 `r,s` 是紧 Hausdorff 群上的复可积函数，`r` 在每个连续不可约酉表示上的傅里叶矩阵均可逆。若二者的三阶相关在积 Haar 测度下几乎处处相等，待证明存在同一个 `x`，使 `s(g)=r(xg)` 几乎处处成立。精确命题为 [CompactTriple.Reconstruction](Math/SetTheory/CompactTriple.lean)，原式见 [Kakarala 定理 2](PLAN4-Chapters23-29.md#L198)。

## 阶段 53 的证明结果

[第五版计划](PLAN5.md)记录 15 组问题的原始量词与验收结果。下表列出 14 组完整结果及 53.4 已证的方向。

### 记谱与数学结构

| 对象 | 条件与结论 | 证明 |
| --- | --- | --- |
| 53.1 乐谱回跳 | 发声和静默转换都严格降低同一良基量时，无无限合法轨迹，每个输出可从原位置读回。非出口均可继续时存在通向出口的轨迹。 | [JumpRules](Core/JumpRules.lean) |
| 53.2 循环嵌入 | 从保持且反映循环序的单射构造严格递增提升 `p(j+k)=p(j)+n`。每个 `0≤i<k` 的顺向音程谱等于全部 `span s j i` 的取值集合。 | [spectrum_eq、original_examples](Math/Tuning/CyclicEmbedding.lean) |
| 53.3 良构性 | `k≥2` 时，良构等价于等步长或满足 Myhill 性质。音数与原周期互素时排除等步长。相同起点次序的共同音程词双向保持良构性和 Myhill 性质。 | [生成链](Math/Tuning/GeneratorSpectrum.lean) · [共同词](Math/Tuning/IntervalWord.lean) |
| 53.4 三阶相关 | 左平移保持三阶相关，无需谱可逆条件。左平移 `r(xg)` 的傅里叶矩阵为 `F_r(D) D(x)`。正阶循环群的指示函数另有非零谱下的双向结果。 | [紧群](Math/SetTheory/CompactTriple.lean) · [循环群](Math/SetTheory/Triple.lean) |
| 53.5 唯一和表示 | 在任意有限交换群中，每个元素恰有一个有序和表示，当且仅当两集基数之积等于群阶且每个非平凡特征处两傅里叶系数之积为零。 | [spectral_tiling](Math/SetTheory/AbelianTiling.lean) |
| 53.6 地址与时间窗 | 小地址范畴中固定地址求值，再取时间窗上的全函数层。二元积比较映射可逆，保持标识的配对与投影复合。 | [comparison_iso、identifier_pair](Math/Topos/AddressWindows.lean) |
| 53.7 局部作品 | 群作用与限制交换时，交窗同轨等价于两窗可选严格相容代表并粘合。固定右窗代表后，全局同轨由右窗稳定子判定。C–E–G 与 G–E–G 给出局部匹配、全局不同轨的例子。 | [glue_iff、normalized_iff、different_orbits](Math/Topos/OrbitDescent.lean) |

### 乐句、配写与演奏

| 对象 | 条件与结论 | 证明 |
| --- | --- | --- |
| 53.8 无保留音的编辑 | 纯删除要求合法起点、零窗长、删除数等于源长且不超预算。一般无保留脚本在两侧消耗、窗口和预算合规时，匹配等价于每次替换的两音确实不同。 | [deletion_iff、counted_iff](Syntax/Phrase/NoKeep.lean) |
| 53.9 花唱与声调 | 保序满射下相邻音节的末首端点相邻。首首、末末、末首比较分别与独立的语音升、平、降方向核对。 | [adjacent_iff](Syntax/Phrase/MelismaTone.lean) |
| 53.10 第三类对位 | 两种方向的五音 *nota cambiata* 均从第二音跳进三度，违反旧 `Weak` 的级进要求，须单列许可。 | [no_weak、two_directions](Syntax/Counterpoint/Cambiata.lean) |
| 53.11 工尺与古琴 | 指法列可被枚举当且仅当存在全篇一致的借读表且各次转接合法。同一谱字在不同位置分别可奏时仍可能冲突。 | [solutions_iff、loan_conflict](Syntax/EastAsia/GongcheQin.lean) |
| 53.12 卡纳提克上下行 | 命中母表且上下行各自的有向边均许可，等价于存在遵守禁边的派生音阶实现两列。 | [allowedMothers_iff](Math/Global/CarnaticEdges.lean) |
| 53.13 合并领答 | 延迟唯一当且仅当 `P ⊆ U` 且恰有一个许可延迟使回答覆盖 `U ∖ P` 并包含于 `U`。 | [unique_merged、masked](Syntax/Traditions/MergedResponse.lean) |
| 53.14 连续三音指法 | 按 Parncutt 规则四对所有完整三音窗评分，与保留最近两音的状态机逐项同分，故总分相同。 | [状态](Syntax/Instruments/PositionChange.lean) · [三音窗](Syntax/Instruments/ThreeNoteWindows.lean) |
| 53.15 小数半音 | 有理半音与整数自然音级坐标上的正逆移调互逆，诱导书写和实音闭音域的双射，并与整数接口一致。 | [rangeEquiv](Syntax/Instruments/DecimalTransposition.lean) |

## 模型条件

下表列出现有模型的选择及尚缺的规则。扩大适用范围时，需先说明要采用哪一版规则、哪些输入和哪些可观察量。

| 领域 | 当前范围 | 尚缺的规则或输入 |
| --- | --- | --- |
| 历史记谱 | [圣咏](Syntax/Global/Chant.lean)与[唱名](Syntax/Global/Solmization.lean)检查给定许可；[有量记谱](Syntax/Global/Mensural.lean)证明选定读法后的时值及替换。 | 从时期、上下文和底本自动确定变音、比例、时值层及分割点的许可。 |
| 功能和声与低音教学 | [功能语言](Syntax/Language.lean)的完整刻画使用 I、IV、V；[低音练习](Syntax/Harmony/Sources.md)按给定版本配音。 | 纳入更多功能词汇和产生式，例如 VII；对比 Durante 与 Fenaroli 时还需同调、同向的原表和补音约定。 |
| 复调与曲式 | [对位与复调](Syntax/README.md#对位与复调)采用指定的不协和处理与主题入口；[奏鸣曲](Syntax/Form/Rotations.lean)检查五种教学方案。 | 第三、第五类的更多装饰及不协和许可，同时呈示型双重赋格，第五型开头合奏允许转调的规则。 |
| 申克与 GTTM | [归约与分组](Syntax/README.md#归约与分组)保留原事件、结构和偏好。全曲筛选证书与逐步删音记录分开。 | 更一般的概念休止和中断；分组的分支数、节拍相位、特殊归约、时间跨度规则的许可和偏好交互需指定版本及参数。 |
| 节拍与风格 | [节拍模型](Math/Meter/Sources.md)中部分层要求直接起音、同时或等距；和声节奏可忽略转位及重复。[风格判据](Syntax/Styles/Sources.md)按给定句界和重音检查。 | 放宽起音、相位或分组限制后的判据，跨拍即兴、切分和风格例外的上下文规则。 |
| 各地谱本与演奏 | [东亚](Syntax/EastAsia/Sources.md)与[其他传统](Syntax/Traditions/Sources.md)分别固定谱字、调弦、乐句路径和周期。 | 地方板式和口传装饰，波斯与土耳其旋法的其他路径，爪哇 pathet 的落音条件，拉美伴奏的其他分声与变体。 |
| 乐器与连续演奏 | [指法与配器](Syntax/Instruments/Sources.md)按候选、转接和校准筛选；[演奏时间](Math/README.md#演奏与信号)分别使用正导数、正下界或 Lipschitz 条件。 | 吉他横按、推弦与滑音的联合动作模型；速度相关摇摆比需说明离拍点和平均方法。 |
| 声场、听觉与信号 | [声学](Math/Sound/Sources.md)分开规定共同阻抗、反射衰减、混响过阈、远场及时间掩蔽。[信号处理](Math/Modern/Sources.md)取有限边带、指定采样与有界反馈。 | 变更传播几何、阻抗、衰减函数或边带截断时，须重核误差和可辨识条件。 |
| 预期、调性与声群 | [认知与概率](Math/README.md#认知与概率)固定调性词汇、特征和概率模型。带标记时钟的计数定理依赖强度及联合独立假设。 | 多特征怎样合成听者反应，改变支持集或引入相关起音和时长后的计数规律。 |
| 叙事、符号和跨理论比较 | [叙事](Syntax/Analysis/Narrative.lean)给定指涉和解释惯例；[同谱比较](Syntax/Bridges/Sources.md)固定匹配关系和观察函数。 | 多种惯例和感知通道的对应，四部比较中加入第四声部和弦成员条件，以及不同观察划分之间更一般的比较。 |

## 已知反例

表中每一行都已有例子排除原来的无条件推论。若要进一步研究，可从右栏的附加信息或限制条件开始。

| 被排除的推论 | 反例及保留的结论 |
| --- | --- |
| 键号相同就能恢复同一拼写，或发声相同就能恢复起音 | [enharmonic_loss](Math/Observation.lean) 区分音级和字母；[reattack](Core/Ties.lean) 给出同音重奏与单个长音的分界差异。 |
| 音程向量决定集合类 | [ZRelationExists](Math/SetTheory/Basic.lean) 给出向量相同而移调、倒影轨道不同的集合。比较三阶相关时另有频谱条件。 |
| Myhill 性质推出原周期互素或最大均匀 | [noncoprime_myhill](Math/Tuning/Myhill.lean) 中模六的三个音满足 Myhill 性质，音数和周期有公因数 3，且不满足最大均匀。 |
| 梅西安七种调式穷尽所有非平凡的有限移位音集 | [有限移位分类](Math/Transformational/Messiaen.lean) 计入所有有非零周期的移调类，去掉空集和全集仍有 15 类。 |
| 局部合法就能得到全局配写 | [odd_cycle](Syntax/Polyphony/ArcConsistency.lean) 的三个非空候选域通过局部删减却没有共同解。[inner_parts_matter](Syntax/EnsembleChecks.lean) 则说明外声部相同的两谱可以有不同的四部结论。 |
| 任意谱、任意频带上每个指定谐波比都给出严格局部极小 | [Sethares](Math/Acoustics/Sethares.lean) 分别给出单分音、宽带和未重合的反例。正面定理使用指定核、谱内序号与充分窄带。 |
| 单凭静态观察总能确定听觉标签 | [no_static_decoder](Math/Sound/Masking.lean) 在给定掩蔽模型中改变延迟而保留静态输入；要区分两次结果需要时间信息。 |
| 概率最大的推导一定产生概率最大的乐谱 | [同谱概率](Syntax/Bridges/SharedScore.lean) 的 `reversal` 展示合并多条推导后次序改变。 |
| 相同的底层空函数决定同一变址 | [Indexed.distinct](Math/Topos/EmptyAddress.lean) 给出不同标量同态对应同一空函数的例子。比较箭头时须保留标量同态。 |

## 来源与证据

一条定理可以通过内核检查，同时仍缺原文逐项对读、作品版本或独立判断。核对时先确定要回答哪一种问题。

| 查询内容 | 记录与复核方式 |
| --- | --- |
| 声明成立的精确条件 | 从三份模块手册打开 `.lean` 声明，核对局部变量、类型、假设和结论，再读[蓝图](Blueprint/README.md#读一个条目核对一个证明)及[公理检查](scripts/README.md#检查定理用了哪些公理)。 |
| 原作者的表述和库内改动 | 读[论文覆盖核对](Services/Formalization/README.md#论文覆盖核对)及[七例版本记录](Services/Formalization/README.md#逐项版本核对)。例：对照 Shannon 零熵条件、Sethares 频带、Mazzola 标识方向时，分别核查量词、模型与箭头。 |
| 原谱中的确切位置 | 用[众赞歌审计](Services/Corpus/audit/README.md)区分 371 个编号、350 份源谱和 2,230 对人声。对照[演奏与世界语料](Services/Corpus/audit/world/README.md)时，保留谱本、录音和标注各自的出处及单位。 |
| 模型能否解释测量 | [声源、房间与听者](Services/Audio/README.md)记录校准和留出条件。[视频回放](Services/Media/README.md)记录帧差与频峰。[语料预测](Services/Corpus/README.md)列出作品和听者的分组。 |
| 规则怎样执行 | [IO](Services/IO/README.md) 规定格式回读范围；[Validation](Services/Validation/README.md) 给出违规位置和罚分；[Synthesis](Services/Synthesis/README.md) 区分求解器候选、形式证书与有限域最优性。 |

### 缺少的材料和独立判断

阶段 12–22 的[七项未勾选记录](PLAN3.md#验收范围与记录)保留原验收条件，非理论工作已停止。终止盲审已收 0/100 处；BWV 436 全曲独立读法、逐人呈现日志及研究间样本重叠、曲谱页影与独立传本、同一原片的独立标注仍缺。论文署名意见已收 0/7 例，七例保持 `pending`。其中工尺谱、尺八、散调和 GTTM 已有相应定理或结构检查，见[分项证据](PLAN3.md#分项证据)。

另有原著校勘问题，例如 Neidhardt 五度表、Forte 原书编号、朱载堉卷二异文、指定木卡姆的逐曲节拍和整节 waiata 的逐音配词。这些问题须依据相应页影、谱页和原始转写判定。可查[应钟位权](PLAN4-Zhu.md)、[木卡姆名称](PLAN4-Muqam-Names.md)、[曲数与节拍](PLAN4-Muqam-Check.md)、[音节与旋律](PLAN4-Waiata.md)、[句末配词](PLAN4-Waiata-Text.md)以及[GTTM 规则](PLAN4-GTTM.md)。

### 研究归档

| 范围 | 原问题与证据 |
| --- | --- |
| [阶段 0–5](PLAN.md) | 记谱、集合、调律、卡农、和弦几何、局部作品、对位、作曲与原谱核查。对应蓝图第 1–6 章。 |
| [阶段 6–11](PLAN2-Review.md) | 粗糙度、变换、曲式、各地传统、演奏和预期的原目标与当前实现。对应蓝图第 7–12 章。 |
| [阶段 12–22](PLAN3.md) | 原计划 25/32，约定理论部分 13/13。13.3 的理论结果计入后者，独立全曲分析仍缺。 |
| [阶段 23–52](PLAN4.md) | [130 个任务编号](PLAN4-Index.md)包括 121 项分支研究、5 项跨理论比较和 4 项文献核对。[来源表](PLAN4-Sources.md)限定在这些编号内。 |
| [阶段 53](PLAN5.md) | 15 组理论问题的定义域、证明、反例与[蓝图](Blueprint/src/p5.tex)。 |

第四版原文和具体待核条件可按[音高与循环结构](PLAN4-Chapters23-29.md#最小待证陈述与依赖)、[节拍与句法](PLAN4-Chapters30-38.md#最小待证陈述与依赖)、[谱本与传统](PLAN4-Chapters39-44.md#最小待证陈述与依赖)、[声音与形式语义](PLAN4-Chapters45-50.md#open-statements)回查。各阶段的条目相互复用，验收分母只适用于各自的任务清单。
