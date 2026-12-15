# 文献、取用条款与证明范围（阶段 23–52）

本页是第四版的来源附录。它记录原著、谱本、录音、资料版本、取用条款和原始任务的证明范围；来源缺失、版本未定或仅有转引的情况按原记录保留。当前定理见[理论手册](THEORY.md)，跨阶段对照见[来源与证据](THEORY.md#来源与证据)及[模型条件](THEORY.md#模型条件)，声明依赖见[证明蓝图](Blueprint/README.md)。

[逐项索引](PLAN4-Index.md)从任务编号查结论，[第四版归档](PLAN4.md)查批次和验收。查同一编号时，先读本页的[分册与跨理论关系](#分册与跨理论关系)，再沿固定链接回到原始依据。后续数学推广见[阶段 53](THEORY.md#阶段-53-的证明结果)与[阶段 54](THEORY.md#阶段-54-的证明结果)。

| 资料 | 所含信息 |
| --- | --- |
| [来源范围](#资料范围) · [首批六项](#首批六项) | 术语、坐标原点、运算方向与原著版本的逐条比较 |
| [其他分支初次登记](#其他分支初次登记) · [传统音乐](#传统音乐的文献和模型) | 早期证明及模型的取舍，同一条文可支持不同命题 |
| [本版清单](#本版清单) · [证明范围与开放问题](#证明范围与开放问题) | 以任务原编号去重，分列已证、受限、反例和待证方向 |

旧接口基线为 `86c9d15`，正式模块见[公共入口](Musiclib.lean)，证明标签见[蓝图](Blueprint/src/content.tex)。下列首批六项在提交 [`2c67035`](https://github.com/UynajGI/Musiclib/commit/2c670354e699ccd07f9b108737d9cf15fd3f2de0) 通过 218 验证及 [GitHub Actions 49062751214](https://github.com/UynajGI/Musiclib/actions/runs/49062751214)。其余命题按提交分别登记，现有七份审阅记录沿用原状态。

## 资料范围

给出页码与原句的条目沿用原核对记录。摘要只支持摘要中的陈述，转引注明中间来源，目录与书目用于定位。原定义、谱表和引述规则之外的判据、推广及反例归入库内推论。

例如比较两种音高坐标时，先核对原点与单位，再核对映射能否往返。若文献只列出一张音表，对整类输入成立的结论须另查对应声明。

| 编号 | 原文位置与范围 | 库内对应 |
| --- | --- | --- |
| 23.1 | Meredith（2006），[The ps13 pitch spelling algorithm](https://doi.org/10.1080/09298210600834961)，chromatic 与 morphetic 坐标以 A♮0 为零 | 库内按字母级数、半音的次序，A♮0 为 `(5,21)`。将原坐标 `(chromatic,morphetic)` 写为 `(c,m)`，库内取 `(m+5,c+21)`。双向唯一性由库内坐标定义推出 |
| 26.1 | Mandereau 等（2011），[§1、§3 定义 3.1、3.2、3.4 与 §4](https://doi.org/10.1080/17459737.2011.608819)，自相关、模平方和同距关系 | 取有限循环群与集合上的计数测度。零差也计数，重复差保留重数 |
| 27.1 | Fiore、Noll、Satyendra（2013），[定义 2.1、2.5 及命题 2.4、2.9](https://doi.org/10.1080/17459737.2013.785724) | 采用 `Tᵢ Tⱼ = Tⱼᵢ` 的复合次序，`f(Tᵢ(s)) = T_{φ(i)}(f(s))` 对应 `equivariant_iff` |
| 28.2 | Hall（1935），[On Representatives of Subsets，定理 1](https://math.dartmouth.edu/archive/m38s12/public_html/sources/Hall1935.pdf) | 代表元取目标声部的位置。两侧数量相等时单射给出置换 |
| 30.1 | [MATHS 714 第 3 讲，定理 2](https://www.math.auckland.ac.nz/class714/08-lect03.pdf)，同余式的模数至少为 2 | 周期层还允许周期 1 及空族。`first_joint_after` 与 `least_cycle` 分别给出首解和最小正周期 |
| 33.1 | [Fenaroli 八度规则大编制表](https://musictheory.sites.gettysburg.edu/unit-4-1/the-rule-of-the-octave/)，第 4、6、7 级上行依次为 6/5/3、6/3、6/5/3，下行为 4/2、6/4/3、6/3 | 按选定自然低音和四部配置检查，显式补音沿用库内约定 |
| 36.2 | Lerdahl 与 Jackendoff，[第七章](https://doi.org/10.7551/mitpress/12513.003.0009)、[第九章](https://doi.org/10.7551/mitpress/12513.003.0011)。GWFR 1–5 的二手定位见 [Hamanaka 等所引 1983 年版第 345 页](https://gttm.jp/hamanaka/wp-content/uploads/2016/04/CMA2016-hamanaka.pdf) | 分支投射性允许叶时刻非降。严格内点条件下同一时刻的叶子无需另定先后。分组、节拍与归约的对应规则分列于后表 |
| 38.1 | Lev，[Sums and differences along Hamiltonian cycles](https://doi.org/10.1016/j.disc.2009.03.045)，定理 2 的证明及 RD-path 讨论 | 音列为取遍群元素的路径，末音到首音的差不计入相邻差 |
| 38.2 | [Babbitt《Some Aspects of Twelve-Tone Composition》](https://doi.org/10.1515/9781400841226.38) 讨论十二音作曲。Reich《Music as a Gradual Process》及 Hartenberger《Clapping Music》见[序列与相位来源](Math/Modern/Sources.md#382-序列分组与相位) | 复用 `Serialism.forms` 的 P、I、R、RI 四种行变换。保持分块关系的置换以逆像作用于列。分块作用律、计数判据与同步首返均为库内数学推广 |
| 38.3 | Chowning 的[频率调制合成](https://doi.org/10.17743/jaes.1973.21.7.526)与 Puckette 的[电子音乐教材](https://doi.org/10.1142/6277)。音分网格和采样混叠模型见[来源说明](Math/Modern/Sources.md#383-量化分音与采样) | 每全音四格，0、24 音分同格，25 音分取上格。有限 FM 边带例中 110 Hz 位于 `[0,220)`，330 Hz 在带外。二者相差一个采样率，复指数采样相同 |
| 38.4 | Xenakis《Formalized Music》及 Last 与 Penrose 的泊松过程见[随机音乐与声群](Math/Expectation/Sources.md#随机音乐与声群)。Norris 的 Markov 链书目见[有限状态模型](Math/Modern/Sources.md#384-有限随机过程与声群) | 二状态曲段模型中主段以 1/2 自返、1/4 进入尾声、1/4 当步终止。声群方差推广到平方可积计数。同一非退化随机起音计数复制两次时，总方差为单份的四倍 |
| 38.5 | Puckette 的电子音乐教材和 Smith 的数字音频信号处理资料见[磁带算子来源](Math/Modern/Sources.md#385-磁带与离散信号算子)。Allen 与 Berkley 的卷积背景见[房间响应与混响](Math/Sound/Sources.md#房间响应与混响) | 整数时轴上采用插零伸缩。单位脉冲右移三格后经两倍伸缩落在第六格，先伸缩脉冲再沿用三格延迟则落在第三格。反馈稳定性限正延迟及反馈系数绝对值小于一的递归 |
| 39.1 | [《吕氏春秋·季夏纪·音律》](https://ctext.org/lv-shi-chun-qiu/ji-xia-ji/zhs) 的三分所生与[《後漢書》卷九十一](https://zh.wikisource.org/wiki/後漢書/卷91) 的三生二、三生四及六十律 | 六十律止于南事。超过该范围的步号沿用同一递推 |
| 44.1 | [2010 年论文图 6](https://doi.org/10.21977/d96110016) 的 Capung Gantung 片段展示 polos、sangsi 合成。另据 [Heins（1970）第 114 页注 22](https://doi.org/10.2307/3350625)，所述爪哇皮影戏片段中一个 gong 对应四个 kenong | 逐格互斥是掩码模型的假设。锣周期另行处理 |
| 46.1 | Sethares 的[协和模型](https://sethares.engr.wisc.edu/paperspdf/consonance.pdf)和[频谱与音阶](https://sethares.engr.wisc.edu/paperspdf/specspec97.pdf)讨论分音重合与局部极小 | 对指定核函数、有限正振幅双谱以及充分窄的频带，证明严格局部极小 |

## 首批六项

### 23.1　音名、键号、音级

[Core/Pitch.lean](Core/Pitch.lean) 采用科学音高记号的音名和整数升降量。库内坐标取 C0 的字母位置为 0，C−1 的绝对半音为 0。字母依 C、D、E、F、G、A、B 排列，半音偏移为 0、2、4、5、7、9、11。键号沿 MIDI 方向延伸至全体整数。这里的整数范围和双坐标刻画来自库内定义。

| 定义或方向 | 假设、结论与声明 |
| --- | --- |
| 正向坐标 | 任意整数对 `(d,c)` 经 `ofCoordinates` 再取坐标返回原值，沿用 `diatonic_ofCoordinates`、`chromatic_ofCoordinates` |
| 逆向坐标 | 任意拼写两坐标相同即相等。由 `ext_coordinates`、`ofCoordinates_self` 构造 `SpelledPitch.coordinates` |
| 作用 | 任意起点与终点，由 `applyTo_between` 得存在，由 `between_applyTo` 得唯一，合并为 `unique_between`。`applyTo_comp`、`undo` 处理坐标加法与逆元 |
| 遗忘与反例 | `same_key` 要求半音差为零，`same_class` 要求差为 12 的倍数。`written_examples` 比较 C4 至 C♯4、D♭4，验证负八度、重升及重降。等音无法恢复字母见 [enharmonic_loss](Math/Observation.lean) |

对应蓝图 `thm:written-coordinates`。初稿 `f1d79d7`，坐标消去次序修订 `b391bf2`。事件对齐、谱树及连音链分别留在 23.2–23.4。

### 26.1　有向音程计数与离散傅里叶变换

Mandereau、Ghisi、Amiot、Andreatta、Agon（2011），[Journal of Mathematics and Music 5(2), 83–98](https://doi.org/10.1080/17459737.2011.608819)，§1 图 1 旁的两个四音集及有向计数见[旧版原文记录](Services/Formalization/README.md#论文覆盖核对)。[旧声明](Math/SetTheory/Basic.lean) `directed_tetrachords` 还检查两个集合的移调倒影轨道。下列命题按 [Mathlib v4.34.0 的 ZMod.dft](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/Fourier/ZMod.lean) 固定负指数和未归一化求和。

| 定义或方向 | 假设、结论与声明 |
| --- | --- |
| 计数 | [pairCount_sum、correlation](Math/SetTheory/Fourier.lean) 对任意正模数和有限子集，以 `x`、`x+t` 同在集合中计一次。`correlation_twelve` 用 `directedCount_neg` 对齐端点约定 |
| 正变换 | `dft_correlation` 取 `y=x+t` 重排双和，结果是每个频率的变换模平方 |
| 反演 | `homometric_iff` 的正向利用范数非负，逆向利用 `dft` 的单射性。`spectral_tetrachords` 把两个不同轨道的集合代入。差 0 计 4，差 6 计 2，其余计 1 |
| 同一约定的铺砌 | `dft_convolution` 与 `spectral_cover` 对任意重数 `m`，将逐点覆盖次数恰为 `m` 分成零频的基数乘积 `nm` 和各非零频率的乘积为零 |

对应蓝图 `thm:cyclic-fourier`。初稿 `7928793`。加权自相关与三阶相关重构分别留在 26.3、26.4。

### 30.1　周期层的相位相容

Krebs（1999），*Fantasy Pieces* 第 2 章 22–62 页，见[节拍不协和](Math/Meter/Sources.md#节拍不协和)。原主题涉及分组与位移。以下同余命题由本库的 [Grid、coincidence](Math/Meter/Layers.lean) 推出，每层共享一个整数计时单位，周期为正自然数，相位可负。有限列表可有重复层。

| 方向 | [LayerFamily.lean](Math/Meter/LayerFamily.lean) 的命题 |
| --- | --- |
| 必要与充分 | `joint_iff` 正向将共同击点限制到每对层。逆向用已解层的最小公倍数合并层，借最大公约数对最小公倍数的分配律把逐对相容传到合并后的层 |
| 全解与首解 | 已知共同击点 `u`，`joint_solutions` 将每个解写成与 `u` 同余。`first_joint_after` 从含端点的 `a` 开始取 `a + (u − a) % cycleLength` |
| 周期与失败 | `least_cycle` 只在已有解时断言最小正周期。`three_layers` 给出三层解 `9 + 36ℤ`，将第三相位由 0 改为 1 后，周期 6、9 两层不相容 |

对应蓝图 `thm:layer-family`。初稿 `740c607`。空列表的全体整数均为击点，周期约定为 1。分组树和变速积分留在 30.2、30.4。

### 32.1　功能词汇、中心和全部分析

[Rohrmeier（2011）](https://doi.org/10.1080/17459737.2011.573676) §3.2.1 规则 4–10、§3.3.2 规则 20、22、23 的选取见 [Functional.lean](Syntax/Functional.lean)。TR、SR、DR 对应主、下属、属功能。只选固定大调密集原位 I、IV、V。左右中心沿用有序二叉树，普通归约的定位为 Lerdahl 与 Jackendoff（1983）第 158–159 页 TSRWFR 1、2、3a。下列词形、中心枚举与程序对应为库内推导。

| 阶段 | [Language.lean](Syntax/Language.lean) 的命题 |
| --- | --- |
| 词汇 | `Predominants` 是任意长 IV 串。`Blocks` 的三个构造是空列、前置 I、前置零个或多个 IV 及一个 V。每个极大连续 IV 段后紧接 V，独立 V 允许出现。原规则 23 只取 V 分支 |
| 正向 | 对 `Derives` 归纳。规则 4 把属区接到 I 前，规则 5 将非空下属区接到 V 前，规则 6 允许主区接属区，规则 7 合并同功能区域。所选中心的实际功能由 `head_realizes` 给出 |
| 逆向 | `predominant_iff` 对应 `IV⁺`。`dominant_iff` 对应非空的 `IV* V` 块串。`tonic_iff` 对应 `Blocks` 且含 I。分出首个 I，先把前部属区解决到 I，再逐块附加剩余的主或属材料 |
| 枚举 | `trees` 以列长为递减深度界，在每个非空二分处取左右子树、左右中心。`mem_analyses` 用 [recognize_iff](Syntax/Grammar.lean) 筛选，给出任意树入选与表层、功能推导两条件的双向关系。`parses_iff` 连接存在性与词形 |
| 实例 | `analyses_examples` 逐一检查空列、IV–I、I–I 和 IV–V–I。I–I 保留两个中心。次属、转位和变格终止留在 32.2 |

对应蓝图 `thm:functional-language`。枚举初稿 `8daabd4`，语言判据 `57e8ac6`。

### 39.1　三分损益与八度等价

[律名、宫调名与律高](Math/Global/Sources.md#律名宫调名与律高) 中《後漢書》卷九十一《律曆上》提供六十律名次序。索引 0 是黄钟，11 是中吕，12 是执始。管长初值 1，按 `pipeStep` 乘 `2/3` 或 `4/3`。将相生递推延至任意自然步并取倒数是库内模型，步号 60 已超出六十律表。

| 方向 | [Chinese.lean](Math/Global/Chinese.lean) 的命题 |
| --- | --- |
| 必要 | `pythagorean` 给出每一步的五度幂及折合八度因子。若两步的频率比为 `2^k`，消去因子后由 [three_two_independent](Math/Tuning/Basic.lean) 得步号相同，再得 `k=0` |
| 充分与边界 | `octave_ratio` 逆向取同一步之比。`octave_equiv_iff` 消去 `k`。`jingfang_octaves` 限制到 `Fin 60`，`jingfang_distinct` 取 `k=0`。`octave_examples` 比较 0、12、60 步。十二步的精确音差另见 `zhonglu_comma` |

对应蓝图 `thm:pipe-octaves`。初稿 `f1d79d7`。《律吕精义》的截位文本和近似误差留在 39.2。

### 49.1　标识像、锥腿与相容族

沿用[原文版本对照](Services/Formalization/README.md#音乐拓扑斯的定义与证明)。Mazzola 2001 年稿 §2.2 第 13–15 页、2004 年论文集 52–53 页的 identifier 由形式空间指向框架。固定地址的协调图见 Mazzola 与 Andreatta（2007）第 40 页。[2002 年专著](https://doi.org/10.1007/978-3-0348-8141-8)第 6 章已核第 62–64、86 页，另核附录 E.3 第 1090–1091 页，详见[版本及命题对照](Math/Topos/Sources.md)。其余页仅作目录定位。以下命题在 [Presentation](Math/Topos/Coordination.lean) 的小范畴和具名族模型内陈述。

| 方向 | [CoordinationImage.lean](Math/Topos/CoordinationImage.lean) 的命题 |
| --- | --- |
| 必要 | `injective_iff` 给两个标识像点选择同名原对象。所有坐标相等由 `Family.ext` 得具名族相等，观察单射推出原对象相等 |
| 充分 | 两个具名观察族相等时，名称相同且各坐标逐点相等。先由 `coordinatesAt` 在 `imageAt` 上单射得标识值相等，再由 `identifier.faithful` 恢复对象。`unique_on_image` 给每个可实现族的唯一性 |
| 满射与严格性 | `surjective_iff` 要求每个相容族都满足 `Realizable`。`SingleLeg.strict` 用单对象离散范畴与常值预层，把 `Fin 2` 嵌入 `Fin 3` 的 0、1。腿取值 0、1、1，观察双射，框架坐标 1、2 却有相同观察 |

对应蓝图 `thm:image-recovery`。初稿 `5359997`。模地址范畴、递归形式和局部下降分别留在 49.2、49.5、49.6。

## 第二批五项

以下五项在提交 [`e2b6559`](https://github.com/UynajGI/Musiclib/commit/e2b65591f2e40a7871704f8fc8ef1f6d24a7a2f7) 通过 218 验证及 [GitHub Actions 49064969295](https://github.com/UynajGI/Musiclib/actions/runs/49064969295)。

| 编号及初稿 | 定理与依赖 | 范围与边界 |
| --- | --- | --- |
| 24.1 `6247582` | [temperament_kernel、steps_kernel](Math/Tuning/FiveLimit.lean) 通过核商与像的线性等价及整数模的秩公式证明 | 任意有限输入素数坐标、任意整数输出坐标。非零系数使三元步数映射的像秩为一，核秩为二。全零映射的核为整个输入模 |
| 28.2 `24d193e` | [minDist_iff_hall、unison_tritone](Math/Geometry/Matching.lean) 将逐声部位移与最大范数的匹配最小值联系起来 | 非负阈值包括空配置的零距离。两个 0 到 0、6 在阈值小于 6 时失败，等于 6 时成功 |
| 29.2 `24d193e` | [tiling_iff_convolution、spectral_tiling、tiling_examples](Math/SetTheory/Fourier.lean) 将 [Tiling](Math/Rhythm/Vuza.lean) 与 `spectral_cover` 的重数一对应 | 由 `x` 还原唯一候选 `(x,t−x)`。模 4 的 `{0,1}` 分别与 `{0,2}`、全集、自身得到单覆盖、二重覆盖、漏点 |
| 38.1 `24d193e` | [complete_iff、last_interval、complete_twelve、odd_seven](Math/Transformational/AllIntervals.lean) 对相邻差补零求和，用取负置换证明末首差等于自身的相反数 | 阶数大于一时，首尾互异使该差非零，故阶数为偶数且差的代表元为阶数的一半。七音失败，十二音回到 `AllInterval` |
| 46.1 `0c96fe2` | [wide_band_counterexample、unaligned_counterexample](Math/Acoustics/Sethares.lean) 在两例中按给定核精确求右导数并证明为负 | 频率与振幅取 `(1,1),(3,2)` 对 `(1,1)`，比率 1、`k=log(4/3)` 时重合处失去严格局部极小。两个 `(1,1)` 的比率取 3 时无重合，对每个 `k>log 2` 也失去严格局部极小 |

## 第三批两项

以下两项在提交 [`fb05fbf`](https://github.com/UynajGI/Musiclib/commit/fb05fbfbf1a0202ccea86b91ae49b3d1cf4be071) 通过 218 验证及 [GitHub Actions 49067381675](https://github.com/UynajGI/Musiclib/actions/runs/49067381675)。两项对应蓝图 `thm:timed-structure`。

| 编号及初稿 | 定理与依赖 | 范围与边界 |
| --- | --- | --- |
| 23.2 `4736b71` | 依据 [timeline、align](Syntax/RuleSet.lean) 的半开区间约定。[ordered、mem_align、pairs_nodup](Syntax/Alignment.lean) 从有序且不重叠的事件表推出正长交集的充要条件和索引对无重复 | 允许空声部、休止、同拍结束、零时值和不等长结尾。`sweep_examples` 保留索引对 `(1,0)`、`(2,1)` |
| 23.3 `88a6b9b`、`bc12234` | 比较[谱树解释](Core/ScoreTree.lean)与[逐轨解释](Core/AlgebraicScore.lean)。[notes_separate、notes_trackwise、same_sound、Equivalent.combine](Core/Sounding.lean) 由谱树递归和起音平移证明 | 时值映射取正值。保留总时长与含拼写、起音和时长的多重集，忽略休止和轨号。`two_tracks` 用顺序相邻两音区分轨号，等价在顺序、并行组合下保持 |

## 第四批七项

以下七项在提交 [`cea07b9`](https://github.com/UynajGI/Musiclib/commit/cea07b95d1f6eb6fc1d237610e0dae0c5b80f232) 通过 218 整库审计及 [GitHub Actions 49069722224](https://github.com/UynajGI/Musiclib/actions/runs/49069722224) 构建与部署。下表与[逐项对照](PLAN4-Index.md)同编号，原始提交和证明范围见后续各行。

| 编号 | 来源与范围 | 蓝图 |
| --- | --- | --- |
| 26.3 | 按 26.1 的有向差计数，整数权、补权及补集异轨例为库内推广 | `thm:weighted-complement` |
| 27.1 | Fiore、Noll、Satyendra 的保音程映射，复合次序见本文资料范围。取逆转换为左作用 | `thm:gis-action` |
| 28.3 | 周期为 12 的音级圆，置换商上的最大范数与总位移。两条三全音最短弧和二声部参数族为库内例 | `thm:max-geodesic` |
| 30.4 | [Desain、Honing（1993）](https://doi.org/10.1080/07494469300640081) 的时间映射与速度倒数积分。库中直接对每拍秒数积分，另用正跳跃表示停顿 | `thm:seconds-inverse` |
| 31.1 | Hutchinson 第 11 章的移调、节奏扩大与缩小。书写坐标和时值比例的充要条件由库内推导 | `thm:phrase-proportion` |
| 31.4 | [Zhang、Cross，第 304 页 Transition of notes](https://doi.org/10.1080/09298215.2021.1974490) 的 I-I、E-E、E-I 分别比较相邻花唱组的首音与首音、末音与末音、末音与首音。库内 `Tone` 比较同一音节内的相邻音 | `thm:lyric-underlay` |
| 33.1 | 固定 Fenaroli 版本与自然低音。各级配置的可实现性和两表共同配置的判据为库内推导 | `thm:partimento-intersection` |

## 第五批三项

以下三项在提交 [`ea55f44`](https://github.com/UynajGI/Musiclib/commit/ea55f4479f5479a0bb13af8e0d1f47e3204ba492) 通过 218 整库审计及 [GitHub Actions 49071808952](https://github.com/UynajGI/Musiclib/actions/runs/49071808952) 构建与部署。下表列明各自的假设，详细声明与反例见[逐项对照](PLAN4-Index.md)。

| 编号 | 来源与范围 | 蓝图 |
| --- | --- | --- |
| 47.3 | [乐器与频带模型](Syntax/Instruments/Sources.md) 中每条声部按时间顺排，音内自然数权重恒定。起音判据适用于任意自然数余量。推导无掩蔽另要求余量至少为一，且主音活跃的每个时刻均满足阈上条件、主音尺度与伴奏带内功率校准 | `thm:onset-margin` |
| 49.4 | [Mathlib 预层指数](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Monoidal/Closed/FunctorToTypes.lean)与[子对象分类子](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Topos/Sheaf.lean)。离散底上任意预层逐窗取幂再层化，得到逐点子集族。谢尔宾斯基空间整体截面的三对二、离散底整体截面的等价均取终对象 | `thm:power-classifier` |
| 50.1 | [Walton、Richardson、Chemero 2014 图 1](https://doi.org/10.4018/ijsss.2014070102) 区分生成与接受。解码只定义在合规来源的痕迹像上。引入语境令可能意图集合缩小或不变。接受者解释与意图逐一相符还要求每个可实现痕迹有解释 | `thm:intention-decoder`、`thm:reception` |

## 第六批九项

提交 [`77cf745`](https://github.com/UynajGI/Musiclib/commit/77cf745ce1d9bcaccd93cbb1a314db52194c541c) 通过 218 整库审计和 [GitHub Actions 49075186740](https://github.com/UynajGI/Musiclib/actions/runs/49075186740) 构建与部署。以下列出逐项验收范围。来源表保留具体章节、公式与库内推导的对应。

| 编号 | 来源与范围 | 蓝图 |
| --- | --- | --- |
| 24.2 | 整数音差表的列张成、饱和化和商模挠元按 Mathlib 整数模定义。只列入两倍自然音差向量时，原向量在商中有二阶挠元 | `thm:comma-saturation` |
| 24.3 | 任意周期比大于一，单个正频率比取对数。有限候选的两项代价允许权重同时为零。无界情形取所有正分母 | `thm:nearest-period` |
| 24.4 | 库内毕达哥拉斯律和三分之一音差中全音律分别固定十一个五度。Neidhardt 一号良律取 Farup 式 (13)。四个五度均分偏差是自拟取等例。和声网络的零漂移另取实数边标签 | `thm:fifth-drift` |
| 25.1 | 正模数时截取可从任意起点开始。比较最小反例限定至少两音。引理 7.1 的互素条件仅对照下表所取 Harasim 等 2020 在线稿。归约后互素与原音阶互素分别处理 | `thm:generated-step`、`thm:scale-comparison`、`thm:myhill-generator` |
| 25.2 | 以主音归一化后按移调分类，$k$ 个音按最小正步长周期 $d$ 给出 $d$ 种调式。模十二另以 {0,1,6,7} 对照历史七种 | `thm:mode-count` |
| 26.4 | Kakarala 作者稿定理 2 的有限循环群情形。仅第一个集合要求处处非零谱。含谱零点时给出相位延拓判据和三阶相同而非平移的六音集 | `thm:triple-recovery`、`thm:triple-zeros` |
| 29.1 | Morrill 推论 4.2 对读最短周期。平移稳定子阶与任意最大均匀音阶的旋转对应为库内推导，空支集及全支集单列 | `thm:weighted-periods`、`thm:scale-rotation` |
| 29.3 | 按 Jedrzejewski 所列变换比较铺砌对。模 16 两组等基数异轨例都含周期因子 {0,4,8,12} | `thm:tiling-orbits` |
| 29.4 | 由本库卷积与谱铺砌判据推导。模 6 的替换改变非周期性，模 8 的三个因子两两不重叠却无法唯一覆盖 | `thm:tiling-replacement` |

## 第七批七项

提交 [`5ced65f`](https://github.com/UynajGI/Musiclib/commit/5ced65f6ef14afbe37e5dd1db4c8df22a28b1241) 通过 218 整库审计和 [GitHub Actions 49079991452](https://github.com/UynajGI/Musiclib/actions/runs/49079991452) 构建与部署。下表按原文位置和库内假设区分各项结论。具体版本、源码及反例见后文同编号条目。

| 编号 | 来源与范围 | 蓝图 |
| --- | --- | --- |
| 23.4 | MusicXML 4.0 模式第 3250–3252、3270、4896–4900、5162、5653–5661 行。反复限制为有限嵌套的一二房。展开后按指定链合并，比较逐时发声、起音和重数。短倚音向后音借时 | `thm:ties-repeats` |
| 31.3 | Open Music Theory《Embellishing Tones》第 10、16、34、58 行及库内回音规则。C、D、E、F 经局部删除得到 C、E、F 与 C、D、F 两条不可再删的骨干。复调删除只处理两端稳定的分析切片 | `thm:ornament-cut`、`thm:ornament-slices` |
| 33.2 | 同教材《Thoroughbass Figures》第 29–31、37–39、49–60 行及《Basso Continuo》第 16–21、25–28 行。任意上声部数，固定低音和有限候选域。跨拍持续另给四部谱中的见证声部 | `thm:figured-settings` |
| 34.2 | 库内交换、经过处理与平行规则。八度、大十度、纯十二度及整数半音交换与移调按各次前缀检验，中途交叉和三声部缺音分别给例 | `thm:repeated-exchange` |
| 34.3 | 《Composing Canons》的严格模仿及库内扩展。等间隔卡农取全体正长交集。任意入口族要求非空、实际匹配和正时值比。书写与音级闭合另要求首音时长为正，时间相位单独判定 | `thm:theme-transfer`、`thm:proportional-canon` |
| 34.4 | Goetschius 第十五章 §161、165、167。答题取库内属音规则，入口检查音高拼写、时值及全谱条件。多重赋格取依次呈示、插部和异声部同步再现 | `thm:theme-transfer`、`thm:fugue-entries` |
| 34.5 | Freuder 1982 §4 定理 3 与 Cooper、Živný 2017 摘要及弧一致性定义。有限森林按秩延拓。窗口以可续接集合判定该保留的历史信息，三音规则保留末两音。Mackworth 1977 仅作书目定位 | `thm:forest-ac`、`thm:window-splice` |

## 第八批七项

提交 [`39d2d54`](https://github.com/UynajGI/Musiclib/commit/39d2d54f308f5c39760cdbf515ccb42ae60445c5) 通过 218 整库审计和 [GitHub Actions 49082441942](https://github.com/UynajGI/Musiclib/actions/runs/49082441942) 构建与部署。后文列原文位置及库内模型的假设。

| 编号 | 来源与范围 | 蓝图 |
| --- | --- | --- |
| 34.1 | 据 Open Music Theory 各类对位与 Herremans、Sörensen 表 1、A.8 选取练习规则。六项硬性规则和权重一的跳进软项分开。冲突按两声部所查事件闭区间长度之和取最短，空证据长度零。Fux 原著未逐页核对 | `thm:species-valid`、`thm:species-conflict` |
| 45.2 | 有限非空正整数阶的原始频率支集。给定正候选下界时逐分音只需检查有限个整数阶，误差为零恢复精确谐波拟合 | `thm:harmonic-gcd` |
| 45.3 | 共同正阻抗、同一非空采样窗及面积下，强度相加要求乘积和为零。声级按正均方根压力比计算。频谱描述量按平方振幅加权，对照 Peeters 等 §III.B.2 | `thm:pressure-sum`、`thm:spectrum-gain` |
| 45.4 | 库内因果路径有独立方向增益，有限路径给卷积等式。无穷反射另需输入有界、增益按几何级数衰减。扩散场按能量降至初值的百万分之一计时 | `thm:ray-response` |
| 46.2 | 对照 Parncutt 等 §3.2.4–5 与 Cousineau 等图 1B 前的讨论。有限谱在正紧区间取极值，共同周期要求频率比为正有理数。双重级数的统一尾界要求两列振幅各自可和 | `thm:interval-criteria`、`thm:spectral-tail` |
| 46.3 | 参照 Moore §2(a) 的功率谱模型，库内选择含端点的矩形频带、功率平方根与双向时间衰减。单独增强掩蔽音保持掩蔽，固定静听阈值时共同增益可改变判定 | `thm:temporal-masking` |
| 46.4 | 双耳线索对照 Shinn-Cunningham 等式 (2)，起音效应对照 Hukin、Darwin 讨论首段。分开处理最大公约频率、方向域上单射、实际源起音单射和保持重数的两帧连接 | `thm:sound-identification`、`thm:stream-crossing` |

## 其他分支初次登记

这里按初次选取的规则记录模型范围。部分证明后来扩充，采用的最终声明可按[原编号](PLAN4-Index.md)核对。声学与认知条目的参数随模型给出。

### 记谱、律制、音阶和历史记谱

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 23.4 | W3C [MusicXML 4.0](https://github.com/w3c/musicxml/blob/v4.0/schema/musicxml.xsd) 第 3250–3252、3270 行给房尾轮次和反复方向。4896–4900 行列倚音借时方式。5162、5653–5661 行区分发声 `tie` 与记谱 `tied`，`time-only` 可限定反复轮次 | [Passage.expand_length、read_position、body_twice、tied_play](Core/Repeats.lean) 取有限嵌套，共同段奏两次，一二房各奏一次。展开后指定[连音链](Core/Ties.lean)，`normal_form`、`unique_normal`、`sound_preserved` 保证正时值同拼写块内逐次合并得到唯一结果且逐时发声相同。`reattack` 区分连续发声、重奏与多重集。提交 `c7dcd34`、`f562f60`、`265a8f5` | [short_grace_iff、borrowed_boundary](Syntax/Phrase/Ornament.lean) 取相邻音高，从后音借严格小于一半的正份额。事件语义只处理上述反复结构，任意回跳另需终止条件 |
| 24.1 | [五限纯律与素数赋值](Math/Tuning/Basic.lean)，库内整数格 | [steps_image、kernel_saturated、syntonic_steps](Math/Tuning/FiveLimit.lean) 给三整数系数的像、任意到整数的加法同态核饱和性及 81/80 条件 | 非零向量的核秩和多生成元映射 |
| 24.2 | [五限指数向量](Math/Tuning/Commas.lean)及 Mathlib 的整数矩阵、商模、挠子模 | [mem_saturation、matrix_saturation、kill_columns、change_coordinates、quotient_torsion_free_iff](Math/Tuning/Temperament.lean) 取商映射下挠元的原像，证明整数换基保持音差张成与饱和性。提交 `c490593`、`5db4322` | `doubled_comma` 取 81/80 的向量 u，仅列 2u 时商模中 u 的像阶为二。`rational_span_double` 在有理向量空间给二者张成相同 |
| 24.3 | [最近步与能量](Math/Tuning/EqualTemperament.lean)及 Mathlib 的 `abs_sub_round`、`round_le` | [period_step、two_closest、weight_interval_iff、weight_cover、energy_interval、weight_tie](Math/Tuning/Approximation.lean) 保留闭区间端点，有限非空候选覆盖全部非负权重。`optimal_iff` 与 `energy_optimal` 在 α>0 时令 t=β/α，α=0<β 时取第二项最小者，双零时全体并列。`boundary_weights` 检验两条坐标轴与原点。初稿 `b8942bd` | `errors_glb`、`errors_least_iff`、`fifth_unattained` 取所有正整数分母，单一对数音程的误差下确界为零，纯五度不能取到 |
| 24.4 | [毕达哥拉斯音差与三分之一音差中全音五度](Math/Tuning/Commas.lean)及[根路径输运](Math/Transformational/Holonomy.lean) | [closes_iff、pythagorean_meantone、remaining_bound、spread_optimal、drift_free_iff](Math/Tuning/Fifths.lean) 以实数音高差记录边标签，选定根路径后每条边构成的回路误差和同时为零，恰好可赋全局音高。提交 `7bbb73a`、`dd526f0` | `four_adjusted` 为自拟良律配置，四个相邻五度均分负的毕达哥拉斯音差，其余八个纯律 |
| 24.4 良律 | Ivar Farup（2014），[Constructing an optimal circulating temperament based on a set of musical requirements](https://doi.org/10.1080/17459737.2013.847978)，*Journal of Mathematics and Music* 8(1)，25–39。§2.1 第 26 页式 (1) 和 §2.2 第 28–30 页式 (13) | [neidhardt_amounts、neidhardt_closes](Math/Tuning/Fifths.lean) 采用 Farup 的 Neidhardt 一号良律。上行五度从 C=0、G=1 起算，窄为负。毕达哥拉斯音差记为 P，0–3 号各为 −P/6，4、5、8、9 号各为 −P/12 | 6、7、10、11 号为纯五度，偏差总和为 −P。向量以八度为单位 |
| 25.1 | Carey 与 Clampitt 的良构音阶研究及 Clough 与 Douthett 的最大均匀集研究，书目见[索引](PLAN4-Index.md) | [generated_injective](Math/Tuning/FiveLimit.lean) 刻画任意起点的前 k 项互异。[cyclic_neighbor、dense_even、small_wellFormed、pair_properties、four_six、filled_pair](Math/Tuning/Comparison.lean) 给循环后继、稠密条件和三组反例。提交 `17df610` | 最小模数的比较限定至少两音。良构按固定级距和固定半音步长遍历定义 |
| 25.1 Myhill 条件 | Harasim、Schmidt、Rohrmeier，[Axiomatic scale theory](https://doi.org/10.1080/17459737.2019.1696899) 2020 在线稿定义 2.3、5.1、5.3、5.5、5.7，§7 定义 7.2、引理 7.3、7.5、定理 7.6 | [reduce_steps、Rescaled.myhill、myhill_reduced_even、wellFormed_of_myhill](Math/Tuning/Myhill.lean) 以 1 和 2 记录小步和大步的累积位置。归约后音阶最大均匀且两个基数互素，[integer_generator](Math/Tuning/Scale.lean) 给可还原的整数生成链。提交 `abb3c03` | 所取稿引理 7.1 写作 “A scale that has Myhill's property fulfills gcd(c,d)=1.” 库内良构按生成链定义。`noncoprime_myhill` 给原音阶模 4 的 {0,1} 和模 6 的 {0,1,2}，后者一级距大小 1、4 的重数分别为 2、1，均值为 2，二级距大小为 2、5，两基数公因数为 3 |
| 25.2 | [循环音阶](Math/Tuning/Scale.lean)、[平移稳定子](Math/Rhythm/Vuza.lean)、[历史七种的掩码与轨道表](Math/Transformational/Messiaen.lean)及 Mathlib `Function.minimalPeriod` | [mode_eq、gap_iff、gap_least、mode_count、stabilizer_count、limited_iff](Math/Tuning/Modes.lean) 先在一个周期内用严格单调性恢复音程序列，再按最小正周期计数。提交 `fb69a3a`、`bb01134` | 全音阶、八音阶和大调分别有 1、2、7 种调式。额外集合 {0,1,6,7} 有 2 种，稳定子为 {0,6}。`inversion_distinct` 说明大三和弦原位主音及其倒影按移调可分 |
| 25.3 原典 | Aristoxenus《和声学原理》，Henry S. Macran 校本 *The Harmonics of Aristoxenus*，Oxford 1902，[卷三第 149 页约第 15–20 行](https://github.com/OpenGreekAndLatin/First1KGreek/blob/ed91552c52530c8f5a3ddf2dd767e899372a804c/data/tlg0088/tlg001/tlg0088.tlg001.1st1K-grc1.xml#L2168-L2175) | 原文取相继且同形的两个四音列（ὁμοίων κατὰ σχῆμα）。接合时共享边界音（φθόγγος ἀνὰ μέσον κοινός），分离时中间隔一全音（τόνος ᾖ ἀνὰ μέσον） | 库内 `bridge` 分别给空步列和一个全音。`span` 将两列推广至任意有限个相继的四音列，允许各列内部划分不同 |
| 25.3 四音列 | C. F. Abdy Williams，[Ancient Greek Music](https://doi.org/10.1093/jrma/24.1.125)，第 125–144 页，开篇讨论共用端点与分隔全音，文末在 Mese 上下对照 E F G A、A B C D 和 E F G A、B C D E | [四音列](Math/Global/Greek.lean)以三个上行正有理频率比表示，接合共用端点，分离插入 9/8。各列跨度的乘积再乘 9/8 的分离次数幂即复合跨度 | 库内按毕达哥拉斯比值取 9/8 和 256/243，外框为 4/3 时，较小一步恰有三种位置。任意两列的外框均为 4/3 时，接合得 16/9，分离得 2 |
| 25.3 教会调式 | Parncutt，[Pitch-class prevalence in plainchant](https://doi.org/10.1080/09298215.2019.1642360) 在线稿第 2 页，四个终止音、正变两格的音域和常见吟诵音。Cornelissen 等[第 1 节](https://doi.org/10.1145/3424911.3425514)讨论圣咏与诗篇吟诵音。Guido《Micrologus》原文待核 | [圣咏](Syntax/Global/Chant.lean)以终止音为零，允许正格向下和变格向上扩展，吟诵音依终止音与正变格外给。另设仅用自然音或兼许降 B 两种条件 | 库内基础表将常见五度、三度取为固定吟诵音，正格范围 [0,7]，变格 [−3,4]。无指定吟诵音且落在共同音域 [0,4] 时，两格在终止音与变音均合规的前提下同时可行 |
| 25.4 转唱原文 | 十三世纪佚名 *De plana musica breve compendium*，André Gilles 编，*Musica disciplina* 43（1989），第 39–51 页。[Thesaurus Musicarum Latinarum 录文第 139、144、146–147 行](https://github.com/ahankinson/thesaurus-musicarum/blob/d78803e637ab44e7cacae37fd12480de4ef323a8/tml-source/tei/ANODMP.xml#L139-L147) | C、F、G 上的 ut 分别属自然、软、硬六声音阶。第 45 页 *De mutationibus* 要求两个不同唱名在同一谱位同一音高上转换（“sub eodem signo et eodem sono”） | 原文 G sol re ut 有三个唱名，互换有六种方向。若把保留原唱名的三种情况一并计入，共九对前后状态，只有六对发生转唱 |
| 25.4 转唱与变音 | Johannes Cochlaeus，*Tetrachordum musices*，Nürnberg 1514，第二篇第八章，f. Bvv，[录文第 124–126 行](https://github.com/ahankinson/thesaurus-musicarum/blob/d78803e637ab44e7cacae37fd12480de4ef323a8/tml-source/tei/COCTET2.xml#L124-L126) | 第 125 行将转唱定义为同一谱位上的同音转换（“in eadem claue vnisona variatio”）。第 126 行指出 B-fa 与 B-mi 音高不同，不能直接转唱 | `spelling` 以软六声音阶的 fa 对应 B♭4、硬六声音阶的 mi 对应 B4。八度和半音坐标采用库内约定 |
| 25.4 唱名 | Sultanova、Bariseri（2012），[Guido 与赞美诗行首唱名](https://doi.org/10.1016/j.sbspro.2012.05.491)。Ijzerman（2024）[摘要](https://doi.org/10.11116/mta.11.1.1)提及音域、六声音阶、圭多手与唱名 | [唱名路径](Syntax/Global/Solmization.lean)仅取 C4、F4、G4 起的三个六声音阶，依次移 0、2、4、5、7、9 半音并逐次变换字母。后一个音所选的六声音阶须同时含前一音。沿用原音阶无需转唱，换音阶时在前一音转唱 | 空谱有一个空解。C4 D4 E4 只有一解，B♭4 B4 无解。G4 A4 G4 的三个音各可选三种六声音阶，包含沿用原音阶的情况，共有 27 条全谱路径 |
| 25.4 有量记谱 | MEI Guidelines 固定版 [05-mensural.xml 第 96–97、147–178、189、199、231–232、270 行](https://github.com/music-encoding/music-encoding/blob/9b0a3fe437eba210e542632efcf136503365687a/source/docs/05-mensural.xml#L96)，[MEI.mensural.xml 第 219–224 行](https://github.com/music-encoding/music-encoding/blob/9b0a3fe437eba210e542632efcf136503365687a/source/modules/MEI.mensural.xml#L219) | [有量记谱](Syntax/Global/Mensural.lean)对 maxima 至 minima 的四层逐一取二分或三分。比例取 numbase/num，保留作用层级。给定分割和时值解释后，按同一比例展开相邻层级保持拍组总长。原文另分时代和适用层级 | 在 modus minor 三分时，longa、brevis、brevis、longa 无分割点得 3、1、2、3 个 brevis，有分割点得 2、1、1、2。另按 5/6 将六个 semibreves 减至五个，按 2/3 将三个 breves 减至两个 |

### 集合、变换、声部进行与卡农

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 26.2 | [Forte 类](Math/SetTheory/Forte.lean) 采用十二音级移调倒影群。Mathlib 的 [Burnside 引理](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/GroupTheory/GroupAction/Quotient.lean#L268) 应用于固定基数的子集 | [canonical_iff、classification_complete、classification_count](Math/SetTheory/Orbits.lean) 对任意等价关系取最小编号。[fixed_count、burnside、all_sizes](Math/SetTheory/Cardinality.lean) 按置换循环长度递推固定集数。[catalog、classification_card](Math/SetTheory/Numbering.lean) 证明规范代表集合与轨道商双射，按基数 0 至 12 得 1、1、6、12、29、38、50、38、29、12、6、1、1 类 | 计数共 224 类，含空集。倒影可交换大小三和弦，乘五可把半音送至纯四度并改变逐差计数。空集、全集、增三和弦分别参见 [orbit_examples](Math/SetTheory/Orbits.lean) |
| 26.2 编号 | [Nuño，A detailed list and a periodic table of set classes](https://doi.org/10.1080/17459737.2020.1775902) `2 区分规范排列，`5 述 Forte 编号按基数、音程向量递减排列，Z 对的另一成员后置。附录 2 另按音程与三音等向量排列，末表 a–n 对照有向类型。Forte（1973）原书附表本批未取得 | [unique、equal_iff、same_orbit、complement_iff](Math/SetTheory/Orders.lean) 对照两种最小跨度排列。[serial_iff、serial_inj_iff、consecutive](Math/SetTheory/Numbering.lean) 基于给定后置标志证明同基数表无重号当且仅当同向量的不同成员被分到两组，此时恰好覆盖 1 至表长 | [music21 v9.7.1 第 151、152 行](https://github.com/cuthbertLab/music21/blob/v9.7.1/music21/chord/tables.py#L151-L152) 中 4-10 的 0235 按升序元组字典序排在 4-11 的 0135 之后，按音程向量递减排在之前。第 156、170 行的 4-Z15 和 4-Z29 向量相同。第 196、301 行 5-20 和 7-20 互补，第 224、257 行 6-Z3 与 6-Z36 互补且异轨 |
| 26.2 软件表 | [music21 v9.7.1 第 117–392 行](https://github.com/cuthbertLab/music21/blob/v9.7.1/music21/chord/tables.py#L117-L392) 取组内 t 后序号、首个音级元组、六项向量及 Z 伙伴序号。表格复核独立于 Lean 定理 | 枚举 4095 个非空集，对每个集合取 24 个移调倒影像中 $\sum_{k\in S}2^k$ 的最小值作轨道标识。223 行唯一覆盖 223 轨。对每个无序对的最短环距计数，全部音程向量及 23 对伙伴相符。每对的主项另取自软件表，4、5、6、7、8 音主项的轨道标识依次为 [83]、[107,283,179]、[111,119,231,187,183,215,219,407,411,365,347,363,427,619,717]、[671,631,755]、[863]。把同对的另一项后置，两组各按向量递减重算，223 个序号全部吻合。除全集外，非六音各类取补保序号，六音有 15 对伙伴互补，另 20 类取补同轨 | 先取含零、跨度最小的像，升序音级列从左比较与全表吻合。从右比较变化六行，十六进制 a 代表 10。第 196 行 5-20 为 01378→01568，第 250 行 6-29 为 013689→023679，第 252 行 6-31 为 013589→014579，第 299 行 7-18 为 0123589→0145679，第 301 行 7-20 为 0124789→0125679，第 353 行 8-26 为 0124579a→0134578a |
| 26.3 | 同 26.1 的计数约定。补权和整数权是库内推广 | [weighted_complement、dft_weighted、correlation_complement、half_complement、distinct_complement](Math/SetTheory/Fourier.lean) 取整数权，补权为给定整数减去原权。提交 `f757c1e` | 六音集逐差与补集相同，移调倒影仍可分属不同轨道 |
| 26.4 | Kakarala [2012 年期刊版](https://doi.org/10.1007/s10851-012-0330-6)，编号据[作者稿定理 2](https://arxiv.org/abs/0902.0196)。紧群上可积函数的各傅里叶矩阵可逆时，三阶相关确定左平移轨道 | [bispectrum、triple_iff_translate](Math/SetTheory/Triple.lean) 取有限循环群上的集合指示函数。共轭不改变指示函数，计数测度与归一化测度相差固定倍数，可逆即标量非零 | 只要求第一个集合的变换处处非零。其余情形见下行 |
| 26.4 谱零点 | 由库内三阶相关、加性特征及 29.2 的谱铺砌判据推导 | [triple_eq_count、triple_norm、zero_ambiguity、phase_extension_iff、tiling_zeros](Math/SetTheory/Triple.lean) 在谱零点上比例方程允许任意复数，平移要求比例可延拓为全群特征。提交 `56829c8` | `same_triple` 的 {0,1,3,4,5,8} 与 {0,3,4,5,7,8} 由倒影 I₈ 相连，144 个三阶计数相同，所有非零偶频消失，整体相位无法延拓。`third_distinguishes` 在 (1,3) 的四音集计数为 0 和 1 |
| 27.1 | Lewin *Generalized Musical Intervals and Transformations*，书目定位。右作用次序见前述 Fiore 等 | [equivariant_iff、based_unique、Preserves.bijective_iff、Preserves.comp、left_iff](Math/Transformational/GIS.lean) 对任意群同态及两个 GIS 比较区间、左右作用、基点延拓和可逆性 | `noncommuting` 中倒影与移调按两种次序作用于 0，结果为 11 和 1。三和弦的左作用也能区分这两个积 |
| 27.2 | Buchler（2007），[Reconsidering Klumpenhouwer Networks](https://doi.org/10.30535/mto.13.2.1)，已核摘要列出的双重变换、关系多样性、感知与递归层级四项讨论。可解性问题由库内 [K-net](Math/Transformational/KNet.lean) 抽去预设赋音得到 | [双向路径](Math/Transformational/Holonomy.lean) 逆行用逆元。[生成树](Math/Transformational/Spanning.lean) 对每个非根顶点选最短路末边，父点距离恰少一。所有赋音与非树边基本回路在根处的公共不动点一一对应 | 弱连通即可，允许无限图。库内[两点三边例](Math/Transformational/Nets.lean) 有一条恒等边和一个倒影自环，第二条平行边标恒等时有 0、6 两解，改为升半音则无解 |
| 27.3 | Crans、Fiore、Satyendra（2009），[Musical Actions of Dihedral Groups](https://doi.org/10.1080/00029890.2009.11920965)，[作者稿](https://arxiv.org/abs/0711.1873) §1 讨论 C 大三和弦与各个 P、L、R 像共享两音，定理 5.1、推论 5.2 和定理 6.1 给群结构、单传递与对偶 | [基本作用](Math/NeoRiemannian/Basic.lean) 与[对偶](Math/NeoRiemannian/Duality.lean) 限于 24 个大小三和弦。[共同音](Math/NeoRiemannian/CommonTones.lean) 另证对任意一对同时变换的判据。全体 T/I 保共同音数，PLR 中仅恒等与移调六半音满足 | 库内反例中，P 将 C 大、升 C 小的共同音数从 1 变到 0，L、R 各将 C 大、C 小的共同音数从 2 变到 0。增三和弦被移调四半音固定 |
| 27.3 反射 | 反射约定与[音级作用](Math/SetTheory/Basic.lean) 相同，终止检验采用库内[四声部规则](Syntax/Harmony/Cadences.lean) | [反射](Syntax/Harmony/Reflection.lean) 的两个像按新的根音和大小调拼写。对任意轴和原调主音，大调 V–I 变为小调 iv–i。根位下属至主和弦在任一调均不满足完全正格条件 | 自拟轴 7 的两个四声部例。按音级集反射，另选音域、排列及重复音。C 大调正格终止变为 C 小调变格终止 |
| 27.4 | [音网](Math/NeoRiemannian/Tonnetz.lean) 和[五度、大三度格](Math/NeoRiemannian/Lattice.lean) 沿用库中格投影及翻面约定。数学依据为上述三和弦群作用、Mathlib 4.34.0 的 SimpleGraph.Metric 与 Module.finrank_pi | [图距离](Math/NeoRiemannian/Distance.lean) 按共同边定邻接，证明任意长度下的词与步行互相实现。[置换表示](Math/NeoRiemannian/Invariants.lean) 沿轨道商映射拉回，给不变函数与轨道函数的线性同构 | 图距离按翻面次数计，C 大至 E 大最少两次。任意域上群作用于有限集均可计维。对 24 个三和弦附加一个取值独立且固定的标记，一种或两种取值时维数分别为 1 和 2 |
| 28.1 | Tymoczko *A Geometry of Music*，书目定位。Genuys（2019），[Pseudo-distances between chords of different cardinality on generalized voice-leading spaces](https://doi.org/10.1080/17459737.2019.1622809) §2 讨论离散群正常不连续等距作用的度量商 | 库内先按[八度与声部置换](Math/Geometry/VoiceLeading.lean)取商，再允许[整体移调与倒影](Math/Geometry/Shapes.lean)。平移量在周期 12 的实音级圆上变化，由紧致性取得最小值。[商度量](Math/Geometry/OrbitDistance.lean) 的开集恰为商拓扑开集 | [重复音](Math/Geometry/Stabilizer.lean) 对应非恒等置换稳定子。库内[差分判据与双音例](Math/Geometry/Symmetries.lean)中，给定置换与方向且指定一个声部后，移调量若存在则唯一。交换后再移调六半音固定三全音 |
| 28.2 | Tymoczko *A Geometry of Music*，书目定位。Hall 条件取 Mathlib 有限匹配定理 | [bounded_iff_hall、obstruction_iff、repeated_source、minDist_iff_hall](Math/Geometry/Matching.lean) 将声部按位置编号，允许同高 | `unison_tritone` 从同音到三全音需阈值至少为 6 |
| 28.3 | 同 28.2。采用库内周期 12 的音级圆和置换商 | [attained_cost、max_match_iff、max_lift_iff、sum_lift_iff](Math/Geometry/VoiceLeading.lean) 刻画并列解。[max_geodesic、tritone_arcs、dyad_optima](Math/Geometry/Geodesics.lean) 给最大范数常速测地线与两类非唯一性 | 从 0 至 6 的两条弧中点不同。从 (0,a) 至 (0,a+5)，2 ≤ a ≤ 3，固定次序时总位移 5，交换时为 7。最大位移分别为 5、7−a |
| 28.4 | 由库内[声部重排的等距性](Math/Geometry/VoiceLeading.lean)推出有限路径结论。各段代价取音级圆上的距离，音域与交叉约束使用实际音高 | [逐段拼接](Math/Geometry/Paths.lean) 从任一初始标号出发。沿达到各段最小值的置换递推所有合法终点标号，存在许可终点等价于能达到独立最小值之和 | 库内[双音例](Math/Geometry/Pinned.lean)从 (0,4) 经 (1,5) 到 (1,−1)，逐段取最大位移。先直配后交换花费 5，要求首末标号相同则两段均直配为 7，均交换为 9 |
| 28.4 声部增减 | Genuys（2019），[同 28.1](https://doi.org/10.1080/17459737.2019.1622809) §3、§4 分论 Hausdorff 距离和不同基数和弦的 ω 伪距离 | 库内[部分匹配](Math/Geometry/Entries.lean)保留同高声部的不同位置，配对部分合计位移，未配对的源位置和目标位置分别按退出费与进入费计价。两项费率独立且非负 | 空源或空目标按全部位置计单边费用。两端各有一个声部时，最小费用取移动与先退后进两种代价中较小者 |
| 29.1 | Morrill，[§4 第 365 页推论 4.2](https://doi.org/10.1017/S0004972722000909) 说明欧几里得节奏最短周期重复 gcd(k,N) 次。Gómez、Taslakian、Toussaint [§3 定理 3.4、3.5](https://doi.org/10.1080/17459730902819566) 另论主型和尾型的旋转 | [least_period、periods_card、euclidean_periods](Math/Rhythm/MetricalPeriods.lean) 从任意最大均匀音阶的支集推出，应用于 `Euclidean.rhythm` 及 `Bjorklund.word` 的发声位置。提交 `982e801` | 稳定子阶和一般音阶结论属库内推广。全休止、全击点由 `boundary_periods` 单列 |
| 29.1 旋转 | 复用 [normalForm](Math/Tuning/Scale.lean)、[onset_floorPitch](Math/Rhythm/Basic.lean) 及 [Bjorklund 正序与逆序](Math/Rhythm/Bjorklund.lean) 的最大均匀支集 | [scale_rotation、maximallyEven_iff_rotation、common_rotation、bjorklund_rotations](Math/Rhythm/ScaleRotation.lean) 适用于任意非空循环音阶。逆向由平移得到的主音归一化音集确定全部级距跨度。提交 `946d931` | 八格三击正序与逆序分别平移 6、7 格。模四 {0,1} 无法由四格两击平移得到 |
| 29.2 | Kolountzakis、Matolcsi（2009）[定义 1.1 及 §1.2 式 (1)、(2)](https://doi.org/10.1080/17459730903040899)，有限交换群平移铺砌 | [tiling_iff_convolution、spectral_tiling、spectral_cover](Math/SetTheory/Fourier.lean) 取有限循环群，卷积恒为一等价于基数积等于群阶且非零频率均为至少一方的零点 | 任意固定重数的覆盖为库内推广 |
| 29.3 | Jedrzejewski，[On the enumeration of Vuza canons，§1 定理 3 前一段](https://arxiv.org/abs/1304.6609)，互换两因子与可逆仿射变换 | [related_equivalence、invariants、unique_least、canonical_iff](Math/Rhythm/TilingOrbits.lean) 明确采用同一单位倍乘、两因子独立平移，按两个升序列表组成的有序对取字典序最小者。提交 `e9d365e` | `different_orbits` 两组模 16 铺砌都有周期因子，第一组有一个差计数为 3，第二组两个因子均无此计数 |
| 29.4 | 29.2 的卷积判据与傅里叶变换，替换、复合及两个反例由库内推导 | [remove_common、replacement_iff、replacement_spectrum、composite_iff](Math/Rhythm/Replacement.lean) 先消去新旧因子的交集。三因子唯一覆盖恰需前两因子和表示无重叠且其和集与第三因子铺满。提交 `2f438b4` | 模 6 中首因子由 {0,1,2} 换为 {0,2,4}，固定 {0,3}，铺砌保留而首因子获得周期 2。模 8 的 {0,1}、{0,2}、{0,3} 两两无重叠，三因子位置 3 重复，7 缺失 |

### 节拍、动机、功能与通奏低音

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 30.2 细分 | [Core.Time](Core/Time.lean) 取四分音符为 1。Mathlib 4.34.0 的 [Rat.den_dvd](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Data/Rat/Lemmas.lean#L34)与自然数最小公倍数给整除条件 | [共同细分](Math/Meter/Subdivision.lean)对含弱起的有限有理位置列求既约分母的最小公倍数。放宽单位时取列中任一正值 t，以 t 为单位求最少格数 k，最大公共步长即 t/k | 空列每拍最少一格。位置 −1/2、1/3、3/4 需十二格。2/3、4/3 每拍最少三格，放宽单位可取步长 2/3 |
| 30.2 拍组 | Open Music Theory [meter.md 第 6–19 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/meter.md#L6)区分简单三拍和复合二拍。拍号、弱起和强度约定见[节拍来源](Math/Meter/Sources.md) | [拍组树](Math/Meter/Grouping.lean)从已有 [Signature.tree](Math/Meter/Grid.lean)读取叶和第一层时值。给定长 d 和正整数 n，n 个 d/n 拍组成连音组。弱起从负时刻起，到零结束 | 2+2+2 与 3+3 的六个八分音符起点相同，第一拍后强度分别为 2、1。另验 2+2+3 和五连音。相邻小节在公共边界取后一小节的相位 |
| 30.3 | 同版 [rhythmicValues.md 第 24 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/rhythmicValues.md#L24)论同高延音，[syncopation.md 第 6、10、14–16 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/syncopation.md#L6)论节拍预期错位。Krebs《Fantasy Pieces》[第 2 章](https://academic.oup.com/book/8293/chapter/153906464)区分位移、分组，适用范围见[节拍来源](Math/Meter/Sources.md) | [库内判据](Math/Meter/Syncopation.lean)按[原延音条件](Math/Meter/Analysis.lean)逐次记录跨越的强度差。休止取外给强度下界，起点计入，止点排除。[位移和分组](Math/Meter/Dissonance.lean)只取有效的周期与归一化相位 | 音符起止与拍格同乘正有理数，强度差序列不变。等距层的周期、相位同乘正整数，两类冲突保持。任一正长同音对在较强位置[连奏或重新起音](Core/Ties.lean)，发声区间相同，跨越的判定相反 |
| 30.4 | [Mathlib 区间积分](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)，库内每拍秒数约定 | [Pieces.integrable、seconds_regular、seconds_inverse、seconds_join](Math/Performance/Tempo.lean) 允许有限拼接，每段内部的函数有连续延拓，分点任取。连续严格递增和像上唯一逆另需全段公共正下界。`tempo_change`、`stopped` 和 `pause_range` 检验变速、停滞和正跳跃。提交 `96388cb`、`26de1f4` | 正停顿的半开缺口不在逆映射定义域内 |
| 31.1 | [动机与乐句](Syntax/Phrase/Sources.md)所列 Hutchinson 第 11 章的移调、节奏扩大和缩小 | [proportional_iff](Syntax/Phrase/Proportions.lean) 用正首时值条件及 [unique_transpose](Syntax/Polyphony/Thematic.lean)。`adjacent_iff_relative` 比较两种书写音程列。提交 `39822db` | 分段保留空段，每段单独比较 |
| 31.2 | [Hutchinson 第 11 章及库内编辑约定](Syntax/Phrase/Sources.md#变换与编辑轨迹312)。书写音程、次序、倍率分开，插入、替换和删除各计一 | [Correspondence](Syntax/Phrase/Correspondence.lean) 的 `fixes_iff`、`source_follow` 处理零时值和位置复合。给定变换时 [allMatches_iff](Syntax/Phrase/Edit.lean) 不限预算；源音各时值为正、预算小于源长时，`search_iff` 由至少一个保留音同时求完所有变换 | 预算足以删除整列时，`unbounded_rates` 给任意倍率的空窗匹配。正总时值与每音正时值是两个条件 |
| 31.3 | Open Music Theory [Embellishing Tones](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/embellishingTones.md) 第 10、16、34、58 行给经过、邻接、倚音及准备音持续至下一和声后下行解决。回音模式见[本库装饰规则](Syntax/Phrase/Sources.md) | [short_unique、passing_fork](Syntax/Phrase/Reduction.lean) 在单声部三音删除规则下以 C、D、E、F 给出最短分歧。[contract_sound、contract_terminating、Drop.invariant、unique_normal](Syntax/Polyphony/Reduction.lean) 分别处理 `fits` 展开收缩和 `classify` 选出的四类不协和切片。提交 `9d996b1`、`0d1db2a`、`444fad4` | 复调归约要求两端稳定，删除中间切片时两邻音稳定性保持，归约次序不影响最终骨干。延留归约保留原谱的持续事件，另以同音重奏检查起音差别 |
| 31.4 | [Hayes 2009](https://doi.org/10.1075/lfab.2.02hay) 的词曲约束背景及[原重音模型](Syntax/Instruments/Sources.md) | [exists_iff、unique_iff、melisma、tone_conflict](Syntax/Phrase/Lyrics.lean) 以保序满射分配音符，每个音节至少一音，衬词有独立位置。词内重音比较所配各音的权重。提交 `eaf1bbf` | 同音节相邻音的上行、平行或下行由输入指定，和重音独立 |
| 32.1 | [Rohrmeier 2011](https://doi.org/10.1080/17459737.2011.573676) §3.2.1 规则 4–10、§3.3.2 规则 20、22、23 | [Derives](Syntax/Functional.lean) 只取大调密集原位 I、IV、V。[mem_analyses、parses_iff](Syntax/Language.lean) 枚举非空二分与左右中心，主区恰为含 I 且每串 IV 后紧接 V 的合法词 | 中心方向、终端词汇、完整枚举及无解例为库内约定和推论 |
| 32.2 | 上文 §3.2.2、§3.2.3、§3.3.1–2 及 Open Music Theory [Modal Mixture 第 6 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/modalMixture.md#L6)，借用来自同主音调 | [embed、old_readings、conservative、new_readings、plagal](Syntax/Harmony/Extensions.lean) 从原语法逐级加入大小调、转位、七和弦、离调属和借用。离调属节点须直接接标签许可的目标。旧标签树集合不变，擦去调性时 C 小调 i 与 C 大调借用 i 的拼写相同 | 五个层级及递增顺序由本库设定。IV–I 在[局部终止表](Syntax/Harmony/Chromatic.lean)可取变格终止，功能语法要求 IV 准备 V，缺少直接连接 |
| 32.3 | Open Music Theory [Altered Subdominants 第 12、26、58、64 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/alteredSubdominants.md#L12) 述那不勒斯和弦常用四级低音并重复，德国增六常用降六级低音，小调接终止四六时保留一、降三级 | [四部规则](Syntax/Harmony/PartWriting.lean) 要求那不勒斯第一转位重复三音，增六含全部音，意大利型另重复主音。属七原位可省五音而重复根音。导减七因导音不能重复而须保留五音。[重拼与消歧](Syntax/Harmony/Resolutions.lean) 对给定候选和目标表逐一检查，恰通过一方的后继可消除二义 | 自拟高至低 66、63、60、56。升 F4 上行至 G4 得 C 小调终止四六，降 G4 下行至 F4 得降 D 大调主三和弦。各声部和弦音、音域、间距、低音与连接分别核验 |
| 32.4 | Open Music Theory [Modulation 第 6、42、44 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/Modulation.md#L42) 区别短时主音化与转调，枢纽须两调共有，旧调离调属变为新调属不作枢纽。Rohrmeier §3.2.3 明述其语法未区分三种局部调性变化 | [partitions_iff](Syntax/Harmony/Partitions.lean) 按进入列保留先前和弦和四部配置，核[transition](Syntax/Harmony/Modulation.lean)。内部离调属删去后核[District.check](Syntax/Harmony/Routes.lean)。有正格终止取结构调区，无终止者按开关决定。五列谱以 C 大调 I 兼作 G 大调 IV，同谱也可在 C 大调内用 V7/V–V | 结构确认、经过调区开关及图路径对应为库内条件。共同和弦模式按和弦拼写和低音比较，等音转换另核键号。谱例只比较所列两种候选，未枚举所有可能标签 |
| 33.1 | [Sanguinetti 2012、Sánchez-Kisielewska 2017、Kang 2021 及所选八度规则表](Syntax/Harmony/Sources.md#数字低音与-partimento) | [intersection_iff、table_realizable、common_iff](Syntax/Harmony/Partimento.lean) 固定自然低音，逐向逐级均存在配置。共同配置恰排除第 4、6、7 级。按零起下标为 3、5、6。提交 `f757c1e` | 与其他版本逐项对表 |
| 33.2 | Open Music Theory [Thoroughbass Figures](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/thoroughbassFigures.md) 第 29–31、37–39、49–60 行述音程和省写，空标记读 5/3，6 读 6/3。[Basso Continuo](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/bassoContinuo.md) 第 16–21、25–28 行述重复与声部进行 | [altered_interval、existing_iff、mem_columns、mem_settings](Syntax/Harmony/Realizations.lean) 用已展开数字，省音许可、计入低音的重复次数界、各上声部有限音域和非降次序分别核验。`prepared_iff` 和 `sustained_iff` 对照同高和同一事件。提交 `09364fe`、`444fad4` | 普通配置允许任意上声部数 n。持续条件另给 `part : Fin n → Fin 4`，只查见证声部在指定时段是否有一个连续事件。固定低音 C、G、G 配单候选 E4、C5、B4 时逐列有解，准备失败 |
| 33.3 终止 | Open Music Theory [Cadence Types 第 10、12 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/cadenceTypes.md#L10) 给句末正格 V(7)–I 的低音五至一级及末高音位置，半终止落在原位 V。[Caplin 的回应例 5](https://doi.org/10.7202/1009286ar) 讨论第 18、23 小节的回避及将第 18 小节主和弦归入后续材料的读法 | [full_iff、outer_iff、closes_iff、shared_event、next_phrase](Syntax/Harmony/Cadences.lean) 区分完整四部写作、外声部与分句。降落在主音时，[Sonata.PAC](Syntax/Form/Sonata.lean) 还要求上声部前音是七或二级。原位 V7–I 高音五到一可以通过四部检查。内声部七音上行可以通过外声部检查 | 回避只取完全正格和声已到、到达音归下一句的读法。重叠要求两句共享到达事件。变格、半终止与阻碍沿用[原谱与规则](Syntax/Harmony/Score.lean)的给定两列，检查边界移位 |
| 33.4 标记 | [和声术语与规则](Syntax/Harmony/Sources.md#音级和弦与功能) 与[数字低音](Syntax/Harmony/FiguredBass.lean)。[Gotham 图式表](https://viva.pressbooks.pub/openmusictheory/chapter/galant-schemas-summary/) 见[阶段对照](Syntax/Phrase/Sources.md)，Meyer 高声部 1、7、4、3，低声部 1、2、7、1 | [agrees_iff、label_readings、collisions](Syntax/Harmony/Labels.lean) 在给定有限表的实际出现标签上建立唯一解码。固定调后罗马数字确定功能和根音，连同转位确定低音。C 大调 I、I⁶、vi⁶ 与 IV⁶₄ 提供反向冲突。`figures_shift` 同步移调后数字与拼写要求等价 | 通奏低音移调只涉及数字覆盖与允许音，绝对音域另核。[替换与插入](Syntax/Phrase/Elaboration.lean) 只需检查新列、相邻两边。惯用音型的低音阶段数固定，保持总时值插入经过音后仍需先归约。Meyer 示例 D3 换 D4 通过，换 D5 与旋律交叉。通奏低音 C3–E3 间插入 D3，配 6/4/3 通过，配 5/3 失败 |

### 对位与曲式

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 34.1 | Open Music Theory [导言第 32 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/speciesIntro.md#L32) 述与 Fux 方法的关系，原著未逐页核对。同版 `firstSpecies.md` 第 8、16、18、41、45 行述一比一、声部位置、开头与连续完全协和 | [regular_iff、bar_iff、rhythm_iff](Syntax/Species.lean) 末小节取单片，其他小节逐类判定。[durations_iff、cantus_iff、endpoints_iff、parallels_iff、dissonances_iff、valid_iff](Syntax/Counterpoint/SpeciesEvidence.lean) 给六项联合硬性条件。`leaps_iff` 属软项，权重一。提交 `3e45992`、`0d465a3` | 第一类要求协和。开头不分上下声部，取同度类或纯五度类，末尾取同度类，连续完全协和只禁同类非静止同向进行 |
| 34.1 第二、三类 | 同版 `secondSpecies.md` 第 6、26、40、58、68、70 行及 `thirdSpecies.md` 第 6、28、48–63 行列二比一、四比一、弱位经过和邻接。另见 [五音的 nota cambiata](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/thirdSpecies.md#L58-L63)：下行级进、下行三度、两次上行级进或各方向反转。第一、三、五音与定旋律协和，第二音不协和 | [treatment_iff](Syntax/Counterpoint/SpeciesEvidence.lean#L42) 第二类取两侧协和、弱位新起、同向级进，第三类另容许级进后返回。首小节可先休一个等分 | 第三类省略教材另列的连续不协和、双邻音和 nota cambiata。后者从第二音到第三音跳进三度，与 [Weak](Syntax/Counterpoint/SpeciesEvidence.lean#L25) 的两侧级进条件冲突。`Example.divisions` 对照不同节奏与许可方式 |
| 34.1 第四类 | 同版 `fourthSpecies.md` 第 6、10、14–16、38、44、52 行述首休、错半小节、弱拍准备和强拍挂留下行解决 | [tied_iff、final_iff](Syntax/Species.lean) 给开头、倒数第二小节和末小节例外。`Suspension` 要求准备和强位挂留共用对位事件，新定旋律音持续至下行解决。[same_event、mem_faults](Syntax/Counterpoint/Windows.lean) 从实际时间线确定原事件和连续切片。提交 `5f18016` | 教材允许临时改用第二类。本库只取表列例外。[suspension、shortest_conflict](Syntax/Counterpoint/Conflicts.lean) 用定旋律 C4、G4、C4 和上声部持续或重奏 C5 对照。原谱位置按零起闭区间计，`shortest_spec` 比较各诊断所查两声部区间的总长度。提交 `8232390` |
| 34.1 第五类 | Herremans、Sörensen（2013）[表 1 第 4–8 行及第 6435 页表 A.8 第 1–3 行](https://doi.org/10.1016/j.eswa.2013.05.071) 分别列可行条件与评分，含首末小节、连音及按时值区分的经过、邻接、挂留许可 | [florid_iff](Syntax/Species.lean) 仅限四等分起点，`Allowed` 取经过、邻接、挂留三者的并 | 省去八分音符及原文其他节奏模板。`Conflict.diagnostics` 准确保留本库原检查中的软硬分列 |
| 34.2 | [复调规则与谱例](Syntax/Polyphony/Sources.md) 所列教材及本库 [Fugue.swap、Treated、parallel](Syntax/Counterpoint/Fugue.lean) | [Exchange.standard、complementary、parallel_perform、all_stages_iff](Syntax/Counterpoint/Exchange.lean) 从八度、大十度、纯十二度推广至整数半音变换和各次移调，逐前缀检查音域、交叉、经过处理和同向平行。提交 `da88a48` | `three_octaves` 用本库 `Chord.triad`。采用当前两声部规则，重复同音级在三和弦检查中失败 |
| 34.3 | 明尼苏达大学教材 [Composing Canons](https://open.lib.umn.edu/musiccomposition/chapter/composing-canons/) 的严格模仿，所选规则见[复调来源](Syntax/Polyphony/Sources.md) | [Canon.common_iff](Syntax/Polyphony/Thematic.lean) 固定进入间隔。[比例版](Syntax/Polyphony/ProportionalCanon.lean) 逐个核对入口后以最晚起点和最早终点作证。两次逆行复原，两次倒影等于两轴差的两倍移调。提交 `33219c6` | 库内推广。有限移调增减值链要求总比例为一，书写闭合要求两坐标净移调均为零，音级闭合只需净半音数为十二的倍数。时间闭合由总延迟为周期整数倍另判 |
| 34.4 | [复调资料](Syntax/Polyphony/Sources.md) 所列 Goetschius 第十五章 §161、165、167 的双主题结合、分别呈示及同时呈示。守调答题采用[本库规则](Syntax/Counterpoint/Fugue.lean) | [tonal_shape、real_shape](Syntax/Polyphony/Thematic.lean) 比较属音上移纯四度、其余上移纯五度与统一移调。[mem_placements、exposition_entries、stretto_iff、episode_iff、multiple_iff](Syntax/Polyphony/Entries.lean) 将入口枚举与实际谱面匹配及联合条件相连。提交 `9a22ad8` | 任意多个不同形状主题依次呈示、插部后同时再现和全谱 `Free` 属库内推广。`solo_conflict` 给独立可选却无法分到两个不同声部的例子。[episode_reprise](Syntax/Polyphony/Combination.lean) 在第 16 拍接受而提前一拍失败 |
| 34.5 | [Freuder 1982 §4 定理 3](https://doi.org/10.1145/322290.322292) 述超过一顶点的连通图宽度为一当且仅当为树。[Cooper、Živný 2017 摘要及弧一致性定义](https://doi.org/10.23638/LMCS-13(4:26)2017) 述树形二元约束的可判定性、逐邻点支持与保解删值 | [Network.prune_iff、decrease、stable、complete](Syntax/Polyphony/ArcConsistency.lean) 同步更新，每次变化严格减少候选总数。按秩分层延拓固定点上的选择。`fifths_path` 取 C、G、D，`odd_cycle` 要求三个布尔值两两不同。提交 `8847bfc` | Mackworth 1977 未取得正文。同步终止界与[窗口拼接](Syntax/Polyphony/Windows.lean) 为库内推论。`splice`、`last_pair` 与 `summary_iff` 比较所有可接续音列，提交 `0f8ba04` |
| 35.1 功能 | Open Music Theory [themeFunctions.md 第 12、22、24、36 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/themeFunctions.md#L12)、[sentence.md 第 6、12、27 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/sentence.md#L6)、[period.md 第 13、42 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/period.md#L13) | [presentation、continuation、sentence、parallelPeriod](Syntax/Phrase/Classical.lean) 用轮廓与节奏复现、主音低音、分裂或加密、前弱后强的终止。另分[phrase、cadential](Syntax/Phrase/Functions.lean) | 固定主音和对齐的双声部，不固定八小节。后段单独有终止时，任意次内部扩缩保持其类别。将插入段移到末尾的等长对照改变类别。保持性和对照谱均为本库命题 |
| 35.1 混合型 | 同版 [hybridThemes.md 第 10、27、40、42、48、53、71 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/hybridThemes.md#L10) | [HybridKind.fit、first_iff、excludes_sentence、hybrids](Syntax/Phrase/Functions.lean) 区分前句接继续、前句接延长终止、复合基本乐思接继续、复合基本乐思接后句。首型与[旧 hybrid](Syntax/Phrase/Development.lean)等价 | 本库统一取完全正格结尾。第二型取文中 I⁶–ii⁶₅–V–I 例的低音三、四、五、一级且无继续标记。第三、四型的[首段](Syntax/Phrase/Functions.lean#L136)为复合基本乐思，限定低音各音均为主音且无终止。[末段](Syntax/Phrase/Functions.lean#L157)分别为继续与后句，须以完全正格终止 |
| 35.2 段落 | 同版 [smallBinary.md 第 8、17、29 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/smallBinary.md#L8-L29) 列两段通常各自反复、首段材料无再现；首段在主调或近关系调终止，转属调为第 29 行谱例。[smallTernary.md 第 8、18 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/smallTernary.md#L8-L18) 述呈示、对比中段与再现。[thematicFunctionInRondo.md 第 6–12 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/thematicFunctionInRondo.md#L6-L12) 述叠部与插部交替 | 库内 [continuousBinary](Syntax/Phrase/Forms.lean#L32) 限主调至属调再归主调，[Ternary.valid](Syntax/Phrase/Forms.lean#L43) 可选过渡与再过渡，回旋曲取主调叠部。新增[七类判据](Syntax/Form/Sections.lean)及[带来源派生](Syntax/Form/Derivation.lean) | 库内取二部各自可反复、三部嵌套成复三部、变奏保留低音、通作各段动机两两不同。共享列只演奏一次，回读时同一来源加不同遍次，可嵌套 |
| 35.2 协奏曲 | [Chenghong Wang 2019，第 162 页表 I](https://doi.org/10.2991/icassee-19.2019.32) 分析 Torelli Op.8 No.6 第一乐章，A B A1 C A2 D A3 七段合奏与独奏交替 | [torelli_bars](Syntax/Form/Sections.lean#L162) 将表中连续小节区间换算成 19、2、15、11、16、14、16 小节，合计 93。[turns_roles](Syntax/Form/Sections.lean#L114) 对任意接缝、初始计划和轮次表保留初始角色列，每轮追加独奏、合奏各一段。[协奏曲计划](Syntax/Form/Sections.lean#L107) 从单一合奏段起，故全列交替 | 表 I 只用于小节计数及交替顺序。允许中间合奏移调、最后归主调、保持开头动机的音程与节奏为本库规则。C 调到 G 调再回 C 调的谱例为自行构造 |
| 35.3 | [Hurwitz-Keefe 2009 书评，第 251–254 页](https://doi.org/10.1017/S1478570609990285) 转述 Hepokoski 与 Darcy（2006）的五型。[Horton 2021 第一节](https://doi.org/10.1111/musa.12180) 讨论第五型开头合奏转调。另见 Open Music Theory [sonataRondo.md 第 6、14、15 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/sonataRondo.md#L6) | [原轮转](Syntax/Form/Sonata.lean)分主部、过渡、中间休止、副题、终止与结束。[五型](Syntax/Phrase/Development.lean)分无展开、第二轮直达主调副题、常规展开再现、回旋和协奏曲。[secondary_transposition](Syntax/Polyphony/Thematic.lean)与[secondary_iff、unique_recap、two_boundaries](Syntax/Form/Rotations.lean)给逐音调性位置、唯一移调及过渡划界 | 本库二型禁止展开中原样重现主调主部，五型仅取主调开头合奏。Horton 另论可转调的实例。强制中间休止、主部同一材料可兼作过渡开头及连续三次重复的歧义例为本库条件。五型依据书评转述 |
| 35.4 | 功能判据见 35.1 的终止功能及 35.2 的主题回归。两套形式语法、秩界及分段反例由本库提出 | [mem_parses、no_loss、translates_iff、Cycle.no_finite_list](Syntax/Form/Parsing.lean)允许空终结片段及一元、二元规则，秩严格限制同长推导。输入长度 n、各标签秩小于 M 时，深度上界取 nM 加根秩加一 | [boundary_iff、common_iff、equivalent_iff、Example.divergence、Example.multiple](Syntax/Form/Readings.lean)按相同开头、对齐双声部和分界位置比较。终止要求末组主和弦开始并以完全正格结束，回归要求末组首段上声部复现首段音程和节奏。译本保留分界，允许同一位置有多棵树 |

### 申克分析与调性音乐生成理论

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 36.1 | [Marsden 2010，`3.2、`3.3 及第 273 页表 1](https://doi.org/10.1080/09298215.2010.503898) 的二分树及原子展开模型为特定谱例设置概念休止，缩短、延迟可用于单声部顺次呈现多声部。中断的第二段要求 V 或 V7。基本线另见[已有来源](Syntax/Analysis/Sources.md)所列 Humal 谱例 6。《自由作曲》正文待核 | [层级及基本线](Syntax/Analysis/Hierarchy.lean)、[转移与展开](Syntax/Analysis/Continuity.lean)、[八种局部收缩及任意链](Syntax/Analysis/Register.lean)。同一帧中的原号与低音始终配对，帧按原次序保留。固定字母与变音能确定八度时可唯一恢复音高，E4 与 E3 的交换给不同原号的两条归约 | 库内耦合取非低音声部独立往返，中断限 3–2 再接 3–2–1，两次二级下方均取低音五级、中声部七级和五级或四级。唯一性限音高解码，保留音的来源另记。未采用概念休止 |
| 36.2 分组良构 | [Hamanaka、Hirata、Tojo 第 9 章 §9.2](https://doi.org/10.1007/978-3-319-25931-4_9) 转引 1983 年版第 345 页。GWFR1 连续事件成组，2 全曲成组，3 允许子组，4 相交组嵌套，5 有子组时须穷尽划分 | [Group.contiguous、Group.whole、Group.split](Syntax/Analysis/Grouping.lean) 对应 1、2、3 的二分情形。[Group.locate、Group.bounds、Group.nested、Group.partition](Syntax/Analysis/GroupIntervals.lean) 对应 4、5，按出现位置取非空半开区间，证明嵌套或不交，两个子组恰好划分父组 | `Example.repeated_position` 给内容相同、位置不同、起音时刻相同的例子。`four_layers_iff` 从谱面匹配推出严格时序，延长树只需保持表层。提交 `77cf745` |
| 36.2 分组偏好 | 上引 §9.2 与 [Miura 等 2010 表 1、2](https://doi.org/10.2197/ipsjjip.18.263)。GPR2a 休止或连线间隔，2b 起音间隔，3a 音区，3b 力度，3c 奏法，3d 时值 | [BoundaryCue](Syntax/Analysis/Grouping.lean) 的前三种距离均比较四音中间间隔是否严格大于两侧。时值变化要求左右各自一致且中间不同 | 2a 仅计自然数截断的休止。3b、3c 需额外标签。各项属于偏好 |
| 36.2 节拍 | [Fiorin、Delfitto 2024](https://doi.org/10.3389/fpsyg.2024.1304485) 转列 MWFR1 起音落在最小层脉冲，2 各层脉冲也在下一级，3 强拍每二或三拍出现，4 各层等距 | [Meter.pulse、Meter.duple、Meter.triple、Meter.nesting](Syntax/Analysis/Grouping.lean) 取自然数 tick 和固定拍格 | [Rawbone、Jan 所引 MWFR3、4](https://doi.org/10.1111/musa.12133) 区分基本拍及上一级全曲等距与下位弱拍在相邻强拍间等距 |
| 36.2 时间跨度 | [Hamanaka 等第九章 §9.5.2.2–6、§9.6.2](https://doi.org/10.1007/978-3-319-25931-4_9) 转引 TSRPR1、3a、3b、4、5、8、9。第 165 页 TSRPR5 为 Metrical Stability | [RuleCriteria](Syntax/Analysis/RuleCriteria.lean) 的 `metrical_stability` 用叶数近似跨度，以主支拍强不低于次支的分支权重取满刻画全部合规。`joint_stability` 在四层良构之外同时加入节拍和延长选择 | GPR7 转引允许任一或两种归约更稳定，联合判据只取两者均满足。3a、3b 的极值和 8、9 的端点为库内阈值 |
| 36.2 节拍与教材 | [Dodson 2002 §6 附录 1，第 15–16 页、注 89](https://doi.org/10.30535/mto.8.1.1) 转引原书 347–348 页；[山川峻 2022 第 10 页表 2.5](https://doi.org/10.5281/zenodo.6015095) 转述日文教材 TSRWFR1–4 | `suspension_conflict`、`least_conflict`、`binary_stride` 分别处理 MPR8 延留、9 冲突最小、10 逐层二分。`segment_head`、`inherited_head`、`Yamakawa.two_leaves` 检查中心 | MPR5.5 为 Dodson 增补。两音取末音为教材附加条件，`Example.time_span_choice` 给满足原有良构而违反此条件的例子 |
| 36.2 划分与中心 | [Chromatone 第 III 节](PLAN4-GTTM.md) 的 TSSR 2b、2c 与 TSRWFR 3a–d | [AugmentedSpan](Syntax/Analysis/AugmentedSpan.lean) 检验常规与增广列；[HeadFormation](Syntax/Analysis/HeadFormation.lean) 对有序来源给普通、融合、变换、保留四种形成判据 | 多组界全部保留；特殊归约的具体许可关系外给。`Example.no_classifier` 给融合与变换同输出的反例 |
| 36.2 GPR 7 与 MPR 5b–e | [Chromatone 第 75、97 行](PLAN4-GTTM.md#分组与节拍偏好)，Hamanaka 等 §9.6、Dodson 附录 1 | [GroupContext](Syntax/Analysis/GroupContext.lean) 的 `grouping_iff` 在固定拍格与表层上量化分组读法，`marked_iff` 只比较同类有标记的起点 | 两种归约分别取冲突权极小，`ExamplePair.strict_extension` 与联合条件有别。`ExampleMarks.distinguish` 区分缺标和零时长 |
| 36.2 GPR 2–4、MPR 5f | [Miura 等表 1、2，Dodson 附录 1，Temperley 图 2](PLAN4-GTTM.md#分组与节拍偏好) | [MarkedCues](Syntax/Analysis/MarkedCues.lean) 同时计连线、力度及奏法，每个编号至多一分；`duration_iff` 比较外给的归约和声时长 | 各项等权。`salience_change` 给分组显著性两个方向的变化；`root_only`、`duration_only` 反驳两个版本的互推 |
| 36.2 TSRPR 2a、2b、8、9 | [教学页 III 第 127、133–134 行](PLAN4-GTTM.md#时间跨度中心与结构角色) | [SpanContext](Syntax/Analysis/SpanContext.lean) 的 `conflict_iff` 判两项评分冲突，`eight_iff`、`nine_iff` 分别判较大组与全曲的结构角色偏好 | `sum_iff` 以有共同最优者为前提。结构开端、结尾由分析者标明，分别与首位、末位判据比较 |
| 36.2 TSRPR 6、7 | [教学页第 131、132 行及 Clarke §§5.4、7.4、7.8](PLAN4-GTTM.md#时间跨度偏好的次序) | [SpanPreference](Syntax/Analysis/SpanPreference.lean) 分别比较延长稳定度与终止标记；`order_iff` 对非空列判定两种筛选次序是否保留相同成员 | 第 6b 条另用和声评分。第 7 条区分第 167 页初述和 Clarke 对第 170 页的改写，原书第 170 页完整条件待核 |
| 36.2 保留终止 | [Rizo 与 Marsden 2016 §4 图 12](https://doi.org/10.1145/2970044.2970046)及 [Marsden 等 2018 §2 图 1](https://doi.org/10.1145/3273024.3273037) 以一对音高事件表示保留终止 | [CadentialRetention](Syntax/Analysis/CadentialRetention.lean) 的 `origins`、`accounts_for_surface`、`final_iff` 给两端顺序、表层重数与单中心末音条件 | `single_head_loss` 对两个不同前端共用末音给恢复反例；`repeated_dominant` 为自拟。原书特殊归约的良构条件仍待核 |
| 36.2 延长转述 | [Whitehorne 2019，第 44–47 页、图 7–12](https://doi.org/10.18357/tar101201918926) 转述 PRPR1–5 与 3.1–3.4 | `Whitehorne.stable_local` 要求同跨度偏好与稳定度有共同最优父端；`parallel_positions` 取时值列相同和带左右中心的树形相同。`Example.direction_conflict` 示范方向与分支类别冲突 | 第 47 页明确省略 PRPR6 和相互作用原则。[原书规则索引](https://doi.org/10.7551/mitpress/12513.003.0016) 仅供定位 |
| 36.2 PRPR 2 | [Chromatone 教学页 IV 第 148 行](PLAN4-GTTM.md#prpr-2-的跨度与从属)，存在跨度并对换端点 | [RegionAttachment](Syntax/Analysis/RegionAttachment.lean) 在指定区域两端及内点上用 `check_iff` 判真后代条件，`preferred_iff` 比较任意有限候选列 | `exclusive` 的无重复条件由 `Example.repeated` 检验；`Example.phrase_sides` 比较直接、间接和反向依附 |
| 36.2 开端资格与区域内点 | [教学页 III、IV 第 133、148 行](PLAN4-GTTM.md) | [RegionCandidates](Syntax/Analysis/RegionCandidates.lean) 的 `beginning_iff` 只在合资格者中比较，`checkTree_iff` 只在严格内点中取最高重要性者 | 资格与重要性外给，最高者并列时全部检验。`different_beginnings`、`tied_region` 检验扩大候选域与漏检并列者 |
| 36.2 PRPR 6 | [Chromatone 第 IV 节与转录疑点](PLAN4-GTTM.md)，四角色与五角色分别处理 | [Roles](Syntax/Analysis/ProlongationalRoles.lean) 的 `check_iff`、`either_iff`、`preferred_iff` 给角色判据和有限候选偏好。存在满足者时保留全部满足者，全部不满足时保留原列 | 6c 类别与 6e 下属功能外给。严格递降时最重要后代必为直接展开，`Example.indirect` 以同级后代反驳无条件版本 |
| 36.2 两事件终止与层级 | [教学页第 III、IV 节与原书分项](PLAN4-GTTM.md) 分列 TSRWFR 3b–d、4 与交互原则 | [LocalReduction](Syntax/Analysis/LocalReduction.lean) 的 `checkDirect_iff` 检查两条直接边，`shortlist_iff`、`relabel` 比较最高两个不同层级及严格递增的层级重标 | `different_rules`、`unconstrained_pair` 双向区分山川表 2.5。`tied_levels` 说明同级可并列。终止标注与等级函数外给 |
| 36.2 延长 | [Gallagher 2019](https://doi.org/10.3389/fpsyg.2019.02828) 简述原书第 214–215 页。PRWFR1 唯一中心，2 直接延长类别，3 每个事件为中心或其递归展开，4 分支两端间的事件直接依赖于某一端或其间事件 | [head_and_children、connection、connected](Syntax/Analysis/Reduction.lean) 给中心、分支类别及连通性。[projective_of_ordered、projective_of_weak](Syntax/Analysis/Projectivity.lean) 用严格内点判断，二叉树叶时刻非降即可 | 同时起音不另排序。上述四类规则的编号取自所引论文或章节，原书逐页核对及其余偏好待补 |
| 36.2 分组偏好补充 | [Deliège 1983，第 141–183 页](https://doi.org/10.7202/1013901ar) 的 GPR1–7 段落转述。1 避免小组，2 邻近性，3 变化，4 上层突出线索，5 对称，6 平行，7 时间跨度与延长的稳定性 | [Group.noSingleton_split、Group.cueCount_pos、Group.salient_descendant、Group.parallel_symmetric](Syntax/Analysis/Preferences.lean) 分别取无单音组、四项线索等权计数且随层级不减、兄弟组事件数相等与时值序列相等。分界两侧各取两音，缺少时计零。`group_preferences` 用下列两种归约偏好约束各组中心 | 以上计数、比较和阈值为库内选择。第 7 条只取两种偏好同时成立的情形 |
| 36.2 节拍偏好 | Deliège 同文 MPR5 段落列音长及力度、连线、奏法等持续时间起点的强拍偏好 | [PrefersDuration、longest_head、Example.duration_conflict](Syntax/Analysis/Preferences.lean) 取严格长音强拍。结合 TSRPR1，中心音必为最长音之一。相同两音在四拍与三拍格上的选择不同 | 仅比较音长。三拍格下短音居强拍，长音居弱拍，两种中心均可成树 |
| 36.2 谱例 | [Whitehorne 2019，第 45–47 页图 8、12、13](https://doi.org/10.18357/tar101201918926) | [Whitehorne.mem_rooted](Syntax/Analysis/RuleCriteria.lean) 枚举给定表层和根的所有有头二叉树。`Figures.figure13` 比较时间跨度重要性和根分支偏好。`Figures.twelve` 在图 13 的指定四音、首音为根时计得 13 棵树，取父子起音时刻对的集合后得到 12 种依附 | `same_hierarchy` 给两棵不同树依附相同的见证。忽略展开类型；两种候选的分支稳定度总和相同。蓝图 `thm:grammar3-figures` |
| 36.2 延长偏好 | Deliège 同文转述原书第 220 页 PRPR1，延长区域重要事件偏好在时间跨度归约中重要。第 224 页 PRPR3 偏好与较稳定一端相连，第 227–232 页讨论冲突 | [importance_le、important_head、common_maxima、maxima_sum、Example.attachment_conflict](Syntax/Analysis/Preferences.lean) 以担任中心的次数衡量重要性，沿依赖链比较。固定子端另比较候选父端的次数和 `Branch.stability`。有共同最大值时，两项和的最优集等于交集 | `a536145`。同一谱面改变时间跨度树中心即可由冲突变为一致。评分、求和、谱例均为库内构造。原著逐页待核 |
| 36.3 | 上引 Deliège 转述 PRPR1、3 的重要性和稳定性偏好。优先级、评分及极大元证明为库内推广 | [maximal_exists、lex_iff](Syntax/Analysis/Optimal.lean) 先按硬约束筛选，严格改善在非空有限可行集上无环时有极大元。两项有理评分按词典序可逐次取最优。[unchanged](Syntax/Analysis/Optimal.lean#L66)：固定旧最优者 `x`，最优集保持不变 ⇔ 新评分下旧最优者均与 `x` 同分，其余可行者严格低于 `x`。[interval](Syntax/Analysis/Optimal.lean#L103)：非空有限集上取有理评分 `f,g` 和有理权重 `a≤w≤b`。若 `f+a·g` 与 `f+b·g` 的最优集相同，则 `f+w·g` 的最优集也与之相同 | [延长分支例](Syntax/Analysis/Preferences.lean)中父端取首音与末音的加权分数分别为 3 和 2+2w。权重 1/2 时并列。互换两项优先级或禁止首个候选会改变选择 |
| 36.4 投影 | [申克的带原号归约](Syntax/IndexedReduction.lean)、[层级读法](Syntax/Analysis/Hierarchy.lean)与[时间跨度归约](Syntax/Analysis/Reduction.lean)。节拍偏好依据上引 TSRPR1 | [commute_iff、projects_iff、retained_attack、unique_beat](Syntax/Analysis/Comparison.lean) 把同一跨度的两种中心分别作为常值投影，比较带原号的头音。保持同一前景树，或保留音独占最强拍且时间跨度遵守节拍偏好，均足以交换 | 单次起音必交换。自拟 E4 重奏例可保留后音，二分拍偏好前音。E4–F4 可取前音作跨度中心，原号归约无法把这两个异音缩成一个 |
| 36.4 ālāp | [Clarke 2017，Music Theory Online 23(3)](https://doi.org/10.30535/mto.23.3.3) 分析 Vijay Rajput 演唱的 Rāg Yaman。[原文](https://mtosmt.org/issues/mto.17.23.3/mto.17.23.3.clarke.pdf) 第 10–12 页第 5.3–5.10 段，APR1 比可感知时长，APR2 有 Sa 时选 Sa，APR3 两音皆非 Sa 时比较调式功能。例 6 的 Sa 与低 Ni 听感等长，APR2 优先 Sa。第 6.2 段允许 Ni 依附前后 Sa 的两种读法并存 | [candidates](Syntax/Analysis/Alap.lean#L18) 在无固定拍格下按指定声部筛出实际时长和可感时长均正的音。对任意有限音集，[longest](Syntax/Analysis/Alap.lean#L30) 取可感时长最长者；三项偏好取交后，有 Sa 时保留最长者中的 Sa（`has_sa`），无 Sa 时保留最长者中功能秩达到全局最高者（`no_sa`）。`Example.conflict` 中 Ni 与 Sa 的听感时长取 3 与 1 时冲突，改为 3 与 3 则共同选 Sa | 时长、音高位置、功能秩及取交均为库内选择。第 14 页第 7.4 段要求至少两音的旋律终止进行、末音延至跨度末尾或位于末尾，并可在外层分组作结构结束。[final_tone](Syntax/Analysis/Alap.lean#L64) 给必要条件。[closes_iff](Syntax/Analysis/SpanPreference.lean#L91) 给双向判据：至少两音，同声部，起音严格递增，符合外给旋律模式，末音在终点前起音并持续至终点或更晚，其声部与原号在外层结束位置表中。`Example.melodic` 自拟两音仅检验结束条件。原文另举 Ga–Re–Sa 与低 Ni–低 Dha–Sa |

### 爵士、序列与电子音乐

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 37.1 三全音替代 | [Lavengood《Substitutions》例 4](https://viva.pressbooks.pub/openmusictheory/chapter/substitutions/) 及[爵士规则](Syntax/Styles/Sources.md#爵士)。[Cecchetti 等 2023，第 673 页图 1(c)](https://doi.org/10.1177/10298649221122245) 列《Satin Doll》ii–V 与降 vi–降 II 的替代 | [tritone_substitution](Syntax/Jazz.lean) 交换三音与七音。[reharmonize_iff](Syntax/Styles/ModernJazz.lean#L92) 对两个不同和弦，假设两组配置均按同一规则通过 `voiced`，则允许重配 ⇔ 旋律非空且逐音属于两和弦含扩展音的音级集合之交。[tritone_line](Syntax/Styles/ModernJazz.lean#L140) 固定根音 `r`、`r+6` 的属七和弦，把两组 `voiced` 检查同旋律条件一起列入等价式右侧。`voiced` 要求配音合规且指定扩展均实奏。`mem_shared` 对任意两列九、升十一、十三音给出交集，只有升十一音增加另一和弦的根音 | 扩展种类、逐音判据与配音均属库内模型。旋律可用的根、五音与配音中实际奏出的音分别判定。Biamonte [书目](https://doi.org/10.30535/mto.14.2.2) 仅核题录 |
| 37.1 配音 | [默认规则](Syntax/Jazz.lean) 允许省略根、五音，要求三、七音，音高严格递增且不超过 127，跨度至多 16 半音 | [shell_exists、sharp_exists、sharp_line](Syntax/Styles/ModernJazz.lean) 对任意根音构造配音。默认音阶当且仅当不请求升十一音时有解。只给属七音阶增加 6 后任意扩展列均有解 | 自拟 C7 与 G♭7 的配置为 52、54、58 和 52、58、60。旋律 0、4、6、10 通过，增添 2 失败。强制根音或五音时原两组配置失败。提交 `e0439ec` |
| 37.2 调区 | Open Music Theory 固定版 [appliedChords.md 第 20–24 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/appliedChords.md#L20) 以调内大、小三和弦为主音化目标，离调属在后继和弦所属局部调内有属功能。[modalMixture.md 第 20 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/modalMixture.md#L20) 举同主音小调借用四级和弦 fa–le–do | [Changes](Syntax/Styles/Changes.lean) 取 ii7–V7–Imaj7、连续属七接大七、iv7–V7–Imaj7、逐中心 ii–V–I。`borrowed_sixth` 给 iv7 的降六级。`play_iff`、`follows_iff` 和 `preserves` 刻画替换末和弦、接续条件和链的终点 | 仅取十二音级。连续属七、借用七和弦和可替换范围为库内推广。[原 WJD 第 222 条](Syntax/Styles/ModernJazz.lean)第 8–13 小节止于 C♭，E♭、G、C♭ 三中心走了两步。`chart` 自行续一步返回 E♭，任一起点及方向首次回归均需三步 |
| 37.2 落点 | [爵士来源](Syntax/Styles/Sources.md#爵士)所列 O’Donnell 的强弱拍安排、Pinheiro 在图 16 前比较的行走低音方法，及 Lavengood 的三全音替代 | [Link、Walking](Syntax/Styles/Bebop.lean) 和 [mem_approaches、enclosure_iff、guide_iff、mem_walks](Syntax/Styles/Landing.lean)。两侧趋近音都须能单独连接前后强拍，二者之间也遵守最大跳进。属七导向音以半音进入主大七，七级上行主音，四级下行三级 | 包围与半音解决取库内严格条件。G7 至 Cmaj7 从 43 到 60 满足 17 半音位移上界。三次最多 5、末次最多 2 迫使中间三音为 48、53、58。58 既不在指定音阶中，又距目标两半音。到 48 则有 43、45、47、49 的解 |
| 37.3 蓝调 | [Cutting《Microtonal Analysis of “Blue Notes” and the Blues Scale》](https://doi.org/10.18061/emr.v13i1-2.6316)，Results 及表 2、3。15 份演奏共 1101 音，各自平均主音为零音分。三簇区间为 256.8–359.1、562.6–606.3、1006.7–1071.7，均值为 319.1、582.8、1037.9 音分 | [Band、grid_iff、measured_grid、inflection_iff、asymmetric](Syntax/Styles/Inflections.lean) 把三簇实测端点作闭区间。旧半径模型在半径不超过 162 音分时可逐簇转成八度内的对称区间。取任何公共半径都无法与三簇的整数格命中集相同 | 256.8 需至少 62.3 音分半径，380.0 离第一中心只有 60.9 音分却超出实测范围。[原呼应与十二小节和声](Syntax/Styles/Blues.lean)另检验。答句最早可在呼句末尾进入，固定低音型每小节按根音移调，取相对音级 0、4、7、9 为自拟例 |
| 37.3 段落 | Open Music Theory 同版 [popRockForm-functions.md 第 40、42、55、57、70 行](https://github.com/openmusictheory/openmusictheory.github.io/blob/a907aa015f7ec54b925ddb070d2d36aecd0dc705/popRockForm-functions.md#L40) 论副歌歌词固定、桥段对比作用及主歌歌词变化。四和弦循环另见[流行歌曲来源](Syntax/Styles/Sources.md#流行歌曲) | [Rotation](Syntax/Styles/Rotation.lean) 对和弦、段首重音、歌词边界及功能逐小节比较。给定一个可行旋转，全部可行偏移与其之差恰为各列共同周期。唯一段首固定偏移 | [VerseChorus](Syntax/Styles/Pop.lean) 与 [Accompanied](Syntax/Styles/Arrangements.lean) 联查自拟的 C–G–Am–F 两遍。主歌、副歌及桥段用不同旋律。重音仅在第 1 小节，歌词边界在第 1、5 小节。移四小节保和声和歌词边界，改变重音 |
| 37.4 说唱 | [Adams 2009](https://doi.org/10.30535/mto.15.5.1) 第 2–3 页第 4、8 段。节拍技法依次为押韵音节位置、重读音节位置、句法单位与小节的对应、每拍音节数。跨节是越过节拍边界的句法联系。提前或滞后起音另属发音技法。[Gran](https://doi.org/10.18061/emr.v11i2.5332) 转述 Ohriner 的韵类编号 | [Flow](Syntax/Styles/Flow.lean) 用同一句法编号的相邻音节判断跨小节，检查两起音间左开右闭区间是否含小节线。正整数倍细分同时放大音节时刻、伴奏击点、拍格周期及相位。韵组、重音选择、跨小节编号、每拍音节数和伴奏重合均保持 | 句法及韵类编号外给。自拟三音节时刻 3、4、5，首末押韵，前两音节同句。小节长 4 时跨节，改为 3 时不跨。单改拍格而不改起音时刻也会改变相位关系 |
| 37.4 摇滚与金属 | [原吉他指型、动机与鼓组](Syntax/Styles/Sources.md#摇滚与金属)及 McCandless《Metal as a Gradual Process》第 7 段起。周期合同判据见 [LayerFamily](Math/Meter/LayerFamily.lean) | [Polymeter](Syntax/Styles/Polymeter.lean) 用十六分音符作单位，只跟踪吉他动机首击、鼓组所选军鼓击点和人声所选重音。已知三层共同击点时，另加小节线可对齐恰需周期最大公约数整除相位差。等比细分后无额外共同击点 | 库内例以两个附点四分音符构成吉他动机，周期 12，军鼓周期 16 取相位 4，人声周期 10 取相位 6。三者在 36 模 240 同步，可与周期 12 的零相位小节线相遇，周期 16 的零相位小节线无解 |
| 38.1 | [十二音全音程例](Math/Transformational/Serialism.lean)，一般构造属库内模型 | [alternating_bijective、even_all_intervals、alternating_twelve](Math/Transformational/AllIntervals.lean) 交替列在正偶数阶遍历全部非零差 | 全部满足条件的音列末首差及奇数阶排除 |
| 38.2 行变换与同步 | 复用 [Serialism.rowAction、forms](Math/Transformational/Serialism.lean) 的 P、I、R、RI 和[多参数独立重排](Math/Transformational/TotalSerialism.lean)。序列与相位的音乐背景见[来源](Math/Modern/Sources.md#382-序列分组与相位) | [reblock_comp、reblock_forms、same_block](Math/Modern/Rows.lean) 把分块子群按逆像作用于列。`marginal_iff`、`pairing` 给单射列的计数与联合配对判据。`first_sync` 由 `sync` 和 `first` 证明同步首返为两个周期的最小公倍数 | `two_blocks` 中四项分为两块，整体反转保块，交换中间两项破坏分块。`interlock` 的 12 格移 2 与 8 格移 1 各需 6 和 8 轮，首次共同回归在第 24 轮 |
| 38.3 分音与采样 | 复用 [quantize、fm、ringMod_mem_fm](Math/Acoustics/Spectralism.lean)。有限边带与复指数采样条件见[来源](Math/Modern/Sources.md#383-量化分音与采样) | [merge、pitch_strict_iff、partial_order、alias_iff、in_band、sidebands](Math/Modern/Spectral.lean) 给同格、失谐保序、混叠及带内单射判据。量化半格向上，频带左闭右开 | `quarter_grid` 中 0 与 24 音分同格，25 音分量化至 50。`fm_sampling` 与 `fm_alias_across_band` 取载频 220 Hz、调制 110 Hz，采样率 8000 Hz 时一阶候选集可辨，220 Hz 时带内 110 与带外 330 Hz 混叠 |
| 38.4 曲段与声群 | [随机音乐与声群](Math/Expectation/Sources.md#随机音乐与声群)以窗内起音为单位。[有限状态模型](Math/Modern/Sources.md#384-有限随机过程与声群)用行和缺额表示当步终止概率 | [reachable、rule_iff、bounded、termination、total_probability](Math/Modern/Chance.lean) 给正权路径及终止条件。`correlated`、`independent`、`two_clouds` 比较协方差和与两两独立情形 | `refrain_coda`、`refrain_terminates` 中主段自返概率 1/2，转入尾声与直接结束各为 1/4。恰在 0、1 次转移后终止的概率为 1/4、3/8。`unbounded` 给步数无统一上界的单状态例。`duplicate_count` 中同一计数复制两次，方差从正值 v 变为 4v |
| 38.5 磁带与信号 | 复用[房间响应与混响](Math/Sound/Sources.md#房间响应与混响)的离散卷积背景。剪接、插零及反馈为[库内模型](Math/Modern/Sources.md#385-磁带与离散信号算子) | [scaled、commute_iff、shift_fir、stretch_fir、causal_fir、stretch_loop](Math/Modern/Tape.lean) 给时移与伸缩条件。`causal`、`linear`、`stable` 对正延迟递归给因果性、线性和反馈绝对值小于 1 时的稳定界 | `old_delay_fails` 中先延迟 3 格再插零伸缩两倍，单位脉冲移至第 6 格。先伸缩再沿用旧延迟，脉冲在第 3 格。`signal_nonlinear` 用两份单位脉冲检验信号控制增益对叠加的破坏 |

### 谱字、旋法与合奏

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 40.1 | [赵凤珠 2011–2012 教学字表与吴新雷第 115–116 页](Syntax/EastAsia/Sources.md#工尺谱-gongche) | [shift_iff、shared_shift、uniform_iff](Syntax/EastAsia/Gongche.lean) 在两次译谱成功且「上」同高时，非空串全乙的移调量为 −12，无乙为 0。任意两表的恒差、唯一性与空串分别见 [table_shift、unique_shift、empty_shift](Syntax/EastAsia/Practice.lean) | 四与士同音。一与乙的候选关系是自拟的借字测试。`candidate_iff`、`independent`、`inconsistent_loan` 区分逐位选取和全篇同字同解 |
| 40.2 | [《梅庵琴谱》图七与十三徽](Syntax/EastAsia/Sources.md)以同弦理想弦长为参照 | [mirror_harmonic、sound_retune](Syntax/EastAsia/Qin.lean) 对照 [pressed、unison_iff、fingerings_iff、possible_iff](Syntax/EastAsia/Practice.lean)。十三正徽的零基下标 6 为唯一镜像按音同高位置。按给定合法相邻关系逐音求指法路径 | 正调二弦九徽按音与五弦散音同为 27/16。`disconnected` 中同弦同指的按滑约束排除了向散音的转移 |
| 40.4 | [福建南音网与徐英辉所述丝竹支声](Syntax/EastAsia/Sources.md)。每组增加一个上倚音，倚音取正时值并严格短于原音 | [phrase、unmarked、unique_iff、optional_pair、displaced](Syntax/EastAsia/Practice.lean) 对任意整句证明带标记归约。允许单音自成一组时，缺少标记的唯一读法要求没有可作一组的相邻正时值下行大二度 | 两支声骨干同为 `(60,4),(62,4)`，各长八拍。首个本音分别在第一、二拍时值之后进入。例中放宽逐一同步 |
| 41.1 | [日本艺术文化振兴会六调、渡物、《越天乐》](Syntax/EastAsia/Sources.md#日本雅乐-gagaku) | [repeat_transfer、per_visit、silent_visit](Syntax/EastAsia/Versions.lean) 证明固定换调与按段反复交换。保留段界时两套移调量仅须在访问到的非空段上相等。[edition_unique](Syntax/EastAsia/Editions.lean) 将一至三遍的唯一目标等价为源版本合规且目标属律类 | 平调 `[4,9,4]` 转黄钟调为 `[9,2,9]`。把中音换成 4 仍可合调，却不满足指定移调。空段不约束位移 |
| 42.4 | [北印度 OnSam](Math/Global/Indian.lean)，末击计为 1 | [repeated_return](Math/Global/Indian.lean) 以 Bézout 等式求正长解。三次时恢复 `fixed_gap_mod` | 南印度分组和细分约定 |
| 43.1 | [Alsiadi 的 53 格近似](Math/Global/Sources.md#阿拉伯四音列与甘美兰音分)。24 格表独立给定。中心、连接音子集、有向边和终点由库内选取 | [preserves、transport、ratio_exact](Syntax/Traditions/RoutesWest.lean) 对任意逐音换标将全路径条件化为单步条件。目标按源边取像时，反向成立恰好要求每条边的许可在每个比值原像上恒定 | `fifth_paths` 取 14 与 31 同标 3/2，作为指定频率比的比较。`false_pivot` 把 7 与 14 合并后误收一步。两套图各自保留节点 |
| 43.2 | [Özkan 的 Rast、Sofyan 条目及 53 格](Syntax/Traditions/Sources.md#土耳其-rast-与-sofyan)，[Alsiadi 近似](Math/Global/Sources.md) | [opening_separation、mapped_opening](Syntax/Traditions/Turkish.lean) 给首段 17 的障碍；[common_path、durations、keep_usul](Syntax/Traditions/RoutesWest.lean) 将 17 改为 16，44、48 改为 47，保留整数八度 53、严格走向、回归与时值 | `collision` 揭示改 44 为 40 只保音级归属。库内保序结论逐分支成立；合并两种下行表后 44 和 48 同像 |
| 43.3 | [During 的 DASTGĀH、FORŪD 及 Čahārgāh 中心](Syntax/Traditions/Sources.md#波斯-čahārgāh)，指定曲调片段与独立收束 | [path_shift、different_centres](Syntax/Traditions/Persian.lean) 以主音相对格位与累计时值区分走向和停驻。[discriminate、forud_iff](Syntax/Traditions/RoutesWest.lean) 在前段合法时归结为收束判别 | 库内约定至少两音且严格下行至主音。8、3、0 与 3、8、0 有相同音集和末音，只有前者合规 |
| 44.1 | [巴厘与爪哇来源](Syntax/Traditions/Sources.md)。Ellis 1885 给音分表；Heins（1970）第 114 页注 22 举一锣四段的实例；[Ishida 2008，第 479 页](https://doi.org/10.1163/22134379-90003652)给 gendèr 或 gambang 的两套键位 | [complementary_iff、splits_iff、split_count](Math/Global/Gamelan.lean) 休止格可自由选择，其余掩码由发声部唯一确定。[JavaCycle](Syntax/Traditions/JavaCycle.lean) 的 `instrument`、`kenong_origin` 分别检验单件乐器可奏和段界细分的唯一原像 | lima、nem 同用 12356，barang 用 23567。键位限制针对指定乐器，曲中可有经过音。`measured` 中的音分配对和统一细分为库内设定 |
| 44.2 | [时间线、三对二、Agbe 领答和 Fürniss 的 Aka 谱例](Syntax/Traditions/Sources.md)分取独立来源。Perman 2020 第 64–65 页、Peterman 2010 第 237、239–240 页为不同 Shumba 记录。Conklin 与 Weisser 表 16.2 给 bagana 指位与近似音 | [合奏](Syntax/Traditions/Ensembles.lean)的 `unique_answer` 用稳定子刻画延迟。[VoiceCycles](Syntax/Traditions/VoiceCycles.lean) 的 `Response.unique` 对任意允许移位集合判定分解唯一性，`Aka.labels` 判断交换，`Shumba.bass` 取 Perman 低音，`Shumba.recover` 取 Peterman 双手与 H 行，排除五格解 | `right_phase` 区分旧练习与 Peterman 的右手起点。`Bagana.distinction` 以 tezeta、anchihoye 对照，`strings` 判定 3、4 弦同音交换。Bati、Ambassel 需外给音表，Emiru 等录音分类仅核名称 |

### 声学、听觉和演奏

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 45.1 | [项目弦与气柱资料](Math/Sound/Sources.md#弦气柱和模态) 列 OpenStax `16.4、16.7、17.5 及 Smith 的 Modal Expansion。[Rigaud、David、Daudet（2013）](https://doi.org/10.1121/1.4799806) `II.A 式 (1)–(3) 取柔弦基频 $F_0=\sqrt{T/\mu}/(2L)$，圆截面弦的 $B=\pi^3Ed^4/(64TL^2)$ 和 $f_n=nF_0\sqrt{1+Bn^2}$。另核 [Shah、Välimäki（2020）](https://doi.org/10.3390/app10061983) 第 3 页分音式 | [Waves](Math/Sound/Waves.lean) 与 [Orthogonality](Math/Sound/Orthogonality.lean) 在 $[0,L]$ 逐个核实光滑振型的端点与正交积分。[Expansion](Math/Sound/Expansion.lean) 用 [Mathlib v4.34.0 的圆周傅里叶级数](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/Fourier/AddCircle.lean) `hasSum_fourier_series_L2` 和 `hasSum_sq_fourierCoeff` 在系数子空间内配对，归一平方积分按正阶或正奇阶求和。一般 $L^2$ 元素按几乎处处相等识别 | [Stiffness](Math/Sound/Stiffness.lean) 的四阶系数 $B_4=\pi Ed^4/(64\mu)$ 取简支边界，位移和二阶空间导数同为零，库内推得 $B=\pi^2B_4/(c^2L^2)$。$E,d,T,\mu$ 分别为杨氏模量、直径、张力、线密度。库内序号 $k$ 对应 $n=k+1$。实际首分音 $f_1=F_0\sqrt{1+B}$。[Miranda Valiente、Squicciarini、Thompson（2022）](https://doi.org/10.1121/2.0001685) `2.A 对照简支正弦振型和角频率，线密度与刚度参数按 Rigaud 等换算 |
| 45.1 阻尼与耦合 | [Lelas、Pezer（2025）](https://doi.org/10.1088/1361-6404/ad9559) 作者稿式 (1)–(3) 给 $ma=-bv-kq$、机械能 $E=(kq^2+mv^2)/2$、$E'=-bv^2$。质量 $m>0$，置 $d=b/(2m)$、$\lambda=k/m$，得到 $v^2+\lambda q^2=2E/m$ | [Oscillator](Math/Sound/Oscillator.lean) 的二次式对任意 $\lambda$ 均有导数 $-4dv^2$，机械能解释取 $\lambda≥0$。$d≥0$ 时二次式非增，导数为负还需 $d>0$、$v≠0$ | [等质量双振子](Math/Sound/Scene.lean) 按刚度矩阵分类。连接弹簧刚度严格为正时特征值分裂，只有零耦合时存在单侧运动模态 |
| 45.2 | [《Auditory Neuroscience》第 3 章](https://auditoryneuroscience.org/htmlEd1/Chapter3.html) 的周期性与音高。依据[项目既有章节对照](Math/Sound/Sources.md#缺失基频)，本批未核原书页码。正整数阶和逐分音绝对容差取库内定义 | [order_fundamental、missing_iff、bounded_compatibility、small_compatible](Math/Sound/Resonance.lean) 将精确频率支集落实为有限谱，给出正下界上的有限闭区间检验，误差为零恢复精确拟合 | `order_examples` 取 `{2,3}`、`{2,4}`、`{6,10,15}`。200、300 Hz 允许 3 Hz 误差时 101 Hz 相容，精确拟合时排除。任何不超过正容差的正基频均相容 |
| 45.3 | 已核 [Peeters 等（2011）](https://doi.org/10.1121/1.3642604) §III.B 及 §III.B.2，第 2907–2908 页，式 (7)、(8) 为归一化权重下的质心及谱展宽。原文允许多种谱输入，库内选择分音振幅平方。[模态与音色资料](Math/Sound/Sources.md) 载 Smith 的衰减振子和 [Barthet 等（2010）](https://doi.org/10.3813/AAA.918322) 的起音区间书目，后者未取得正文 | [Levels](Math/Sound/Levels.lean) 在共同阻抗下从有限样本能量除以时长和面积，推出强度可加恰当乘积和为零。正均方根压力比的 20 倍常用对数给强度级差。[Gain](Math/Sound/Gain.lean) 用单射保留分音并推导加权标准差与时移规律 | 单位常压样本与其相反数合并后强度为零。带内功率采用忽略交叉项的谱模型。能量、方差和包络变换为库内推导 |
| 45.4 | [Allen 与 Berkley（1979）](https://doi.org/10.1121/1.382599) 及 [Joyce（1975）](https://doi.org/10.1121/1.380711) 为[项目房间模型](Math/Sound/Sources.md#房间响应与混响)列出的书目。逐路径独立方向和几何增益上界为库内假设，未核论文全文 | [arrivals、reflection_tail、finite_decay_iff](Math/Sound/Propagation.lean) 将有限路径求和化为卷积，用 Mathlib 的 `norm_sub_le_of_geometric_bound_of_hasSum` 控制余项。扩散场以能量比百万分之一为阈值 | 两条距离 2、反射系数 1 和 −1/2 的路径，方向比为 1 和 2 时抵消，等方向单位增益时余 1/4。零吸声下能量恒为 1 |
| 46.1 | [Sethares 1993](https://doi.org/10.1121/1.408175) 第 1218 页图 1 前的同度纯音。有限正振幅双谱的窄带结论属库内推广 | [cross_derivatives、cross_alignment_minimum](Math/Acoustics/Sethares.lean) 有重合分音时单侧导数由重合权重的一半乘参数界定 | 固定宽带下的失败例 |
| 46.2 | 已核 [Parncutt 等（2018）](https://doi.org/10.1080/09298215.2018.1477804) §3.2.4 图 5 的粗糙度模型和 §3.2.5 图 6(a) 的音级类谐和度模板，`000010` 计入音程类 5 的 2:3 和 3:4，`000120` 纳入大三度。[Cousineau 等（2012）](https://doi.org/10.1073/pnas.1207989109) 图 1B 前区分粗糙度和合成谱与单音谐波列的相似性 | [finite_optima、common_iff、octave_comparison](Math/Acoustics/Criteria.lean) 复用 `crossCurve`，谐和度另取固定阶 `m,n` 的分音频差平方负指数按振幅乘积加权，Hz 为频率数值单位。对数调律误差及精确共同周期为库内定义。[rough_tail、harmonic_tail](Math/Acoustics/Tails.lean) 要求两列正振幅分别可和 | 以同一纯音及其频率倍乘为例，在 `[1,2]` 上粗糙度选 1，二比一模板选 2，纯五度误差选 3/2，共同周期最短时取 1 或 2。无穷谱按有序分音对索引，重复分音保留 |
| 46.3 | 已核 [Moore（2008）](https://doi.org/10.1098/rstb.2007.2152) §2(a)，功率谱模型取长期功率谱，忽略掩蔽物短期波动。等效矩形带在相同峰值传输下通过相同白噪声总功率。[Jesteadt 等（1982）前向掩蔽](https://doi.org/10.1121/1.387576) 仅有书目。通带含端点、功率平方根、特定阈值和双向有理衰减函数为库内选择 | [compressed_iff、bandPower_strict_iff、temporal_gain、no_static_decoder](Math/Sound/Masking.lean) 压缩同时作用于阈值和探测功率，增宽频带须纳入新分音才严格增大带功率。共同正增益等价于把静听功率除以增益平方 | 静听功率 3/4、掩蔽系数 1/2 下，两个同频单位幅度纯音共同增益 2 后原掩蔽消失。前后向衰减率 1 和 3 的另一例在相反延迟下判定相反 |
| 46.4 | [Shinn-Cunningham、Santarelli、Kopco（2000）](https://doi.org/10.1121/1.428447) 摘要述远源混淆锥，§I 第 1628–1629 页式 (2) 以固定路程差定义两点接收器的等时差面。[Hukin、Darwin（1995）](https://doi.org/10.3758/BF03206505) Discussion 首段对比实验 2、3，起音不同步的影响随音高匹配和元音辨认任务而异。远场水平正弦投影、严格共起音和两帧观察保留重数均为库内假设。[既有书目](Math/Sound/Sources.md)所列《Auditory Neuroscience》第 3 章、[Middlebrooks 与 Green（1991）](https://doi.org/10.1146/annurev.ps.42.020191.001031) 与 Bregman（1990）本批未取得正文 | [greatest_decodes、directions_iff、onset_partition](Math/Sound/Identification.lean) 以频率支集、平面波时差及给定角度的双耳响应、时刻相等分别作判据。[frame_iff、solutions、unique_iff、coherent_iff](Math/Sound/Streams.lean) 按两声部两帧的轨迹多重集区分连接 | 200、300 Hz 也能拟合 50 Hz。前后同级差时可有相同时差。忽略两差符号后交换双耳可左右混淆。不同声源同时起音会被归为一组。自拟 C4、G4 至 D4、F4 两种轨迹在每步至多五半音时均可行，至多两半音时唯一 |
| 47.1 | [Parncutt 等（1997）](https://doi.org/10.2307/40285730)《An Ergonomic Model of Keyboard Fingering for Melodic Fragments》Enumeration of all possible fingerings 一节及表 1 的右手 MinPrac、MaxPrac。相邻两指倒序时将半音差取相反数。原文 Spans Between Next-to-Consecutive Notes 一节的规则 4 属三音评分 | [Fingerings](Syntax/Instruments/Fingerings.lean) 枚举有向半音差列上的全部相邻可行指序。$n≥1$，只禁止相邻同指时为 $5·4^{n-1}$。原例 C4、E4、G4 对应半音差 4、3，80 种候选按十组指对跨度筛至 24 种，指号 1 至 5 映为 0 至 4 | 本项采用可行性条件。三音评分需另记前两音。[Keyboard.Compatible](Syntax/Instruments/Keyboard.lean) 另查同时持键，允许长音内换指 |
| 47.1 乐器状态 | [项目乐器来源](Syntax/Instruments/Sources.md) 第 16–21 行列换指、踏板、吉他和弓弦规则。第 25–26 行列管乐耗气和歌者换声区。Miller 等（1994）本批未取得正文。打击乐每手各有音域和恢复时间属于库内假设 | [Paths](Syntax/Instruments/Paths.lean) 按声部号与事件编号恢复选择，复用 [Windows.Walk](Syntax/Polyphony/Windows.lean)。[Playing](Syntax/Instruments/Playing.lean) 取换指、延音、换把及弓程，另以三次击奏对照同手与交替。[Vocal](Syntax/Instruments/Vocal.lean) 合并气量和上个发声机制，保留原音区、换声区、歌词重音和换气条件 | [Air.full_iff](Syntax/Instruments/Air.lean) 对非负有理数代价列证明按全部允许位置分段的容量判据，额外换气只会增加可用气量。`refill_iff` 按 [Breath.run](Syntax/Instruments/Breath.lean) 的时间与正耗气率限定。C4、C5 中间休止一拍时各段耗气 2，略去换气则耗气 4。初始容量 1、代价 3 和 −2 给负代价反例 |
| 47.2 | [MusicXML 4.0](https://github.com/w3c/musicxml/blob/v4.0/schema/musicxml.xsd#L6358-L6380) 的 transpose 给出记谱到发声的加数，diatonic 和 chromatic 均不计 octave-change。第 2950–2954 行说明 double 另加八度倍奏及 above 方向，第 1817–1822 行 semitones 可取小数 | [rangeEquiv、concert_iff、octave_change、doubles_iff](Syntax/Instruments/Transposition.lean) 在整数拼写坐标加 $(d+7o,c+12o)$。倍奏按[两个有效席位](Syntax/Instruments/Orchestration.lean)检查目标谱写声部，八度方向取正负一。[decode_iff](Syntax/Instruments/Transposition.lean) 复用[观察分解](Math/Observation.lean)，对音域内任意正频率表，能从可实现的频率唯一复原谱写音当且仅当该表单射 | 谱写移调限整数半音。练习音域下短笛 D4 发 D5，C4 越界。实音只按键号调弦时长笛的升 C4 和降 D4 同频。自拟调弦把 C4 到 E4、G4 到 B4 的频率比分别调成 5/4 与 81/64，二者的书面音程相同 |
| 47.2 织体 | [项目来源](Syntax/Instruments/Sources.md)「配器与织体」节引 Brady 与 Hamm 的 [Texture](https://viva.pressbooks.pub/openmusictheory/chapter/texture/)。本批沿用 [Texture](Syntax/Instruments/Texture.lean) 自定判据，两声部都变音且互有音内起音时判为复调，起止一一相配、首声部有变化且同时有不同音高时判为同节奏 | [mark、forget、split_ensemble、sections_iff、multiplicity](Syntax/Instruments/Allocation.lean) 按功能、乐器和奏法分组，实音用 [Sounding.Note](Core/Sounding.lean) 记录。按书面音高拆分时弃去的音用等长休止替代，重组保留每个标记音符的重数 | 自拟下声部 C4 两拍接 D4 一拍，上声部 G4 一拍接 A4 两拍。把两个长音各分为两次一拍的同音，四个起音变成六个起音，两声部从互有音内起音变为同节奏。按半开区间在任意非负有理时刻观察，音高多重集相同 |
| 47.3 | [Part.level、mix、Balanced](Syntax/Instruments/Ensemble.lean) 取自然数频带权重，单音内不变。[听觉模型](Math/Sound/Hearing.lean) 以带内能量及听阈定义掩蔽 | [latest_onset、balanced_iff、clear_throughout](Syntax/Instruments/Orchestration.lean) 用 [ordered](Syntax/Alignment.lean) 排除同一轨道内重叠的音，回到不晚于观察时刻的最近起音。逐时满足 `Calibration` 且余量至少为一时全程无掩蔽 | `crescendo_missed` 中伴奏强度 2t 在音内增长，只检查起点会漏掉 3/4 处对主音 1 的超越 |
| 47.4 | [Datseris 等](https://doi.org/10.1038/s41598-019-55981-3) 式 (1) 以每拍 960 tick、基准拍对齐节拍器为近似，按离拍位置计算比率，再对曲中比率取均值。[Honing、de Haas（2008）](https://doi.org/10.1525/mp.2008.25.5.471) 摘要述比率随整体速度变化 | [ratio、ticks](Math/Performance/Transform.lean) 对整数位置 $p$ 取 $x=(p\bmod960)/960$ 得比率 $x/(1-x)$。[splitPoint](Math/Performance/Groove.lean) 以 $r/(1+r)$ 给逆向换算。[Grid.realizes、Grid.map_marks、Grid.warp_comp](Math/Performance/Breakpoints.lean) 把单折点复合推广到同长的任意有限有序折点列 | 固定拍格、固定折点、分段仿射及比率范围 $[1,3]$ 是库内选择。自拟两折点将 $1/2,3/4$ 送至 $2/3,5/6$。逐曲均值和速度依赖未作模型参数估计 |
| 47.4 事件次序 | [Cancino-Chacón 等（2018）](https://doi.org/10.3389/fdigh.2018.00025) 分列速度、时刻、力度、音准和运音，相邻起音间隔取相邻起点之差。[乐器来源](Syntax/Instruments/Sources.md)「管乐、人声与乐句」节末段说明库内起音、时长和力度变换约定 | [timing、independent_commute、coupled_difference](Math/Performance/VectorField.lean) 将两端都送至新时刻，独立力度与时间变换交换。[gate_order、crescendo_order、gate_end、gate_reattack](Math/Performance/Transform.lean) 比较时长乘正数、随起音线性渐强与时间映射两种先后次序，并检查句尾与同音的前止后起边界 | 自拟谱例将一拍先减半再加三连音摇摆得 2/3 拍，反序得 1/2 拍。另取[平滑周期变速](Math/Performance/Tempo.lean)，它固定 1/2 拍却提前 2/3 拍，与三连音摇摆不交换 |
| 47.5 | Mathlib v4.34.0 的 [Picard–Lindelöf 条件](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/ODE/PicardLindelof.lean#L79-L88)与[存在唯一性](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/ODE/ExistUnique.lean)第 70、156、278、340 行分别给闭区间解、初值邻域解、开区间和全空间的唯一性。演奏坐标和显式流取自 [VectorField](Math/Performance/VectorField.lean) | [positive_local、global_solution、same_sample、commute_iff](Math/Performance/Trajectories.lean) 将局部解限制在时长为正的邻域。若时间连续、状态统一 Lipschitz 且范数至多 $L$，在 $[-r,r]$ 取初值中心半径 $Lr$，利用重叠区间唯一性拼出全时解。给定全时自治流，变换的微分保持生成场当且仅当它与任意流时交换 | 全时存在结论取整个四维实空间。正时长另由局部连续性或显式变换证明。现有渐强和时长缩放的生成场无全局范数上界，二者已有显式全时流。渐强与时长缩放交换，渐强与起音平移仅在至少一参数为零时交换 |
| 47.5 采样 | Mathlib 的 [Set.EqOn.closure](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Topology/Separation/Hausdorff.lean) 和 [Metric.mem_closure_iff_infDist_zero](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Topology/MetricSpace/HausdorffDistance.lean) 支持闭包上的连续延拓及点到非空集合的距离判据。按谱写起音取轨迹值为库内约定 | [ambiguous_iff、smooth_alternative、score_iff、same_score](Math/Performance/Sampling.lean) 对不稠密采样集沿力度坐标加距离函数，空集加常数。有限起音集合 $S$ 可加 $\prod_{a\in S}(t-a)^2$，得到光滑扰动，严格在采样外提高力度 | 固定同一个对状态统一 Lipschitz 的场时，共同一次采样就使两条全时解相等。自由轨迹例取 C4 起音 0、E4 起音 2，按各自起音为流参数取渐强样本，力度为 0、4。两起音间的第 1 拍扰动值为 1 |
| 48.3 | [InfoTheory](Math/Cognition/InfoTheory.lean) 有限概率，熵以比特计。`impossible` 和 `missing_support` 分开处理惊奇度与相对熵的无限值 | `cross_strict`、`entropy_max_iff` 给严格性和等号。[divergence_chain、data_processing_eq、kl_processing、mutual_nonneg、mutual_processing](Math/Cognition/Processing.lean) 分解相对熵，处理确定性观察的互信息。提交 `49616b5`、`e07e1de` | 有限相对熵等号以原分布能按模型条件分布恢复为条件。三类观察为自拟谱例 |
| 48.3 支集 | 在上述有限概率模型内把输出取为任意有限类型，允许零质量与模型支集遗漏 | [Inference](Math/Expectation/Inference.lean) 的 `kl_processing_iff` 分两种情形。源支集被覆盖时，等号等价于逐点按模型纤维条件概率恢复。源支集未被覆盖时，等号等价于合并后仍遗漏一个正质量输出 | `lossless_iff` 将零条件熵等价为在正质量处单射。`listening_information` 用三个音程比较删除音区与合并节奏的损失。蓝图 `thm:p4prob-support` |
| 48.4 | [有限系综](Math/Cognition/Ensemble.lean) 固定允许集、实值能量和正温度。允许集非空使配分函数为正。树和谱的代价可分别指定 | `minimum_iff`、`zero_temperature` 给自由能极小解与正侧极限。[FibreWeights](Math/Expectation/FibreWeights.lean) 的 `projection_iff`、`cooling_projection` 将投影律相等化为逐纤维交叉相乘，降温后按每个纤维内的最优树数分配质量 | 若许可和能量只取决于谱，投影前的额外因子为树数。`unequal_readings` 取等能量的两谱，`melody_reversal` 另取不同树代价。蓝图 `thm:p4prob-ensemble`、`thm:p4prob-fibres` |
| 48.5 | [Pearce 与 Wiggins 2006，377–405 页](Math/Expectation/Sources.md#语料估计与风格统计)提供可变阶上下文背景。最高阶命中回退、凸组合与首次终止计权是库内规则 | [ContextKeys](Math/Expectation/ContextKeys.lean) 的 `longest`、`key_predict`、`upper_iff` 与 `independent_given` 区分截断后缀、上界取等和给定全部视角记录的条件独立。[Derivations](Math/Expectation/Derivations.lean) 的 `sum_paths`、`normalized_iff` 对任意初态给有限派生归一与存活质量趋零的等价 | 给定上下文质量为零时仍使用联合质量乘积等式。`musical_rules` 用一次规则选择给两棵树同一旋律。蓝图 `thm:p4prob-grammar`、`thm:p4prob-traces` |

### 形式语义、符号与观察

| 编号 | 来源或依据 | 模型与声明 | 适用范围与缺项 |
| --- | --- | --- | --- |
| 49.2 | [Mazzola 2002 附录 E.3](Math/Topos/Sources.md) 第 1090–1091 页 Definition 140、Sorite 13 与 E.3.1 前的空模约定。`6.2.1 第 62 页注 19 另论整数零模选点，第 63 页图 6.9 示同音异名 | [模地址](Math/Topos/ModuleAddress.lean) 的 `Change.ext` 保留标量同态。[空地址](Math/Topos/EmptyAddress.lean) 的 `Indexed.fromEmpty` 对任意目标给出与保幺环同态的双射，`no_incoming` 排除普通模到空模的态射，`scalar_id`、`scalar_comp`、`named_pull` 处理复合与变址 | `initial` 由整数环的初性导出。`distinct` 用两投影区分同点函数的箭头。`zeroData`、`zeroEquiv`、`enharmonic` 说明零模选点和升 F、降 G 的读数。单一附加初对象的 `Extended` 仅作比较。蓝图 `thm:p4-indexed-empty` |
| 49.3 | [Mazzola 2001 稿 §2.2，第 13–15 页](Services/Formalization/README.md#音乐拓扑斯的定义与证明)与 [2002 专著 §6.2.2，第 63–64 页 Definition 3](Math/Topos/Sources.md)采用非空形式名、五类框架与从空间到框架的标识。[2004 后记，第 81 页](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/81.htm)保留四类，[第 82 页 Remark 2](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/82.htm)以单点图实现改名 | [Diagram](Math/Topos/Diagram.lean) 的 `Body.frame`、`identifier_iff`、`asSingle_recovers`、`rename_iff` 区分单态、满射和改名。给定互异非空名、逐项允许条件和所有前驱输入上的构造函数，`schedule_iff`、`Program.existsUnique`、`Program.independent` 在有限无环依赖下给唯一解及排序无关性。`Body.revise` 仅将 Syn 替换为单点 Limit，`Entry.recover`、`Entry.image_iff`、`Program.revise_resolves` 保留已求值的标识、像和引用 | `PitchExample.swapped` 比较音级改名和取幂的两种先后次序，`self_reference` 排除单点自环，`missing_coordinate` 表明单态可以缺少原像。时间窗 [Form](Math/Topos/Forms.lean) 的幂采用逐窗取幂再层化。蓝图 `thm:p4-diagram`、`thm:p4-revision` |
| 49.5 | [Mazzola 2002 §6.5，第 86 页](Math/Topos/Sources.md)以无穷乘积解 `Limit(Pitch,PitchSequence)`，另讨论不同解。良基、保持性和终性为库内条件与推论 | [Recursion](Math/Topos/Recursion.lean) 的 `Named.wellFounded_unique` 处理良基依赖；`initialAlgebra`、`terminalCoalgebra` 分别要求相应链的余极限或极限存在且被保持。对任意小索引族和后继 σ，`Sequence.terminal` 直接构造 `(FX)ᵢ = Pᵢ × X_{σ(i)}` 的终余代数，`trace_natural` 给变址相容性 | `SelfReference.no_solution`、`multiple_solutions` 比较交换与恒等自指。`Duet.period`、`notes_read` 取 C、E 交替。蓝图 `thm:p4-recursion`、`thm:p4-named-recursion`、`thm:p4-streams` |
| 49.6 | [时间窗上的局部作品](Math/Topos/Sources.md)为库内层模型。交窗坐标双射与各子窗限制交换 | [Descent](Math/Topos/Descent.lean) 的 `Transition.cocycle_iff`、`localEquiv` 给三重交复合条件与各局部读数可恢复的关系。`global_iff` 只论已覆盖部分，`realize` 加开覆盖及公共坐标系后回到原层 | `exact_names`、`unique_class`、`distinct_names` 区分固定名称与忽略改名。`ThreeBeatExample.inconsistent_titles` 对照标题冲突，`corrected`、`wrong_key` 对照第二窗升半音后的校正与直接粘合。蓝图 `thm:p4-descent`、`thm:p4-transition` |
| 51.5 | 有限源和输出的库内模型，按确定性映射合并质量，允许任意并列众数 | [Distribution.push、entropy_chain、projected_mode](Math/Cognition/Projection.lean) 给出归一、熵损失及无损特例。[mode_iff、mode_image_iff](Math/Expectation/Inference.lean) 比较同纤维其他质量的增益和原概率差，再排除像外并列项 | 质量 5/12、4/12、3/12 的代价取负自然对数，温度为一。[melody_reversal](Math/Expectation/FibreWeights.lean) 中后两项指向同一旋律，合并后为 7/12。蓝图 `thm:p4cross-readings`、`thm:p4prob-fibres` |
| 49.4 | Mathlib [子对象分类子](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Topos/Sheaf.lean)及 [预层指数伴随](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Monoidal/Closed/FunctorToTypes.lean) | [powerSubobject、power_natural、powerSections](Math/Topos/Power.lean) 用笛卡尔积、交换同构与拉回表述自然性。[truthOpens、internalThree、rawTwo、discreteRaw、discreteTruth](Math/Topos/TerminalPower.lean) 分别处理闭筛、逐窗直接像及层化 | 谢尔宾斯基空间的三对二及离散底空间的整体截面等价针对终对象。任意预层在离散底空间上逐窗取幂再层化，截面为逐点子集族 |
| 50.1 | [Walton、Richardson、Chemero 2014 图 1 附近](https://doi.org/10.4018/ijsss.2014070102) 分列生成过程留下痕迹和接受者回应痕迹。号角与进行曲采用[库内规则](Syntax/Analysis/Sources.md) | [possible_refinement、allows_iff、reception_iff](Math/Observation.lean) 表述语境缩小和解释包含条件。[decoder_iff、context_iff、context_resolves、Example.strict_refinement、Example.receiver_disagrees](Syntax/Analysis/Semiotics.lean) 证明同一痕迹可有不同意图，语境可消歧，解释集与意图像也可相互不包含 | 只在可实现痕迹上要求唯一正确解码。`empty_convention` 给空解释反例，逐个解释正确仍需非空才能解码 |
| 51.1 | 观察函数的像与纤维，库内一般命题，复用 23.1 的等音拼写、和声终止与 50.1 的意图模型 | [unique_factor_iff、refine_observation、enharmonic_loss](Math/Observation.lean) 不要求定义域非空，像上唯一分解等价于在每条纤维上常值。[cadence、sets、intention、spectrum](Syntax/Bridges/Recovery.lean) 逐项给出能恢复的属性和同一观察下取值不同的属性 | 外声部可判定外声部终止，内声部解决会改变全谱许可；移调轨道保留基数，指定音级的成员关系可变；相同谱面线索可对应不同意图；同一分音集允许相差八度的基频。蓝图 `thm:p4cross-recovery` |
| 51.2 | 复用 24–26、29、39 的调律、支集与循环差分，库内比较同构和一般加法同态的推论 | [translate、stabilizer、differences、spectrum](Syntax/Bridges/Cycles.lean) 对任意正阶循环群同构证明平移、稳定子和差分换元；复值函数求和取模的等式可特化为字符。`pairs` 对任意交换群的有限子集和到循环群的加法同态按纤维重数计有序音对 | `comma` 把同度、纯律大三度和五度相生大三度投至十二等分，两种三度均为第 4 步，零差按重数为 5、按支集为 2；五十三等分分到第 17、18 步。蓝图 `thm:p4cross-cycles` |

### 版本、偏好与跨理论关系

| 编号 | 版本与范围 | 形式化及附加条件 |
| --- | --- | --- |
| 36.2 | [Clarke 2017](https://doi.org/10.30535/mto.23.3.3) §2.4 转引 GWFR1，§5.2 引 GPR2a，§6.3 引 GPR6 与 TSRPR4，§5.4 列 TSRPR1、2、3b、5、6b，§7.3–4、7.8 引 7–9，§8.8 引 PRPR1。第 28 页注 24 引 TSRPR2b | 第 7 条在 ālāp 中经过改写。2 和 6b 的评分外给。`joint_stability` 把 `PrefersSpan` 与 `PrefersMeter` 附加在 [FourLayers](Syntax/Analysis/Reduction.lean) 上。`Projective` 允许非降时刻，[Matches](Syntax/Analysis/Grouping.lean) 要求严格递增。`numbered_projective`、`tied_order` 比较同时起音的编号。Clarke §7.4–5 的 Ga–Re–Sa 与 `Alap.Example.close` 分列 |
| 48.6 | [Xenakis 1992 第一章、Last 与 Penrose 2017](Math/Expectation/Sources.md#随机音乐与声群)。前者提供离散声群背景，后者提供泊松过程背景，编号与时长模型为库内推导 | [Clock.enumerate、Clock.expectations](Math/Expectation/MarkedClock.lean) 对每个固定后缀几乎处处恢复起音数，再在独立时长空间积分；`Enumeration.marked_total` 按实际总数分组，零质量项消失。[superpose](Math/Expectation/Integration.lean) 要求同窗独立及跨窗计数向量联合独立。`Clock.boundary`、`copy_event`、`fixed_total` 给边界及两种独立性反例 |
| 50.2 | Agawu 1991 [第二章](https://doi.org/10.1515/9781400861835.26) 仅核章节书目。话题、修辞和评价轴的关系均为库内约定 | [compatible_iff](Syntax/Styles/Interpretation.lean) 要求比较两端均获准，且每轴每终点的有限比较链长有上界。`Examples.tied`、`Examples.conflicting` 检验并列和循环 |
| 50.3 | [Lee 与 Lee 2005 摘要](https://doi.org/10.1111/j.1467-8659.2005.00860.x) 的音乐与动作特征点时间调整 | [sequence_collision_iff](Syntax/Styles/MediaTime.lean) 允许两种时钟，非降列截断后相等恰当窗内重数相同，`unordered_frames` 检验删去次序假设 |
| 50.4 | [Mazzola 与 Andreatta 2007 摘要](https://doi.org/10.1080/17459730601137716) 的连续手势与多层组织 | [reverse_retimed、reverse_same_clock_iff](Syntax/Styles/Gesture.lean) 给镜像变速和单射路径下的对称条件。三拍指挥与静止姿态为库内例 |
| 48.1 | [TPS](Math/Cognition/TPS.lean)，十二个五度位置及七级，按固定可见层观察大调与两种小调 | `delta_shift`、`attraction_shift`、`tension_shift` 要求同步平移全部相关状态。`Observation.separates_iff` 在对应层等势时以单射刻画度量，删掉七音层使原点两小调主和弦距离由一降为零。蓝图 `thm:p4prob-tps` |
| 48.2 | [Schellenberg 等 2002 表 1、2 的五项量化](Math/Expectation/Sources.md)，Narmour 1990 为理论来源 | [profile_neg、profile_scale、preferences、FourNotes.local_failure](Math/Expectation/Implication.lean) 分别比较反号、正整数伸缩、有限偏好和局部最优。四音例的切点约束和额外两分为库内选择。蓝图 `thm:p4prob-cuts` |
| 51.3 | [四声部的配对与许可](Syntax/Bridges/Sources.md)，复用 27、28、31–36 的定义。两列共用一个目标置换 | [Motion](Syntax/Bridges/Motion.lean) 取外部两声部查种类对位、前三部查大调功能。`permitted_path_iff`、`restricted_iff` 比较许可与几何最短的交集；`parallel_forbidden`、`inner_resolution`、`tonic_centers` 分别检验平行、内声部及同表层的中心歧义 |
| 51.4 | [周期标记、细分与反复](Syntax/Bridges/Sources.md)，把西皮板眼、tāla 末击和互锁原格解释到有理时间 | [Time](Syntax/Bridges/Time.lean) 的 `origin_commute`、`record_recovery` 在给定周期与原点下检查分点和原标签。`xipi_cycles`、`tihai_marked`、`alternating_marked` 使用二倍细分例。保留任意重音比保留指定重音要求更强 |

### 观察、概率与同谱解释

| 编号 | 来源与模型 | 声明与方向 |
| --- | --- | --- |
| 48.1 | [Lerdahl 与 Krumhansl 2007](https://doi.org/10.1525/mp.2007.24.4.329) 提供调性空间与张力的背景。三调式、五层和可见层子集按本库定义 | [separates_modes_iff](Math/Cognition/ModeLayers.lean) 对任意固定可见层证明分离所有标签恰需保留七音层。必要性取同一坐标下的自然与和声小调，充分性用 `scale_injective` |
| 48.2 | 上述五项评分，两段有向音程在放大前后均以整数半音计 | [profile_ratio、enlargement](Math/Expectation/Rescaling.lean) 逐项比较正实倍率及不小于一的倍率，`ratio_three_halves` 展示跨入三全音的变化 |
| 48.3 | [Shannon 1948 第 6 节](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x) 提供熵的定义。下列命题采用同一有限源上的有限值观察 | [conditional_chain](Math/Cognition/Conditioning.lean) 以三元联合律的重结合证明链式法则；`given_zero_iff` 只在正概率点要求唯一恢复；`given_refinement` 证明合并条件变量不会减少条件熵 |
| 51.5 | [同谱解释与概率](Syntax/Bridges/Sources.md) 按功能推导、时间跨度、声学、指法、谱类、协调图与意图痕迹核对同一个库内分解和弦例 | [same_statistics](Syntax/Bridges/SharedScore.lean) 从任意两观察的纤维等价推出熵和众数对应。`common_fibres` 只对例中三种推导核验七种观察。`reversal` 展示投影改变最大概率选择 |

## 传统音乐的文献和模型

下表区分文献中的演奏或分析规则、库内选定的参数和待核的谱例。

| 编号 | 文献描述 | 模型假设、分析单位与结论 |
| --- | --- | --- |
| 39.2 | [四库本《樂律全書》转录卷一 6b 至 7a、10a，卷二十六 3a 至 4b、27b 至 32a](PLAN4-Zhu.md)，一尺为京，空寸与空微各占一位。[现代数表与长度换算](Syntax/EastAsia/Sources.md#新法密率的计算) | [successive_roots、zhu25_digits、cent_truncation](Math/Global/Lu.lean) 分开核对非负根、截至小数点后 24 位及任意正步数的音分误差界。[ZhuMeasure](Math/Global/ZhuMeasure.lean) 的 `exact_floor` 对照两表六个整数，`total_error` 另设逐步向下截位，`repeated_or_final` 给两种截位顺序的差异 |
| 39.2 音分 | [卷二十六 38a–42b、卷三 26a–28b](PLAN4-Zhu.md) 按长度列倍、正、半律。频率倒数关系和音分为另设条件 | [ZhuCents](Math/Global/ZhuCents.lean) 对正长度给 `table_cents`、`zhu_cents`；`collapsed` 给过粗截位下长度归零的反例 |
| 39.3 | [Wang 等，ISMIR 2022，第 345–346 页图 1、表 1、注 2](https://doi.org/10.5281/zenodo.7316669)的现代五声和清乐、雅乐、燕乐七声。以宫为零，仅五正音作主音 | [Lu](Math/Global/Lu.lean) 比较同宫、移调与同集；[Zheng](Math/Global/Zheng.lean) 的 `valid_iff`、`valid_count`、`same_set_other_tonic` 对四表均给唯一取项、每表 60 个合法位置及同集异主音判据。`run_excluded` 排除闰作主音 |
| 39.4 | [《新唐書》卷二十二 1a、《宋史》卷一百四十二 10b、《夢溪筆談》卷六 2a](PLAN4-Chapters39-44.md#394-律调计数燕乐异读和犯调)：前两表的越调分别居七商之首、末；后一条给各律调数约束 | [Chinese](Math/Global/Chinese.lean) 的 `counts` 按具名位置计数；[Lu](Math/Global/Lu.lean) 的 `orbit_iff`、`shen_distribution`、`anchored` 分判平移轨、调数约束及绝对参照。`distinguish`、`shared_evidence` 按外给骨干、终止和偏音许可比较犯调与转调 |
| 40.3 | [《粟廬曲譜》节录与《申报》所录《嫦娥奔月·採花》](Syntax/EastAsia/Sources.md)。现代逐字拍点另设 | [robe_grouping、turn_expand、xipi_gap](Syntax/EastAsia/Transmission.lean) 分别处理二字配谱、正倍扩拍和西皮慢板转原板。两句首尾常格允许的间隔恰为奇数 |
| 40.5 | [C. Ingram，脚注 11 后](https://cpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/6/184/files/2016/09/32_Ingram-2f39awp.pdf)提及常见的双声部和持续低声部。[从江名录与众低独高](Syntax/EastAsia/Sources.md) 区分声部 | [relay_feasible、held_then_changed、separate_pairs](Syntax/EastAsia/Transmission.lean) 取领唱、众和与持续低部三个起点，逐窗覆盖和交接为模型条件。两对相邻窗各自可行时，整段仍可无解 |
| 41.3 | [Yi 2020 韩文摘要](https://doi.org/10.35983/sikm.2020.67.157) 转述《乐学轨范》玄琴散形。六指散弦黃为推定，按音表为参数 | [degree_iff、readDegree_iff、merge_cell](Syntax/EastAsia/Transmission.lean) 取给定弦、品、调式和宫音，查表逆求音级。归一格内任意非空连续细分合并后只删除组内非首起音 |
| 42.2 | [Komaragiri 2010，第 8 页及 Bhimpalasi 例](Math/Global/Sources.md)分别提供现代比值表和上下行骨架。`bhimpalasi_phrase` 中 n→D 属下行，直上八度遗漏特征句 | [有向语法](Syntax/Global/Grama.lean)另选有限边、禁边、vadi 停驻与终止、连续特征句作库内规则。`check_iff` 假设枚举覆盖所有状态，`run_iff` 在任意具体状态上按有限输入归纳。`turn`、`direction_loss` 分别检测禁边和无向化丢失的信息。蓝图 `thm:regions-raga` |
| 43.4 选段与收束 | [Yimamu 与 Aimaiti（2018）§II.A–B，第 577–578 页](https://doi.org/10.2991/icelaic-18.2018.122) 列序唱后选段、分段速度、曲数和自由收束。谱本定位见[来源](Syntax/Traditions/Sources.md) | [Muqam2018](Syntax/Traditions/Muqam.lean) 的 `section_order`、`ends_iff` 区分展开次序、末曲和收束标记；`selected_not_full`、`metered_return` 说明选段和计量回返各自不能直接替换。`joint_totals` 按相同单位得 20–28，`extra_tracks` 另计间奏 |
| 43.4 拍号 | [同文第 578 页左栏的十项原记号](Syntax/Traditions/Sources.md)分 regular、complexed 两类。逐曲归属待核 | [MuqamMetre](Syntax/Traditions/MuqamMetre.lean) 分别指定拍数在前或在后。`ambiguous` 区分小节总长与单位时值。若全音符等长，`compatible_iff` 与 `one_bar` 逐项核对 Muxammas、Saqil 整周期替换的方向 |
| 43.4 整套 | [三段与总曲数的库内推论](PLAN4-Muqam-Check.md#整套展开与替换)，正周期分别指定 | [MuqamTransfer](Syntax/Traditions/MuqamTransfer.lean) 的 `accepted_iff` 判唯一完整原像，`performed_iff` 判末曲和收束。`transfer_iff` 要求按位改名且逐段整除；`probe_iff` 以一套二十曲检验 |
| 43.4 转接 | [İnayet（2007）第 369–371 页](PLAN4-Muqam-Check.md) 的 Selike、Tekit、达斯坦、mergul | [Dastan](Syntax/Traditions/Dastan.lean) 按 3–6 首歌曲作逐曲配对，`parse_iff`、`terminal` 判次序与末曲。`return_iff` 对照器乐单次回返，`same_count` 取六项同数异序 |
| 43.4 同名套曲 | [De Zorzi 第 233–235 页、Botirova 第 38–41 页](PLAN4-Muqam-Names.md)；布哈拉 Segah 的七首 tarona，喀什只核套曲名 | [Segah](Syntax/Traditions/Segah.lean) 的 `parse_iff`、`finish_iff` 判十一项展开与选段终点。`incompatible` 以保留相邻歌曲为条件；`equal_counts` 比较同计数、同总长的两种角色次序 |
| 43.4 | [UNESCO 的 Shashmaqom 条目](https://ich.unesco.org/en/RL/shashmaqom-music-00089)描述器乐引子及 nasr 的两组歌曲。[Arabov 2024，第 201–203 页](Syntax/Traditions/Sources.md#中亚器乐段与中非声部)列器乐回返和 16、24 小节节奏型。[十二木卡姆（Ⅱ-70）](https://www.ihchina.cn/project_details/12595.html)按穹乃额曼、达斯坦、麦西热甫分段，每套 20–30 首 | [Suite.finish、final_piece、suite_counts、muqam_length](Syntax/Traditions/RoutesWest.lean) 按标题顺序、各段非空、每曲整周期和总曲数检查展开终止。三段各一曲只满足第一套模型。`mushkilot` 的 48 小节为算术推论。木卡姆的段周期由输入指定，具体节奏型和终止音须另据谱例核定 |
| 44.3 | [谱型来源](Syntax/Traditions/Sources.md)逐项列出古巴 son 与 rumba、巴西两鼓 samba 与吉他 bossa nova、阿根廷探戈 marcato。安第斯乐器参见[美国国会图书馆目录](https://guides.loc.gov/indigenous-andes-folklife/music)，两器逐音交替采用 [Horniman 馆藏 M25-1990](https://www.horniman.ac.uk/object/M25-1990/) 的说明 | [Ensembles](Syntax/Traditions/Ensembles.lean) 以十六格同步旋转，五例轨长为 16、16、8、16、4。son 与 rumba 的间隔词分别为 `[3,3,4,2,4]` 和 `[3,4,3,2,4]`。排箫按音符序号奇偶轮奏，两支可奏音集由调用者给出。`pipes_example` 取单音集 {1} 与 {2} 示范起奏限制，音集为库内构造。蓝图 `thm:regions-latin` |
| 44.4 | [Bagemihl 摘要、Stévance 转引 Cavanagh 与 Velička](PLAN4-Chapters39-44.md#444-inuit-katajjait-与-māori-waiata) 分别给原术语、气流方向及双人交替。[Berthiaume-Zavada 与 Mauger](Syntax/Traditions/Sources.md#呼吸与分节444) 记动机常错开、短延迟与吸呼交替相应。[Te Ara](https://teara.govt.nz/en/1966/maori-music/page-4) 描述吟诵音及上下辅助音 | [Oral](Syntax/Traditions/Oral.lean) 的 `duet_iff` 比较个人发声序号，[Singing](Syntax/Traditions/Singing.lean) 的 `duo_iff` 在共同时间格上判闭圈偶数及初相与延迟相容。逐步严格反转、闭圈和固定半拍均属模型条件。`fits_iff`、`stanza` 取每个音节对应连续非空音组，忽略时值与分组后比较相对音高。`changed_syllables` 为合成例 |
| 44.4 半行 | [McLean 1982 摘要](https://www.jstor.org/stable/30027844)，十五首所选 waiata 取八单位半行，短长元音各计一、二 | [WaiataMetre](Syntax/Traditions/WaiataMetre.lean) 的 `profiles`、`enumeration` 给数量与次序。另取每元音连续非空分组，`unbounded`、`common`、`different_cuts` 比较音符数和共同旋律。原谱逐字配音待核 |
| 44.4 换词 | [Rangimarie 纪念册第 17 页、Sharples 讲稿与 Sheehan 的体裁区分](PLAN4-Waiata.md) | 记录共用曲调及改配行为。给定两节的音节分组，`setting_cuts_iff` 用展平相对音列与逐音节音符数列判定 `setting` 相等；`resegmented` 给展平后同移而分组不同的反例。转录未标出这些分组 |
| 44.4 句末 | [Williams（1957）词条 Ī (ii)](PLAN4-Waiata-Text.md) 记歌行或歌节末尾的 `i` | [WaiataEnding](Syntax/Traditions/WaiataEnding.lean) 另假设保持相对音列。保留前段配词后，余段可增一音节恰须音符多于音节；只拆末组时，新增音节可占任意正数个音符且须为原音节留至少一音 |
| 44.4 停顿 | [Davies 附录，1855 年版第 327 页、另本转录第 241 页](PLAN4-Waiata.md#分行与演唱停顿)，停顿随词改变，记谱分行沿用书面文本 | [WaiataBreaks](Syntax/Traditions/WaiataBreaks.lean) 另按给定音节分界判共同停顿。`exists_iff`、`unique_iff` 分别比较前后各段所需音数之和与音列总长，例子用合成数据 |
| 44.4 实谱 | [Grey（1855）第 329 页第一例](PLAN4-Waiata.md#第一例的逐音配词)，依谱下音节和弧线分组 | [WaiataDavies](Syntax/Traditions/WaiataDavies.lean) 的 `opening` 取首两小节。`score_iff` 用逐音同移、等时值与组长相等判换词后逐音节的旋律与时值保持；另造改分界和改时值两例 |
| 41.2 | [尺八指法与 Burnett 的都节四度音列](Syntax/EastAsia/Sources.md) | [different、compensation、retuned、nucleus_iff](Syntax/EastAsia/Versions.lean) 对同开孔数序列比较音分轨迹；都节以逐音模十二归属和另一表的反例音判别两种核音。空列双拒绝 |
| 41.4 | Choi [摘要](https://doi.org/10.46247/nf.41.6) 的七、八段读法。原段号与展开段名分开 | [Setting.converted、timing、Program.equal_sound_iff、split_trace](Syntax/EastAsia/Versions.lean) 取正时值、周期等长、可分析且终止于宫的六段，指定目标调与反复次数。七段版第 5 段含八段版第 5、6 段；同一方案去段号时逐音相等 |
| 42.1 | [《舞论》28.21–26、Nānyadeva 14.36 与 14.60–62、Komaragiri 2010 第 8 页](Math/Global/Sources.md) | [grama_counts、pa_change、index_order、intervals、pa_slide](Syntax/Global/Grama.lean) 先按古籍计数，再接现代比值。Pa 从位置 13 到 12；严格递增表保序，全部音程相同还须正比例。对数频率插值是库内选取 |
| 42.3 | [Imai §1、Koduri 等 2014 §1.1 图 1](Math/Global/Sources.md) | [count、fibers、mothers_iff、adorn_iff、interior](Math/Global/Carnatic.lean) 区分母表、音名、给定两向音列的候选母表和连续装饰。派生判据不含流派特定禁行；采样集上的对数偏移为零恰好保持骨干 |
| 42.4 | [Clarke 2017 §7.2](https://doi.org/10.30535/mto.23.3.3) 的末次结束与 sam，[Kuriakose 等 2015 §I](https://doi.org/10.1109/NCC.2015.7084906) 的分组层级 | 北印度[整除判据](Math/Global/Indian.lean)从 sam 起、末击计一。南印度[分组](Math/Global/Carnatic.lean)另给偏移 d，周期取正组长与对应细分数的乘积之和，`lands_iff` 要求周期整除目标减起点再减 d |
| 44.5 | [四类原文范围](Syntax/Traditions/Sources.md#四种分组比较445)：Phaksuchon 与 Rungrueang 第 67 页表，Goldsworthy 摘要，Turpin 与 Laughren §1，Hofmann 第 262 页和 Goertzen 第 74 页例 1 | [Oral](Syntax/Traditions/Oral.lean) 的 `yodaya` 对照平移 4 与 8，`tuki` 检查新增层击点包含，`added_edges` 比较音步和短语边界，`honor` 检查轮内标记集恰为单点零。十六等格、固定轮长及合成数例为库内假设 |

## 本版清单

截至 2026-12-14，[领域目录](PLAN4.md#领域目录与文献范围)按原编号去重后共 130 项。第 23–50 阶段有 121 项，第 51 阶段有 5 项跨理论比较，第 52 阶段有 4 项文献核对。各分册卷首标明初查版本。仅取得书目、转引或摘要的章节单列。

核对声明时，从[逐号索引](PLAN4-Index.md)进入对应模块。核对版本时，按[验收记录](PLAN4.md#第二十五批与文献验收)区分正式模块与当时的蓝图 [`0a37669`](https://github.com/UynajGI/Musiclib/commit/0a37669a2435375c8aee29b89a1aa3cbad9a38e7)、文献验收 `2cc4d59` 和[修订稿的独立检查](Blueprint/README.md#读一个条目核对一个证明)。

### 目录与来源范围

| 目录及版本 | 对应分支与编号 | 核对范围与缺项 |
| --- | --- | --- |
| [Open Music Theory](https://viva.pressbooks.pub/openmusictheory/) 与 [GitHub 版 a907aa0](https://github.com/openmusictheory/openmusictheory.github.io/tree/a907aa015f7ec54b925ddb070d2d36aecd0dc705) | 30.2–3 拍组、切分与延音，31.3 装饰音，32.2–4 调式混合、变和弦与转调，33.2 数字低音，34.1 分类对位 | 课程目录用于定位。采用上表所引 Markdown 版本的具体行和分册所列教材规则；Pressbooks 各版逐章差异待核。 |
| Christensen 主编，[The Cambridge History of Western Music Theory](https://doi.org/10.1017/CHOL9780521623711)，2002 | [Tuning and temperament](https://doi.org/10.1017/CHOL9780521623711.009) 对应 24.4；[Counterpoint pedagogy in the Renaissance](https://doi.org/10.1017/CHOL9780521623711.018) 对应 34.1；[Heinrich Schenker](https://doi.org/10.1017/CHOL9780521623711.028) 对应 36.1 | 章节书目定位。律制、对位与归约各按分册中的独立文献取规则，三章正文和其余章节待核。 |
| [SMT 研究组](https://societymusictheory.org/interest-groups)，[Leong（2018）](https://doi.org/10.30535/mto.24.3.14) 回顾至 2017 年 | [表演与分析](https://doi.org/10.30535/mto.11.1.1) 对应 47.4–5；[流行音乐](https://doi.org/10.30535/mto.17.3.1) 对应 37.3–4；[年会记录](https://doi.org/10.71156/2994-7073.1473) 中的即兴与教学分别联系 37.2、52.4d | 依据历史综述摘要及会议、专刊书目。各组当前名录及教学先后次序另核。 |
| ICTMD [非洲音乐与舞蹈](https://ictmusic.org/studygroup/africa)及 [Maqām](https://ictmusic.org/studygroup/maqam) | [Dor（2018）](https://doi.org/10.2989/18121004.2018.1556900) 题名用 ICTM Study Group of African Musics，对应 44.2；[Powers（1988）](https://doi.org/10.1017/S0740155800017161) 题名用 ICTM Study Group on Maqam，对应 43.1–4 | 会议题名仅定位分支。44.2 的 bagana 指位与 Shumba 分声分别依表 16.2 和谱图；43.4 按 [木卡姆版本](PLAN4-Muqam-Check.md)与 [Segah 曲名及转接](PLAN4-Muqam-Names.md) 区分。各组完整会议文集待查。 |

### 分册与跨理论关系

| 范围 | 分册与取用单位 | 未覆盖来源、条件冲突与核对对象 |
| --- | --- | --- |
| 23–29，28 项 | [音高、律制、集合、变换及节奏](PLAN4-Chapters23-29.md)，按音名、音程坐标、集合或重数分别登记 | 23.1 绝对半音相同允许异名。25.1 `noncoprime_myhill` 排除库内 Myhill 性质无条件推出原周期互素；归约周期另计。在线稿定理 7.6 从良构且原周期互素推出 Myhill 的方向待证。26 与 29 需区分集合和带重数的差分计数。 |
| 30–38，38 项 | [节拍、动机、和声、对位、曲式与归约](PLAN4-Chapters30-38.md)，区分良构、偏好、派生及表层 | 31.2 全删预算下可有无限多倍率。31.4 相邻花唱组的三种比较需独立声调输入；33.1 待核 Durante 同调同向原表。34.1 教材五音变体的三度跳进与现有级进条件冲突，Fux 原段待核。35.3 第五型开头合奏的主调限制与转调异例需分开核对。37.3 样本外蓝音比较需新演奏的主音基准、音高列和量化约定。36.2 同时起音按物理时刻与按出现顺序的投射条件有别；PRPR6 及特殊归约须核原编号、比较对象与许可条件。双事件终止保留的信息多于单一末音。 |
| 39–44，26 项 | [中国律学及各地独立传统](PLAN4-Chapters39-44.md)，逐一指定谱本、乐器、声部与计量单位 | 39.2 原书数位与现代转写分列；39.3 五正音主音限制与七音均可取项给出不同位置数。43.4 整套与选段、间奏另计与已计入分列；喀什 Segah 只核曲名，逐曲节奏仍待当地谱本。44.1 键位无法区分 lima、nem。44.2 Bati、Ambassel 的音表待核。44.4 缺 Inuit 双人逐次呼吸记录；已核 Davies 相邻两小节，两节完整唱词的逐音配词仍需谱本。 |
| 45–50，29 项 | [声学、听觉、表演、概率、形式语义与诠释](PLAN4-Chapters45-50.md)，分列物理量、观察、条件律、框架与坐标 | 46 的静态频谱会合并不同起音；48.6 固定总数改变独立性。49.2 空地址的标量箭头与零模取点不同；49.4 内部幂与逐窗取幂再层化可有三个与两个整体截面。50.4 相对节奏可恢复时绝对起音仍会丢失。实验参数与未核原文见册末。 |
| 51，5 项 | [跨理论对应](Syntax/Bridges/Sources.md)，按映射、可恢复性质和反例登记 | 51.1–2 比较观察纤维和循环群映射；51.3–4 比较最短路径、对位约束、展开次序与时间映射；51.5 在像上质量守恒，两个较低概率读法合并后可改变众数。换观察时需重核纤维与并列项。 |

### 证明范围与开放问题

| 分类 | 原编号及核对结果 | 相关输入与条件 |
| --- | --- | --- |
| 本版命题完整证明 | 23.1 双坐标往返，26.1 循环自相关与同距，30.1 有限同余族的全部共同击点，32.1 指定词汇上的推导与识别，39.1 三分损益两步的频率比为二的整数次幂恰须步号相同，49.1 标识像上联合单射与全部相容族的恢复条件。对象、量词与方向见[首批六项](#首批六项)。 | 若更换等价关系、词汇或观察映射，先给出新旧对象间的映射。 |
| 受限证明 | 36.2 的特殊中心形成依赖许可表，43.4 的替换依赖明确的角色映射和节奏单位，44.4 的闭圈及逐音节分组属于模型条件。 | 1983 年原书规则、具体套曲谱本、逐声部或逐音节的演唱记录。 |
| 反例 | 25.1 [模四、模六音阶](Math/Tuning/Myhill.lean)满足 Myhill 性质，音阶音数与原周期仍有公因数。36.2 交换同刻叶序后投射性可失效，44.4 展平音高和时值后会丢失分组，51.5 合并推导可改变众数。 | 分别比较原周期与归约周期、叶序、音组长度与观察纤维。 |
| 库内待证方向 | 25.1 从良构性和原周期互素条件推出 Myhill 性质，40.1–2 跨谱制同字同读与指法，44.2 仅见起音并集时的延迟唯一性。其余按编号列于四册末尾。 | 生成链及级距谱、音高映射及转接表、允许的延迟及同时起音计数。 |

<a id="新增方向"></a>

### 历史候选

52.4a–d 是目录检索时提出的历史候选，未列入本版 130 项。下列材料只核至摘要，量词、依赖和反例条件均为库内拟议内容。

| 编号与领域 | 来源、范围与观察对象 | 最小待证陈述、依赖及反例条件 |
| --- | --- | --- |
| 52.4a 低视力读谱 | [Payne 与 An，ASSETS 2025](https://doi.org/10.1145/3663547.3746322) 的访谈区分大字谱和定制五线谱 Modified Stave Notation。23 的谱面等价另需记录改排后的可见标记 | 给定有限事件、改排映射和可见标记，判定何时从新谱唯一恢复声部、起音和连线的起止端点配对。依赖 51.1 的纤维判据与具体改排规则；比较四端点的两种配对在只保留端点集合时的歧义。需核正文中的改排单位，访谈结果不作普遍阈值。 |
| 52.4b 交互音乐段落重排 | [Redhead，2024，第 12 章](https://doi.org/10.4324/9781003273554-16) 与 [Gómez-Zamalloa 等，CoG 2026](https://doi.org/10.1109/cog67430.2026.11778626) 区分纵向叠层与横向片段重排。50.3 的既定播放次序扩展为依上下文选择的转接图 | 给定有限有向图、各允许入口的固定初相及各边对拍相位的更新，判定从任意入口到同一片段的任意两条可行路径是否给出相同相位。先限各边为同一循环群上的平移，比较含入口条件的可达顶点赋值方程与路径无关性；构造两条无环路径会合而终相不同的反例。需核切换点、相位单位和跨段延音。 |
| 52.4c 巴厘合奏中的提示与同步 | [Murakami-Smith，2026](https://doi.org/10.14288/1.0454312) 以北巴厘仪式合奏的即兴互锁 ngoncang 和 kebyar 的提示手势 abah 为不同研究对象。44.1 的互补掩码只给谱面分声 | 给每个提示、应答各一个有理时间窗和许可延迟区间，判定全部相邻应答可否共用一组起音时刻。参照 40.5 [整数窗的 `relay_feasible`、`separate_pairs`](Syntax/EastAsia/Transmission.lean) 与 50.4 的同步条件，找共享应答时逐对可行而全局冲突的最小例。手势与应答的对应、视频时码与延迟范围待核。 |
| 52.4d 音乐理论教学法 | [Michaelsen（2022）](https://doi.org/10.21083/csieci.v15i1.6748) 摘要主张将即兴用于课堂活动和课程设计。34.1 的对位检查与 37.2 的即兴规则可提供练习实例。 | 另给有限练习集、先修关系和已掌握集合。判定其余练习能否各做一次且每步先修均已满足；比较删去已掌握项后的无环性与合法次序的存在性。用两个互为先修且均未掌握的练习检验失败。原文中的活动设计与学习效果需分别核实。 |
