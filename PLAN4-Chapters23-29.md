# 音高、变换与循环结构的原著对照（23–29）

本册是第四版任务 23–29 的来源与命题附录，共保留 28 项。先按[第四版索引](PLAN4-Index.md#音高与离散结构)查编号，再按当前声明查[Core](Core/README.md)、[集合与变换](Math/README.md#集合与变换)、[律制与音阶](Math/README.md#律制与音阶)或[节奏与节拍](Math/README.md#节奏与节拍)。有限循环群分类、其他群推广和逐表校勘分别记录，不合并为单一结论。 [第四版总表](PLAN4.md) · [来源总表](PLAN4-Sources.md) · [证明蓝图](Blueprint/README.md#记谱与结构) · [理论范围](THEORY.md)

以下原文对照以第四版验收时的量词为准。比较同一张谱时，书写音高、键号与音级保留的信息依次减少。后续研究分别处理了[谱面跳转](Core/JumpRules.lean)、[音阶的循环嵌入](Math/Tuning/CyclicEmbedding.lean)、[良构性与 Myhill 性质](Math/Tuning/GeneratorSpectrum.lean)、[紧群三阶相关](Math/SetTheory/CompactEvaluation.lean)和[有限交换群铺砌](Math/SetTheory/AbelianTiling.lean)，条件见[53.1–53.5](THEORY.md#记谱与数学结构)。

[52.1–52.3](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4.md#L546) 的本组范围为 [23.1–29.4](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4.md#L275) 共 28 项，核对版本 `c543f94`。入口 [Musiclib](Musiclib.lean) 导入 [Core](Core.lean)、[Math](Math.lean)、[Syntax](Syntax.lean)。下文的声明名按链接所在模块读取；蓝图链接指向相应定理及完整命名空间。原著定位沿用[逐项对照](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Index.md#L5)、[来源记录](PLAN4-Sources.md)与[原件核对记录](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Services/Formalization/README.md#L25)。

| 编号 | 对读时先确定的条件 |
| --- | --- |
| 23–25 | 坐标原点、调律单位、音阶的原周期与归约周期 |
| 26–27 | 差分是否有向、重复次数是否保留、变换按何种顺序复合 |
| 28–29 | 声部能否置换、终点是否指定、每个时隙允许几次覆盖 |

原术语与编号沿用所列版本。未载刊年、原措辞和原量词的地方保留缺项。单列的库内定义与数学推广按[命题索引](PLAN4-Index.md#音高与离散结构)查阅。册末区分[未核资料](#正文未得或尚未逐条核对的材料)与[待证陈述](#最小待证陈述与依赖)。

## 23　音高拼写、事件与乐谱等价

<a id="source-23-1"></a>

### 23.1　音高坐标

[Meredith，2006，*The ps13 pitch spelling algorithm*](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L13) 属计算音乐学的音高拼写研究。原坐标 `chromatic`、`morphetic` 都以 A♮0 为零。按此顺序记为 `(c,m)`，库内换序并平移至 `(m+5,c+21)`。库内字母级数从 C0 起，绝对半音数从 C−1 起，允许任意整数八度和升降量；键号延拓至全体整数。

- [坐标](Core/Pitch.lean)：任取 `(d,c)∈ℤ²`，`diatonic_ofCoordinates`、`chromatic_ofCoordinates` 证明构造后取回两坐标。任取书写音高，`ext_coordinates`、`ofCoordinates_self` 证明相同坐标给相同拼写，重建返回原音。`SpelledPitch.coordinates` 合成双射。
- 任取两音 `p,q`，`applyTo_between` 给出将 `p` 送至 `q` 的音程；`between_applyTo` 从作用结果取回原音程，`unique_between` 得唯一性。`applyTo_comp` 按两坐标相加，`undo` 给逆向移调。
- `same_key`：键号相等当且仅当半音差为零。`same_class`：音级相等当且仅当半音差为 12 的倍数。`written_examples` 中 C♯4、D♭4 同键而字母不同，另验负八度和重升、重降；[enharmonic_loss](Math/Observation.lean) 排除从等音恢复字母。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1005)

<a id="source-23-2"></a>

### 23.2　半开区间与声部对齐

[库内事件规则](Syntax/RuleSet.lean)：`timeline` 依次累加非负有理时值，休止也占时。任取两个有限声部，原位置 `i,j` 的区间为 `[sᵢ,eᵢ)`、`[tⱼ,fⱼ)`，令 `u=max(sᵢ,tⱼ)`、`v=min(eᵢ,fⱼ)`。

- [ordered、mem_align](Syntax/Alignment.lean)：由各表有序且不重叠，扫描输出的每项都有原事件作证，且区间恰为 `[u,v)`、`u<v`；反向每对满足该不等式的事件都输出。`pairs_nodup` 以原位置对保证至多一次，故每个正长交集恰出现一次。
- 空表无输出，零时值及仅共端点的区间均无正长交集。同拍结束同时推进，长声部多出的尾段无配对。[sweep_examples](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L124) 保留 `(1,0)`、`(2,1)`。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L970)

<a id="source-23-3"></a>

### 23.3　谱树的两种解释

[Hudak 等，1996，§§2–4，页 472–473](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Index.md#L11)，函数式音乐表示。顺序组合将后段推迟前段时长。库内比较[分声部解释](Core/ScoreTree.lean)和[逐轨接续](Core/AlgebraicScore.lean)，为所有叶子给定拼写映射和严格正的时值映射。

- 对每棵树，[notes_separate、notes_trackwise](Core/Sounding.lean) 分别把两种解释还原为同一音符多重集，元素含起音、时长和拼写。`same_sound` 另保留总时长，去掉轨号和休止事件，重数保留。
- `Equivalent.combine`：若两对树分别等价，则顺序组合仍等价，平行组合也等价。`two_tracks`：任意两个连续单音在分声部解释中有两轨，逐轨解释中只有一轨，故保留轨号会破坏等价。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L970)

<a id="source-23-4"></a>

### 23.4　连音、反复与借时

[W3C MusicXML 4.0，`musicxml.xsd`](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L201)，数字记谱标准。3250–3252、3270 行规定房尾轮次和反复方向；4896–4900 行列倚音借时方式；5162、5653–5661 行区分发声 `tie` 与记谱 `tied`，`time-only` 可指定反复轮次。[Harrison，*Appoggiaturas: Notation and Interpretation*](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Syntax/Phrase/Sources.md#L66) 讨论对半分及附点时值取三分之二的惯例与历史适用范围。

- [Passage](Core/Repeats.lean) 只取有限嵌套结构，共同段奏两次，一房、二房各一次。`expand_length` 给展开长度，`read_position` 把每个合法展开位置映回原位，`body_twice` 区分两轮；结构递归给终止依据。`tied_play` 在展开后连接指定连音链。
- [Ties](Core/Ties.lean)：任意给定块列，每条链内部同拼写、正时值。`terminating` 由待合并边数下降得终止；`normal_form` 给出可达正规形，`unique_normal` 证明每个可达正规形都等于逐块合并的结果。`sound_preserved` 对任意音高、起始时刻、观察时刻双向保持发声。`reattack` 中连续同音分奏多一次起音，音符多重集也不同。
- [short_grace_iff、borrowed_boundary](Syntax/Phrase/Ornament.lean) 限相邻音高，从时值 `d>0` 的后音借时。前后份额 `r,s` 满足 `r+s=1` 时，`rd,sd` 均为正且前短后长恰对应 `0<r<1/2`；放入任意前后事件列均保持总长。对半分和三分之二另用 `appoggiatura`、`dottedAppoggiatura`。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1016)

## 24　纯律、律制、微分音与调律误差

<a id="source-24-1"></a>

### 24.1　整数调律映射

[五限纯律与素数赋值](Math/Tuning/Basic.lean)取 `2ˣ3ʸ5ᶻ` 的整数指数。库内 [steps](Math/Tuning/FiveLimit.lean) 令 `v(x,y,z)=ax+by+cz`，系数和指数均在 `ℤ` 中。

- `steps_image` 对每个整数 `d`，有原像推出 `gcd(a,b,c)` 整除 `d`，整除也给原像。`steps_kernel` 另要求至少一个系数非零，像秩一，核自由且秩二。全零时整个输入格都在核中。
- `kernel_saturated` 对到整数的加法同态处理正整数倍。`temperament_kernel` 对有限输入集 `I`、任意输出集 `J` 和任意整数线性映射 `ℤᴵ→ℤᴶ`，给自由核、核秩与像秩之和为输入坐标数；对一切 `m>0`，`mu` 在核中当且仅当 `u` 在核中。
- `syntonic_steps`：`81/80` 的指数为 `(-4,4,-1)`，代入得消去当且仅当 `4b=4a+c`。`syntonic_comparison` 中 `(12,19,28)` 给零步，`(53,84,123)` 给一步。[蓝图：整数调律](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1031)、[核秩](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1551)

<a id="source-24-2"></a>

### 24.2　音差表和挠元

[五限音差](Math/Tuning/Commas.lean)与整数模理论。设整数矩阵 `A` 有有限列，`C` 为它的整数列张成；矩阵乘积另取有限的中间坐标集。库内使用整数商模的挠子模，原像给出饱和子模。

- [mem_saturation、matrix_saturation](Math/Tuning/Temperament.lean)：`x` 属于饱和子模当且仅当存在非零整数 `d` 及整数向量 `v` 使 `Av=dx`。`kill_columns`：若整数调律矩阵 `B` 消去该子模，则 `BA=0`；反向由 `dBx=0` 消去非零因子。
- `quotient_torsion_free_iff` 双向联系商模无挠与 `C` 已饱和。`change_coordinates` 对可逆整数换基及其逆保持张成和饱和成员关系。`doubled_comma` 取 `u=(-4,4,-1)`，只列 `2u` 时 `u` 的商类阶为二；`rational_span_double` 给 `u`、`2u` 有理张成相同。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1038)

<a id="source-24-3"></a>

### 24.3　最近等分步和最优区间

[库内等分律](Math/Tuning/EqualTemperament.lean)以对数比较频率比，沿用 Mathlib 的整数舍入。以下三个问题的候选域分别为整数步、有限候选表、全部正整数分母。

- 令 `b>1,r>0,n∈ℕ,n>0,x=log_b r`。[closest_iff、period_step](Math/Tuning/Approximation.lean)：整数 `z` 最近当且仅当 `|nx−z|≤1/2`，舍入构造给 `|x−z/n|≤1/(2n)`。`two_closest`：给定 `z<w`，两者同时最近当且仅当 `w=z+1` 且 `nx=z+1/2`。
- `weight_interval_iff`：候选 `i` 在 `t≥0` 最优恰需对每个 `j` 有 `aᵢ+t bᵢ≤aⱼ+t bⱼ`；逐项必要，取交充分。有限非空时 `weight_cover` 覆盖非负半轴，`weight_tie` 保留并列。`optimal_iff`、`energy_optimal` 对 `α,β≥0` 分三支：`α>0` 取 `t=β/α`，`α=0<β` 仅比 `bᵢ`，双零时全体最优，见 `boundary_weights`。
- `errors_glb` 对每个实数 `x` 给最近步误差下确界零。`errors_least_iff`：达到最小值推出存在正整数 `n` 使 `nx` 为整数，反向该分母给零误差。`fifth_unattained` 的 `log₂(3/2)` 无最小误差。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1050)

<a id="source-24-4"></a>

### 24.4　五度圈与音高漂移

[Nyhoff、Aarskog、Holm，*Geometric Construction of Pythagorean and Just Musical Scales and Commas*](Services/Formalization/examples/comma/source.json)，几何律学。[出版方 PDF，印刷页 26 式 (3)](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Services/Formalization/README.md#L30) 比较十二个纯五度和七个八度，比值 `531441/524288>1`。[Farup，2014，*Constructing an optimal circulating temperament based on a set of musical requirements*](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L206)，循环律制，期刊 8(1)，页 25–39，§2.1 页 26 式 (1)、§2.2 页 28–30 式 (13)。采用后者的 Neidhardt 一号良律。

- 以八度为一，令 `q=log₂(3/2)`、`P=12q−7`，第 `i` 个五度为 `q+δᵢ`。[closes_iff、pure_not_closed](Math/Tuning/Fifths.lean)：闭合推出 `∑δᵢ=−P`，偏差和符合即得七个八度，十二纯五度不闭合。`pythagorean_meantone` 固定十一个纯五度或三分之一音差中全音五度，末项补余量。
- `neidhardt_amounts`、`neidhardt_closes` 按上行五度从 C、G 编为 0、1。0–3 号取 `−P/6`，4、5、8、9 号取 `−P/12`，其余四项纯律，合计 `−P`。`remaining_bound`、`spread_optimal`：若其余均纯且仅 `m>0` 个可调，最大绝对偏差至少 `|P|/m`，均分取等。`four_adjusted` 是库内四项均分例。
- `drift_free_iff` 取实数边标签与根至每点的[双向路径](Math/Transformational/Holonomy.lean)。若每边等于端点音高之差，沿每条边和两端根路径形成的回路求和为零；反向按路径累加得到全局赋值。图上检验依赖 27.2 的路径输运。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1067)

## 25　音阶、调式与历史记谱

判断 Myhill 性质能否推出互素时，先查周期的取法。25.1 的反例针对原周期，归约后得到的互素条件另列。

<a id="source-25-1"></a>

### 25.1　生成、均匀、良构和 Myhill 条件

[Harasim、Schmidt、Rohrmeier，*Axiomatic scale theory*，2020 在线稿](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L208)，公理化音阶理论。以下依据 [2020 年 1 月 10 日在线稿](https://doi.org/10.1080/17459737.2019.1696899) §§2、5、7。用 `s+i` 表示在相应循环有序集上前进 `i` 步，`δ` 为顺向音程。库内取 `k=d`、原周期 `n=c`，归约后的周期另记 `m`。

| 在线稿条目 | 原定义或命题 | 库内对应及限制 |
| --- | --- | --- |
| 定义 2.2、2.3 | 音阶为有限循环有序集间的 *cyclic embedding* `σ:D→C`，要求单射且对每个三元组保持并反映循环序。`d`、`c` 分别为 `D`、`C` 的基数。 | [Scale.Cyclic](Math/Tuning/Scale.lean) 取 `k>0` 和严格递增整数列 `p`，对所有自然数 `i` 有 `p(i+k)=p(i)+n`。从循环嵌入选起点并提升为此列的对应待证。 |
| 定义 5.1 | 对每个 `i∈ℤ/dℤ`，*spectrum* `spec(i)={δ(σ(s),σ(s+i)) ∣ s∈D}`。 | `span` 取 `p(j+i)−p(j)`，逐个起点 `j` 比较。`i=0` 时只有零值。 |
| 定义 5.3、5.4 | *maximally even* 要求每个级距的谱为单值或两个连续整数。另加 `gcd(c,d)=d` 得 *totally even*，另加 `gcd(c,d)=1` 得 *non-degenerate maximally even*。 | `MaximallyEven` 对 `0<i<k` 比较任意两起点。互素条件另列为 `k.Coprime n`。 |
| 定义 5.5 | *Myhill's property* 要求每个非零级距的谱恰有两个不同值。 | `Myhill` 要求两个值都出现且无第三值。 |
| 定义 5.7 | *generated* 要求存在 `s∈D`、`g∈ℤ/cℤ` 使像集为 `{σ(s)+tg ∣ 0≤t<d}`。*well-formed* 另要求存在 `q∈ℤ/dℤ`，对所有上述 `t` 有 `σ(s+tq)=σ(s)+tg`。非退化良构另加 `gcd(c,d)=1`。 | `generated_injective` 判生成列是否互异。`WellFormed` 显式要求 `q` 与 `k` 互素，原文由遍历推出这一点。`q` 与 `k` 互素和 `c` 与 `d` 互素是两个条件。 |
| 引理 7.1 | “A scale that has Myhill's property fulfills gcd(c,d)=1.” 这里 `c,d` 沿用定义 2.3，陈述未加最大均匀条件。 | `myhill_iff_coprime` 加入最大均匀和 `k≥2`。`noncoprime_myhill` 排除库内原周期的无条件推论。 |
| 定义 7.2 | 有 Myhill 性质且 `spec(1)={1,2}` 的音阶称为 *reduced*。 | [reduce_steps](Math/Tuning/Myhill.lean) 将所有相邻步长 `a<b` 分别替换成 1、2。`Rescaled.myhill` 在比例差 `b−a>0` 时把原音阶的 Myhill 性质传给归约音阶。 |
| 引理 7.3 | 每个归约的 Myhill 音阶均为非退化最大均匀音阶。 | `myhill_reduced_even` 推出最大均匀。`k≥2` 时再由 `myhill_iff_coprime` 推出 `gcd(k,m)=1`。 |
| 定义 7.4、引理 7.5 | 依升序给相邻步长编号，自某起点逐步记录编号构成 *interval word*。定义域相同的两个音阶若有共同的词，则 Myhill 性质和良构性各自在两者间双向保持。 | `Rescaled.myhill` 处理正比例差下的单向传递。`Rescaled.wellFormed` 要求 `k≥2`、归约列有 Myhill 性质且最大均匀，由此还原原列良构性。一般词关系的两个等价待核。 |
| 定理 7.6 | 在线稿引 Carey、Clampitt（1996），陈述 Myhill 性质 ⇔ 非退化良构。 | `wellFormed_of_myhill` 在 `k≥2` 时给出良构。原周期互素部分有下述反例。反向从良构及原周期互素推出 Myhill 性质的对应待证。 |

- 任取正模数 `n`、起点 `a`、步长 `s`、自然数 `k`。[generated_injective](Math/Tuning/FiveLimit.lean) 对 `a+is` 的前 `k` 项：互异要求 `k≤n/gcd(s,n)`，反向此界内无重复。模十二步长 7 可遍历，步长 4 到第四项重复。至少两项且互异时，[forward_eq、cyclic_neighbor](Math/Tuning/Comparison.lean) 以最小正向距离唯一确定后继，距离与起点无关。
- [Scale](Math/Tuning/Scale.lean) 的 `MaximallyEven`（E）要求每个 `0<r<k` 的跨度彼此相差至多一；`Myhill`（M）要求每个此类级距恰有两种大小；`WellFormed`（W）要求存在起点、与 `k` 互素的固定级距和固定半音步长，沿链走遍全部音。
- 以下取 `k≥2`。E 下 `myhill_iff_coprime` 给 M 推出 `gcd(k,n)=1`，互素反向给 M，`wellFormed_of_coprime` 还给 W。[reduce_steps、myhill_reduced_even、wellFormed_of_myhill](Math/Tuning/Myhill.lean) 从 M 出发将相邻小、大步换成 1、2，得到最大均匀且音数与新周期互素的音阶；还原整数生成链得 M 推 W。`noncoprime_myhill` 中模四 `{0,1}`、模六 `{0,1,2}` 均满足 M，原音数与原周期各有公因数。
- [最小反例](Math/Tuning/Comparison.lean)：`filled_pair` 的模二全集同时有 E、W 而无 M，排除 E 推 M 和 W 推 M。`pair_properties` 的模四 `{0,1}` 有 W、M 而无 E，排除 W 推 E 和 M 推 E，`dense_even` 处理 `n≤k+1`。`four_six` 的模六 `{0,1,3,4}` 有 E 而无 W，`small_wellFormed` 处理更小模数。蓝图见[生成步长与截取长度](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1083)、[循环后继与音阶性质](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1090)及 [Myhill 条件与良构音阶](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1104)。

<a id="source-25-2"></a>

### 25.2　带主音的旋转与有限移位

梅西安的有限移位调式取自库内[七种历史调式掩码](Math/Transformational/Messiaen.lean)，[旧版核对范围](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Services/Formalization/README.md#L63)为十二音级集合分类。令非空循环音阶有 `k` 个音，逐一轮换主音，整体移调同时移动主音与音集。

- [transpose_iff、mode_eq、gap_iff](Math/Tuning/Modes.lean)：同移调轨道推出减去主音后的音集相同；反向以主音差恢复移调。归一化音集按严格递增顺序确定步长序列，反向累加步长恢复音集。`gap_least`、`mode_count` 得不同调式数等于步长最小正周期 `d`，`stabilizer_count` 给稳定子阶 `k/d`。
- `limited_iff` 在正模数 `n` 下给互异移调像少于 `n` 当且仅当存在非零稳定平移。`mode_examples` 比较全音阶、八音阶、大调的 1、2、7 种调式；`inversion_distinct` 区分带主音的大三和弦与其倒影。`nontrivial_count` 在十二音中去掉空集、全集得 15 轨，`omitted_example` 的 `{0,1,6,7}` 有两种调式和稳定子 `{0,6}`，异于七个历史轨道。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1117)

<a id="source-25-3"></a>

### 25.3　古希腊四音列和圣咏调式

| 传统、作品及版本 | 已核章节、术语和规则 |
| --- | --- |
| 古希腊和声学，Aristoxenus《和声学原理》，Macran 校本 *The Harmonics of Aristoxenus*，Oxford 1902 | [卷三页 149 约 15–20 行，录文 2168–2175 行](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L210)：相继且同形的两列（ὁμοίων κατὰ σχῆμα），接合共享边界音（φθόγγος ἀνὰ μέσον κοινός），分离隔一全音（τόνος ᾖ ἀνὰ μέσον）。 |
| 古希腊音乐研究，C. F. Abdy Williams，*Ancient Greek Music* | [页 125–144，开篇与文末](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L211)：以 Mese 为参照，E F G A 与 A B C D 共端点，E F G A 与 B C D E 隔全音。 |
| 中古圣咏研究，Parncutt，*Pitch-class prevalence in plainchant* 在线稿；Cornelissen 等 | [前者页 2、后者 §1](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L212)：四个终止音、正格与变格音域、常见吟诵音；另论圣咏和诗篇吟诵音。 |

- [Greek.bridge、span](Math/Global/Greek.lean) 以三个大于一的有理比表示一列。接合无插入步，分离加 `9/8`；推广到任意非空有限列且允许内部划分不同。若分离 `d` 次，总跨度为各列跨度之积乘 `(9/8)^d`。`pair` 给两个 `4/3` 外框接合得 `16/9`、分离得 `2`。限定步为 `9/8` 或 `256/243`，`divisions`、`distinct` 将 `4/3` 外框与唯一较小步在首、中、末之一双向对应，三种互异。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1131)
- [Chant.same_final、both](Syntax/Global/Chant.lean) 固定 D、E、F、G 中的终止音，按自然音级计步。对任意非负扩展量 `a,b`，两格并存要求终止字母一致、变音合规、全曲落在 `[-a,7]` 与 `[-3,4+b]` 的交集、指定的吟诵音同时匹配；反向合取这些条件即可。`basic_iff` 取零扩展、吟诵音固定为 4 和 2，故还须无指定吟诵音且音域落在 `[0,4]`。`overlap`、`extension` 比较许可降 B 与扩展音域；A、降 B、G、F 可两解，指定吟诵音 4 仅余正格。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1141)

<a id="source-25-4"></a>

### 25.4　六声音阶转换与有量记谱

| 传统、作品及版本 | 已核章节、术语和规则 |
| --- | --- |
| 中古唱名法，十三世纪佚名 *De plana musica breve compendium*，André Gilles 编，*Musica disciplina* 43（1989），页 39–51 | [拉丁录文 139、144、146–147 行](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L213)。C、F、G 上的 ut 分属自然、软、硬六声音阶。页 45 *De mutationibus* 要求两个不同唱名在同谱位同音高转换（“sub eodem signo et eodem sono”）；G sol re ut 有六个转唱方向。 |
| 文艺复兴唱名法，Johannes Cochlaeus，*Tetrachordum musices*，Nürnberg 1514 | [第二篇第八章，f. Bvv，录文 124–126 行](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L214)。同音转换（“in eadem claue vnisona variatio”）；B-fa、B-mi 音高不同，排除直接转唱。 |
| 有量记谱编码，MEI Guidelines，版本 `9b0a3fe437eba210e542632efcf136503365687a` | [05-mensural.xml 96–97、147–178、189、199、231–232、270 行，MEI.mensural.xml 219–224 行](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L216)。区分层级、时代、分割点与比例 `numbase/num`。 |

- [Solmization](Syntax/Global/Solmization.lean) 限 C4、F4、G4 起的三组，升序字母距首音 `0,2,4,5,7,9` 半音。`syllable_unique` 在固定组内由拼写确定唱名；`pivot_iff` 要求后组也包含前音，在前音换组。G 上九对前后状态含三对沿用原唱名。`mem_paths` 逐谱证明枚举结果都合法，任意合法路径都被枚举；`spells` 还原原谱，`check` 判定。`spelling`、`cases_of_mutation` 比较空谱一个空解，C4 D4 E4 唯一，B♭4 B4 无解，G4 A4 G4 有 27 解。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1152)
- [Mensural](Syntax/Global/Mensural.lean) 固定正有理 minima、从 maxima 至 minima 的四层二分或三分和正比例。`adjacent` 给上下层关系，三分时 `imperfection` 使上级少一个下级时值，`alteration` 将下级加倍。给定读法，`total`、`append`、`replace` 证明[现代拍组](Core/Time.lean)总长、拼接相加和同倍率细分保持时长；`factor_iff` 在固定层级双向联系时值相等和比例相等。
- `division_dot` 在 modus minor 三分时，对 longa、brevis、brevis、longa，无分割点为 `3,1,2,3` 个 brevis，有分割点为 `2,1,1,2`。`ratios` 用 `5/6` 将六个 semibreves 折为五个，`2/3` 将三个 breves 折为两个。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1163)

## 26　音级集合与傅里叶分析

<a id="source-26-1"></a>

### 26.1　逐差计数与逐频等模

Mandereau、Ghisi、Amiot、Andreatta、Agon，*Z-relation and homometry in musical distributions*，2011 期刊版 5(2)，页 83–98，数学音乐学的同音程关系。[§1 页 83 的 iv(A) 和页 84 图 1](Services/Formalization/examples/tetrachords/source.json) 给有向计数及两组四音集；[§3 定义 3.1、3.2、3.4 与 §4](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L14) 涉及自相关、模平方与同距关系。

- 任意 `n>0`、`A⊆ℤ/nℤ`，计数测度下 [pairCount_sum、correlation](Math/SetTheory/Fourier.lean) 给 `r_A(t)=∑ₓ1_A(x)1_A(x+t)`。计零差及重复差。`correlation_twelve` 通过 [directedCount_neg](Math/SetTheory/Basic.lean) 对齐模十二的端点方向。
- 按 [Mathlib v4.34.0 的 ZMod.dft](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L46) 取负指数、未归一化。`dft_correlation` 令 `y=x+t` 重排双和，得每个频率 `k` 上 `r_A` 的变换为 `|F_A(k)|²`，`F_A` 表示指示函数的变换。`homometric_iff`：若所有差计数相等，模平方相等且模非负，故逐频等模；反向用变换单射性恢复全部差计数。
- `directed_tetrachords`、`spectral_tetrachords`：`{0,1,4,6}` 与 `{0,1,3,7}` 在差 0 计 4，差 6 计 2，其他差各计 1，逐频等模而移调倒影异轨；轨道比较为库内增证。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1177)

<a id="source-26-2"></a>

### 26.2　轨道、规范排列与编号

[Nuño，*A detailed list and a periodic table of set classes*](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L218)，音级集合理论。§2 区分规范排列，§5 述 Forte 编号按基数分组、音程向量递减、Z 对另一成员后置。附录 2 另用音程与三音等向量排序，末表 a–n 比较有向类型。软件对照限定 [music21 v9.7.1，chord/tables.py 117–392 行](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L219)。

- [Orbits](Math/SetTheory/Orbits.lean) 对十二音级子集任选双射编号，分别按移调、移调倒影（T/I）、可逆仿射和逐差相同取类内最小编号。`canonical_iff`：等价给同一最小元，代表相同反推等价。`classification_complete`、`classification_count` 固定基数每类恰取一次。`orbit_examples` 比较空集、全集单点轨道、增三和弦四个移调像及大小三和弦的倒影。`affine_not_homometric` 中乘五改变半音的差计数。
- [PrimeForm](Math/SetTheory/Orders.lean) 优先含零、最大音级最小，再按升序列从左或从右比较。`unique`、`equal_iff` 各自给唯一代表和双向判据，`same_orbit` 保证跨方法同轨。`complement_iff` 取补保持 T/I 等价，再取补给逆向。`five_twenty`、`six_partners` 核对 5-20 与 7-20 互补、6-Z3 与 6-Z36 互补异轨。
- [Cardinality](Math/SetTheory/Cardinality.lean) 的 `fixed_count` 将不动集与整循环之并双向对应，对选定总长度计数。`burnside`、`all_sizes` 对 24 个变换取平均，按基数 0–12 得 `1,1,6,12,29,38,50,38,29,12,6,1,1`，共 224 类。[catalog、classification_card](Math/SetTheory/Numbering.lean) 给规范表与轨道商双射。
- `serial_iff`、`serial_inj_iff`、`consecutive`：给定同基数表和每项后置标志，两个不同同向量项若不分组就重号，全部分开即单射且连续编号。`four_note_order` 中 4-10 的 0235 按音级列排在 4-11 的 0135 之后，按向量递减排在之前；`z_pair` 比较 4-Z15、4-Z29。
- 独立软件复核枚举 4095 个非空集合，223 行恰覆盖 223 轨，23 对伙伴；主项由软件表给出。升序列从左比较吻合全表，从右比较改变 5-20、6-29、6-31、7-18、7-20、8-26 六行。Lean 的编号结论保留后置标志为参数。蓝图见[定基数的规范代表](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1191)、[规范排列与互补轨道](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1203)、[按循环长度计算固定基数轨道数](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1216)及[向量次序与同向量伙伴的编号](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1231)。

<a id="source-26-3"></a>

### 26.3　补集与组合性

沿用 26.1 的有向计数。[Fourier](Math/SetTheory/Fourier.lean) 以整数权表示重音和重复音。对任意正模数、`w:ℤ/nℤ→ℤ`、整数 `m` 和每个差 `t`，`weighted_complement` 展开得 `r_{m−w}(t)=nm²−2m∑ₓw(x)+r_w(t)`，`dft_weighted` 仍为频谱模平方。`correlation_complement` 取 `m=1` 与指示函数，得 `r_{Aᶜ}(t)=n−2|A|+r_A(t)`。

`half_complement` 在 `n=2|A|` 时给逐差相等。[combinatorial_iff_compl、transform_combinatorial_iff](Math/SetTheory/HexachordalCombinatoriality.lean) 对指定音列和指定 T/I 变换，组合性要求首六音集变为补集；反向两首六音集不交且并为全集即足够。`distinct_complement` 中 `{0,1,2,3,5,6}` 与补集同距却 T/I 异轨，排除由逐差相等推出存在这种变换。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1243)

<a id="source-26-4"></a>

### 26.4　三阶相关与谱零点

[Kakarala，2012 期刊版，定理编号据作者稿 0902.0196 定理 2](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L221)，紧群调和分析。[作者稿](https://arxiv.org/pdf/0902.0196) §1 式 (5)、(6) 取紧群 `G`、Haar 测度 `dg`，对 `f∈L¹(G)` 写三阶相关 `a₃,f(u,v)=∫_G conj(f(g)) f(gu) f(gv) dg`，每个不可约酉表示等价类 `α` 选代表 `Dα`，取 `F(α)=∫_G f(g)Dα(g)† dg`。§4 定理 2 对 `r,s∈L¹(G)`，只要求 `r` 的每个 `R(α)` 可逆。由 `a₃,s=a₃,r` 推出存在 `x∈G` 使 `s(g)=r(xg)`，原文写 “for all g”；反向以 `g↦xg` 换元，无需可逆。原文未另注明相关函数等号采用逐点或几乎处处相等，末表区分代表元和等价类。

库内对任意 `n>0`、`A,B⊆ℤ/nℤ` 取实值指示函数和计数测度，记 `F_A(k)=dft (pulse A) k`，`F_B` 同理。相关相等指每个偏移对上的值都相等；平移指 `∃ a, ∀ x, x∈B ↔ x+a∈A`。

- [triple、bispectrum](Math/SetTheory/Triple.lean)：`C_f(s,t)=∑ₓf(x)f(x+s)f(x+t)`，双变换为 `F(−j−k)F(j)F(k)`。`triple_iff_translate` 假设 `∀ k, F_A(k)≠0`；相关相同则由谱比值恢复加性特征，从而相差平移，反向按平移量换元。
- `triple_norm`：若 `triple A = triple B`，则每个 `k` 上两谱的模相等。
- `zero_ambiguity`：在同一相关相等前提下，对每个 `k`，`F_A(k)=0 ⇔ ∀ z:ℂ, F_B(k)=z F_A(k)`。正向用等模，反向分别取 `z=1,0`。
- `phase_extension_iff` 对任意 `A,B`，无需假设相关相等。平移等价于存在 `q:ℤ/nℤ→ℂ` 满足 `q(0)=1`、`∀ j k, q(−j−k)q(j)q(k)=1`、`∀ k, F_B(k)=q(k)F_A(k)`。正向取平移特征，反向由特征及反演恢复平移。
- `tiling_zeros`：若 `Tiling A B`、`k≠0` 且 `∀ x∈B, xk=0`，则 `F_B(k)=F_B(0)≠0`，由 29.2 的 `spectral_tiling` 得 `F_A(k)=0`。
- `same_triple`、`missing_phases`：模十二 `{0,1,3,4,5,8}` 与 `{0,3,4,5,7,8}` 的 144 项三阶计数相同，非零偶频消失，两者由 `I₈` 相连而无平移。`third_distinguishes` 在 `(1,3)` 给 26.1 两组四音集计数 0、1。蓝图见[三阶相关与平移](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L982)及[谱零点的相位与三阶相关的歧义](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L991)。

## 27　广义音程系统、变换网络与新里曼理论

<a id="source-27-1"></a>

### 27.1　GIS 与保音程映射

[Fiore、Noll、Satyendra，*Morphisms of generalized interval systems and PR-groups*，2013](Services/Formalization/examples/gis/source.json)，变换理论。[2013-02-15 作者版页 5–6](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Services/Formalization/README.md#L28) 取非空音空间 `S`、群 `IVLS`、`int:S×S→IVLS`；对每个起点和音程恰有一个目标，任意三点有 `int(s,t)int(t,u)=int(s,u)`。[§2 定义 2.1、2.5，命题 2.4、2.9](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L15) 采用 `TᵢTⱼ=Tⱼᵢ` 的函数复合次序。

- [GIS](Math/Transformational/GIS.lean) 的 `gisEquiv` 对应单传递右作用。给两个 GIS 和群同态 `φ`，`equivariant_iff`：保音程由目标唯一性推出 `f(Tᵢs)=T_{φ(i)}f(s)`，反向代入任意两点间的音程。`based_unique` 对任意指定基点及像构造映射，并由等变性给逐点唯一。
- `Preserves.comp` 按同态复合，`Preserves.bijective_iff` 在保音程前提下给映射双射与同态双射两向。`left_mul`、`left_iff` 取 `g·s=s·g⁻¹` 转左作用。`noncommuting` 中 `I₀T₁` 与 `T₁I₀` 作用于 0 分别得 11、1。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1277)

<a id="source-27-2"></a>

### 27.2　K-net 的赋音

[Buchler，2007，*Reconsidering Klumpenhouwer Networks*](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L224) 的摘要列双重变换、关系多样性、感知和递归层级。下述可解性命题取自库内 [K-net](Math/Transformational/KNet.lean)，去掉预设赋音。弱连通即可，允许平行边、自环和无限图；群作用给可逆边标，逆行取逆。

- 设根为 `r`，到 `v` 的路径积为 `Pᵥ`，根处取单位元。对每条 `e:u→v` 要求 `aᵥ=gₑ·aᵤ`。[Route.sound、Routes.solutions、Routes.solvable](Math/Transformational/Holonomy.lean)：每个解有 `aᵥ=Pᵥ·aᵣ`，故根音被所有 `Pᵥ⁻¹gₑPᵤ` 固定。反向从任意公共不动点按路径赋音，逐边满足规则；取根音和重建互逆。
- [Shortest.incoming、spanning、Tree.coherent、soundings、weak_iff](Math/Transformational/Spanning.lean) 为每个非根点取最短路末边，父点距离少一，构成生成树。树边回路自动满足，只检验非树边基本回路。`self_loops` 中 `I₀` 非恒等但有 0、6 两解，`T₁` 无解。[root_iff、parallel_loops](Math/Transformational/Nets.lean) 给两点三边例，第二条平行边由恒等改为 `T₁` 后两解变为无解。蓝图见[根处的公共不动点与图的赋音](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1288)及[弱连通图上的生成树与平行边](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1300)。

<a id="source-27-3"></a>

### 27.3　PLR、共同音与反射终止

[Crans、Fiore、Satyendra，*Musical Actions of Dihedral Groups*，2009 期刊版，作者稿 0711.1873](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L225)，新里曼理论。§1 比较 C 大三和弦与各 P、L、R 像，各共享两音；定理 5.1、推论 5.2、定理 6.1 涉及群结构、单传递与对偶。库内词汇取全部 24 个大小三和弦。

- [plr_major、plr_minor、plr_involutions](Math/NeoRiemannian/Basic.lean) 给具体作用。[ti_simplyTransitive、plr_simplyTransitive、dualCentralizers](Math/NeoRiemannian/Duality.lean) 给单传递和互为中央化子。对任意单传递群，[full_vocabulary、transitive_iff](Math/NeoRiemannian/CommonTones.lean) 给非空闭合词汇必为全集，子群传递当且仅当等于全群。`augmented_stabilizer` 中 `{0,4,8}` 被恒等及 `T₄` 固定，始末相同仍有不同变换。
- `exchange_voices`、`exchange_axis`、`exchange_member`：任取 `d`，大三和弦根 `r` 换成小三和弦根 `r+d`，小转大取 `r−d`，轴分别为 `2r+7+d`、`2r+7−d`，均属 PLR。`exchange_plr` 取 `d=0,4,−3` 分别为 P、L、R。
- `global_common` 对任意一对和弦同时施行同一 T/I，交集基数不变。`plr_common` 在 PLR 内由保持所有和弦对的共同音数推出恒等或 `T₆`，两者反向均保持。`common_loss`：P 使 C 大、升 C 小的共同音从 1 减至 0；L、R 各使 C 大、C 小的共同音从 2 减至 0。
- `reflection_twice`、`reflections` 对任意 `Iₐ(x)=a−x` 有 `Iₐ²=id`、`I_bIₐ=T_{b−a}`。依 [32 的四声部规则](Syntax/Harmony/Cadences.lean)，[roots、subdominant](Syntax/Harmony/Reflection.lean) 将主音 `r` 的大调 V–I 反射为主音 `s=a−r−7` 的小调 iv–i，前根 `s+5` 不合完全正格的属功能。`revoiced`、`plagal` 在 `a=7,r=0` 另配声部，C 大调完全正格变为 C 小调变格。蓝图见[三和弦词汇的闭合性与上下文倒影](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1320)、[任意两和弦的共同音数](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1336)及[音级反射与终止类型](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1348)。

<a id="source-27-4"></a>

### 27.4　Tonnetz、最短词与不变函数

沿用库内[音网](Math/NeoRiemannian/Tonnetz.lean)的共享边翻面约定。数学依据为 27.3 的群作用、[Mathlib 4.34.0 的 SimpleGraph.Metric 与 Module.finrank_pi](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L227)。

- [latticePitch、lattice_kernel、latticeQuotient](Math/NeoRiemannian/Lattice.lean) 将整数格 `(x,y)` 映到 `7x+4y mod 12`。落入核当且仅当 `3` 整除 `x+y` 且 `4` 整除 `x`；满射给格模核同构于十二音级群。`label_toGrid`、`flipFace_projects` 连接格点、标号与翻面。[格点蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L117)
- [length_walk、word_of_walk、length_iff](Math/NeoRiemannian/Distance.lean) 对任意长度将 P、L、R 词逐步变为步行，反向从共享边步行读出同长词。`shortest`、`shortest_path` 给最短词长等于图距离。`two_steps` 中 C 大经 L 到 E 小再经 P 到 E 大，两端不邻接。
- [fixed_iff、descend、dimension](Math/NeoRiemannian/Invariants.lean) 对任意域、任意群作用于有限集：不变函数在每轨常值，下降至轨道集；轨道函数拉回即不变，线性同构给维数等于轨道数。`marked_iff`、`marked_dimension`、`two_labels` 中 T/I 固定独立标记，标记有一种或两种值时维数为 1 或 2。蓝图见[音网上的最短变换词](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1363)及[置换表示的不变函数与标记](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1379)。

## 28　和弦空间、度量与声部进行

声部进行的最小代价只涉及指定的距离和允许的匹配。若谱面还规定声部次序与音域，应在同一个匹配上核对所有限制。

<a id="source-28-1"></a>

### 28.1　逐步取商

[Genuys，2019，*Pseudo-distances between chords of different cardinality on generalized voice-leading spaces*，§2](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L228)，几何音乐理论。记录涉及离散群正常不连续等距作用的度量商。库内纳入周期 12 的连续整体移调，取有限声部配置、`1≤p≤∞`，音级允许重复。

- [fixed_le、fixed_attains、minDist_zero、metricFor](Math/Geometry/VoiceLeading.lean) 与 [ordered_octaves、octave_zero](Math/Geometry/Symmetries.lean)：逐位换八度取最小得音级圆距离；零距要求且只要求各位置相差整数个八度。允许置换后忘掉声部次序，保留重数。
- [shape_iff、stages、isometric、attained](Math/Geometry/Shapes.lean) 进一步忘掉整体移调量和方向。每种作用等距，紧致圆上整体移调取得最小，再取有限置换及方向的最小值。[representative、separation_zero、open_iff、metric、monotone](Math/Geometry/OrbitDistance.lean) 给代表无关性；同轨给零距，零距由取到最小的变换给同轨；度量开集与商拓扑开集双向对应，各步距离非增。
- [collision_iff](Math/Geometry/Stabilizer.lean)、`plain_stabilizer`：仅置换时，非平凡稳定子恰对应重复音。`fixing_iff`、`anchored` 固定置换 `e`、方向 `s=±1` 和声部 `a`，对所有 `i` 有 `xᵢ−xₐ=s(x_{e(i)}−x_{e(a)})` 当且仅当存在唯一保持和弦的移调量。`extra_symmetry` 的三全音无重复，交换后再移调六半音仍固定。蓝图见[八度、声部顺序、移调与倒影](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1396)及[保持和弦的移调量](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1419)。

<a id="source-28-2"></a>

### 28.2　Hall 条件

[Hall，1935，*On Representatives of Subsets*，定理 1](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L16)，有限匹配理论。给一族子集，存在互异代表当且仅当每个子族的并集大小至少为该子族大小。库内将代表取为目标声部的位置。

- [bounded_iff_hall](Math/Geometry/Matching.lean)：任取两组各 `n` 个位置的配置和实数 `r`，`N(i)` 为距离至多 `r` 的目标位置。合规置换将任意 `S` 单射入 `⋃ᵢ∈S N(i)`；反向由所有子集的基数下界得选取单射，等人数使之成为置换。`obstruction_iff`：每个置换都超界当且仅当存在一个邻集过小的 `S`。
- `minDist_iff_hall` 另取 `r≥0`，将匹配存在性双向换成最大范数最优距离不超过 `r`，含空配置。`repeated_source` 同高位置各计一次，`unison_tritone` 从 `(0,0)` 到 `(0,6)` 的临界值为 6。[蓝图：位置匹配](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1434)、[最大位移](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1551)

<a id="source-28-3"></a>

### 28.3　最大位移与并列最优

沿用 28.1 的音级圆及置换商。对两组同声部数配置，设最小最大位移为 `d`。[max_match_iff、max_lift_iff](Math/Geometry/VoiceLeading.lean) 给最优配对或提升的必要条件为每个位置位移至多 `d`，反向同一界即保证最优。`sum_lift_iff` 对总位移则要求配对最优且逐声部均为最短提升，两条件合取亦充分。

[跨声部测地线](Math/Geometry/Geodesics.lean) 的 `max_geodesic` 投影最优提升之间的直线段得到常速测地线。`tritone_arcs` 中单声部 0 至 6 有中点不同的两条最短弧。`dyad_optima` 从 `(0,a)` 至 `(0,a+5)`，`2≤a≤3`，直配与交换的总位移为 5、7，最大位移为 5、`7−a`。`a=2` 时后者并列，`a>2` 时两种准则最优配对相反。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1443)

<a id="source-28-4"></a>

### 28.4　多段路径及声部增减

[Genuys，2019，§§3、4](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L232) 分别讨论 Hausdorff 距离、不同基数和弦的 `ω` 伪距离。下列跨段限制和部分匹配费率为库内选择。

- [extend、splice、optimal_iff、memoryless](Math/Geometry/Paths.lean) 对任意等人数有限路径和初始标号，逐段合计正有限指数或最大位移的代价。重排等距，故可以逐段延拓。总和达到独立下界推出各段最优，反向各段最优给取等。
- `mem_endings`、`pinned_iff` 沿最优置换传播标号，用实际音高检验音域、上下次序及固定位置。存在可行最优路径则末标号集与许可集相交，从交点可回溯合规路径。[independent、pinned、ranges](Math/Geometry/Pinned.lean)：`(0,4)→(1,5)→(1,−1)` 取每段最大位移，先直配后交换合计 5；另要求首末标号相同，只能取两次直配 7 或两次交换 9。
- [Pairing、charge、counts、unavoidable、minimizer](Math/Geometry/Entries.lean) 对 `n` 个源位置、`m` 个目标位置取部分双射，若有 `k` 对，收移动总和及 `(n−k)a+(m−k)b`，退出费 `a`、进入费 `b` 独立非负。最小值存在，至少为 `max(n−m,0)a+max(m−n,0)b`。`agrees` 限等人数全配对与原 L¹ 代价一致，`empty_source`、`empty_target` 取到下界，`single` 取移动与先退后进两者较小值。蓝图见[多和弦路径的标号与最小代价](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1457)及[声部进入与退出](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1480)。

## 29　循环节奏、节奏卡农与铺砌

对一组节奏和进入时刻，先数每拍有多少个表示，再查两个因子能否经非零平移保持原样。前者决定覆盖重数，后者决定周期性。

<a id="source-29-1"></a>

### 29.1　欧几里得节奏与旋转

[组合节奏理论来源](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L233)：Morrill，§4 页 365 推论 4.2，欧几里得节奏由最短周期重复 `gcd(k,N)` 次组成；Gómez、Taslakian、Toussaint，§3 定理 3.4、3.5，主型与尾型的旋转。这里另用 [Bjorklund.phaseCut_spec、word_maximallyEven](Math/Rhythm/Bjorklund.lean) 及 [onset_floorPitch](Math/Rhythm/Basic.lean) 比较发声位置。

- 取 `0<k≤n`、`g=gcd(n,k)`。[period_iff、least_period、periods_card](Math/Rhythm/MetricalPeriods.lean) 对最大均匀支集，若平移 `t` 固定支集，求和得 `kt=0 mod n`；反向跨 `k/g` 级恒走 `n/g` 格，故最小正周期为 `n/g`，平移稳定子阶为 `g`。`euclidean_periods` 同时用于欧几里得节奏和 Bjorklund 词。`rhythm_eight` 八格六击得周期四、稳定子阶二；`boundary_periods` 中全休止、全击点允许全部平移。
- [maximallyEven_iff_rotation、common_rotation、bjorklund_rotations](Math/Rhythm/ScaleRotation.lean) 依赖 25.1、25.2。任意非空最大均匀音阶可选主音，使第 `r` 级相对音高为 `⌊rn/k⌋`，故为同参数节奏的平移；反向由归一化音集恢复有序音高及全部跨度。`rotations_eight` 八格三击正序、逆序各平移 6、7 格，四格两击无法平移成 `{0,1}`。蓝图见[最大均匀音阶的平移周期](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1253)及[最大均匀性与欧几里得节奏的旋转](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1264)。

<a id="source-29-2"></a>

### 29.2　唯一和表示与固定重数覆盖

[Kolountzakis、Matolcsi，2009，定义 1.1、§1.2 式 (1)、(2)](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L235)，有限交换群平移铺砌。原条件比较唯一和表示、基数和频谱零点；库内限定正阶循环群，沿用 26.1 的变换约定。

- [Tiling](Math/Rhythm/Vuza.lean) 对每个 `t` 要求恰有一对 `(a,b)∈A×B` 使 `a+b=t`。[tiling_iff_convolution](Math/SetTheory/Fourier.lean) 将表示映到第一分量，反向由 `x` 还原 `(x,t−x)`，故等价于指示函数卷积恒一。
- `dft_convolution`、`spectral_cover` 对任意自然数 `m`：每点恰覆盖 `m` 次，变换后零频给 `|A||B|=nm`，每个非零频率 `k` 有 `F_A(k)F_B(k)=0`；两条件合取，反演得逐点重数 `m`。`spectral_tiling` 取 `m=1`。`tiling_examples` 中模四 `{0,1}` 与 `{0,2}` 唯一覆盖、与全集二重覆盖、与自身有遗漏。[蓝图：卷积](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1177)、[唯一表示](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1551)

<a id="source-29-3"></a>

### 29.3　因子等价与规范代表

[Jedrzejewski，*On the enumeration of Vuza canons*，作者稿 1304.6609，§1 定理 3 前一段](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L236)，Vuza 卡农枚举。记录列因子互换和可逆仿射变换。库内对任意 `n>0` 明确允许两个因子独立平移、同时乘同一个单位、再任选是否交换。

- [related_equivalence、invariants](Math/Rhythm/TilingOrbits.lean) 给等价关系，变换及其逆保持铺砌、两因子均非周期、Vuza 条件。`unique_least` 对两份升序剩余类列表组成的有序对取字典序最小者；`canonical_iff` 同轨得同代表，同代表由传递性回到同轨。
- `affine_correlation`、`different_orbits`：模 16 的 `{0,1,2,3}` 和 `{0,1,2,7}` 各与 `{0,4,8,12}` 铺满，因子大小相同，仅第一组有差计数 3。共同因子周期四，故这里比较普通铺砌轨道。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1564)

<a id="source-29-4"></a>

### 29.4　局部替换与复合

库内由 29.2 的卷积判据推出。对正阶循环群，设 `A,B` 已唯一覆盖，固定 `B`，用 `D` 替换 `A`。[remove_common、replacement_iff](Math/Rhythm/Replacement.lean) 消去公共部分：替换成功推出新增 `D∖A` 和删去 `A∖D` 分别与 `B` 卷积相同，反向加回公共部分恢复唯一覆盖。`replacement_spectrum` 等价地要求 `F_A,F_D` 在 `F_B` 非零处相同，正向约去非零因子，逆向乘回并反演。

`composite_iff`：三因子唯一覆盖推出前两因子和表示无重叠且和集与第三因子唯一铺满；反向先分解和集与第三因子，再唯一拆开前两项。`replacement_period` 中模六固定 `{0,3}`，首因子从 `{0,1,2}` 改为 `{0,2,4}`，保持铺砌而新增周期二。`pairwise_not_enough` 中模八 `{0,1}`、`{0,2}`、`{0,3}` 两两无重叠，三项和 3 重复、7 缺失。[蓝图](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Blueprint/src/content.tex#L1576)

## 正文未得或尚未逐条核对的材料

本册以各节列出的版本、章页和条文为清点范围。未清点章节包括 Macran 校本卷三第 149 页所引片段以外的内容、Gilles 录文所引唱名与转唱条文以外的内容，以及 Cochlaeus 第二篇第八章所引三行以外的内容。仅有书目或摘要的著作，其正文章节均待清点。下表另列转引材料、已定位章节中尚缺的定义、假设和版本对照。未记年代的资料保留原定位号。

| 编号 | 作品、版本和理论传统 | 缺项及当前采用范围 |
| --- | --- | --- |
| 23.1、23.3、23.4 | [Meredith 2006](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L13)、[Hudak 等 1996](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Index.md#L11)、[Harrison](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Syntax/Phrase/Sources.md#L66) | Meredith 的章页及 ps13 算法细则未登记；Hudak 等仅取 §§2–4 所列接续规则；Harrison 未记刊年与具体页段。短倚音份额取库内条件。 |
| 24.4 | [Nyhoff 等](Services/Formalization/examples/comma/source.json) | 核对记录未列刊年。 |
| 24.4 | [Farup 2014](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L206) 转述 Neidhardt 一号良律 | Neidhardt 原典版本、页码、起算音、五度顺序、偏差方向和单位待核。 |
| 25.1 | [Carey、Clampitt 1989 良构音阶研究及勘误；Clough、Douthett 1991 最大均匀集研究](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Index.md#L17) | 两文仅有书目，正文未得。[Carey、Clampitt 勘误](https://doi.org/10.2307/746152) 亦仅书目，所改条文及其适用条件待核。 |
| 25.1 | Harasim 等 2020 在线稿 §§2、5、7 | 已对照定义 2.2–2.3、5.1、5.3–5.5、5.7 和 §7 的 7.1–7.6。其余条目、版本间异文及定理 7.6 引用的 Carey、Clampitt（1996）原文待核。 |
| 25.2、25.3 | [梅西安《我的音乐语言技法》、Euclid 传统《正典分割》、Guido《Micrologus》](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4.md#L295) | 原著版次、年代、章页与原条文待核。七种调式依库内掩码；四音列据 Macran 校本及 Williams；圣咏据 Parncutt、Cornelissen 等。后三项现代研究中 Williams、Parncutt、Cornelissen 等的刊年未列。 |
| 25.4 | [Sultanova、Bariseri 2012；Ijzerman 2024](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L215)，唱名史与教学 | 前者只定位 Guido 和赞美诗行首唱名，后者仅摘要提及音域、六声音阶、圭多手与唱名。MEI 版本按提交固定，未逐时代拆出全部适用层级。 |
| 26.2 | [Forte 1973 原书附表、Nuño 的集合类研究](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L218) | 原书附表未取得；Nuño 刊年未列。两种规范排列、音程向量次序和后置标志分别依据 Nuño 与软件表，不把软件逐行复核归入原书核对。 |
| 26.4 | [Keleti、Kolountzakis 2006](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Index.md#L24)，集合重构 | 仅书目，未登记所用章节、原定理及假设。 |
| 26.4 | Kakarala [2012 期刊版](https://doi.org/10.1007/s10851-012-0330-6) | 公式与定理编号据作者稿 §1、§4，期刊版异文及 `L¹` 代表元的逐点约定待核。 |
| 27.1、27.2 | [Lewin，*Generalized Musical Intervals and Transformations*；Buchler 2007](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L223) | Lewin 仅书目，版本、年代、章节待核；Buchler 仅核摘要，正文对双重变换、感知和递归层级的判断待逐条定位。 |
| 28.1–28.4 | [Tymoczko，*A Geometry of Music*；Genuys 2019](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L228) | 前者仅书目，版次、年代、章节待核。后者 §§2–4 已定位主题，尚缺逐条原量词及 `ω` 伪距离的定义对照。 |
| 29.1–29.3 | [Morrill；Gómez 等；Kolountzakis、Matolcsi 2009；Jedrzejewski](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4-Sources.md#L233) | Morrill、Gómez 等、Jedrzejewski 未记刊年。主型、尾型与正逆序的逐项关系，以及可逆仿射变换的原参数范围待核。29.2 的有限交换群原式与循环群特例分列。 |

## 最小待证陈述与依赖

[计划](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/PLAN4.md#L275) 已勾选这 28 项。以下逐项区分超出当前量词的推论、原表核验及缺少定义的解释性判断；均为核对边界，没有将原文缺项改写成作者命题。

| 编号 | 最小待证陈述或待核判断 | 前提与依赖 |
| --- | --- | --- |
| 23.4 | 若扩展到任意回跳，给定初始状态后，证明每条合法展开轨迹有限，并能取回每个输出的原位置。 | 先给回跳状态、轮次更新、出口与严格下降的良基量；现有 `Passage.read_position` 只覆盖有限嵌套。 |
| 24.4 | 逐个五度核对 Neidhardt 原表与 `neidhardt_amounts` 的偏差是否相同。 | 需原典版本、页码、起算音、顺序、偏差方向及单位换算。`neidhardt_closes` 证明 Farup 所列配置的闭合，原表同值后可复用。 |
| 25.1 定义 2.3、5.1 | 取 `d=k≥2`、`c=n`。对任意循环嵌入选起点，构造严格递增的整数提升 `p`，使 `p(j+k)=p(j)+n`。对 `0≤i<k` 证明 `spec(i)` 恰为所有 `span s j i` 的取值集。 | 先用定义 2.2、2.3 的单射和循环序在一个周期内排列像，再按周期延拓为 `Scale.Cyclic`。需逐起点验证顺向音程与提升之差一致。 |
| 25.1 引理 7.1 | 将 `noncoprime_myhill` 的模四、模六音阶投回循环有序集，逐例验证原定义 5.5 并比较原周期互素条件。 | 依上行的谱对应和投影保持循环序。引理 7.3 处理归约周期 `m`，由 `myhill_reduced_even` 与 `myhill_iff_coprime` 得 `gcd(k,m)=1`。 |
| 25.1 引理 7.5 | 两音阶定义域相同且有共同的 *interval word*，分别核对 `Myhill` 和 `WellFormed` 在两个方向的传递。 | 依定义 7.4 对齐起点，比较相邻步长的升序编号。`Rescaled.myhill` 用正比例差从原列传到归约列，`Rescaled.wellFormed` 从满足 Myhill 性质且最大均匀的归约列还原良构性。一般共同词条件下，须分别比较逐级距谱的大小和生成链的等距条件。 |
| 25.1 定理 7.6 | 按定义 5.7 判定 `k≥2`、良构且 `gcd(k,n)=1` 是否推出 `Myhill`。另一方向的 `wellFormed_of_myhill` 只给出良构性，原周期互素另见引理 7.1。 | 依 `WellFormed` 的生成链、`wellFormed_iff_links` 与逐级距谱。原文对照需取定理 7.6 引用的 Carey、Clampitt（1996）正文。 |
| 25.1 早期文献 | 分别核对 Carey、Clampitt（1989）良构条件的勘误前后差异，以及 Clough、Douthett（1991）的最大均匀条件与 `MaximallyEven` 是否双向相符。 | 需两篇正文及勘误，先对齐音阶基数、周期、级距范围及是否排除退化情形。 |
| 25.2–25.3 | 原著七种音阶逐一归一化后是否与 `historical` 同轨；给定原典两列是否满足 `Greek.bridge` 的接续；每条指定圣咏及调式是否同时满足该版终止音、音域、吟诵音、变音规则。 | 分别需梅西安谱表、对应版本的四音列关系和 Guido 的规则表。七种调式使用 [Messiaen.SameOrbit](https://github.com/UynajGI/Musiclib/blob/c543f942400d08c906fe05f2b96c5d042d07fa90/Math/Transformational/Messiaen.lean#L46) 的移调等价；圣咏复用 `Chant.both`。 |
| 25.4 | 给定时代与记谱上下文，逐个读法核对其许可层级、比例及分割点是否产生规定的时值序列。 | 需 MEI 各时代的规则及上下文到 `Mensural.Reading` 的映射；`total`、`replace` 已处理选定读法后的时长。 |
| 26.2 | 对原书附表的每个条目，核对代表所属 T/I 轨道、同基数序号及 Z 伙伴是否与模型一致。 | 需原书表项、规范比较方向和每对主项选择；依赖 `equal_iff`、`serial_inj_iff`、`consecutive`。 |
| 26.4 集合重构 | 核对 Keleti、Kolountzakis（2006）所用的群、集合类别、相关函数和允许的等价变换，确定哪些结论可与 `triple_iff_translate` 逐项比较。 | 需原文的章节、定理编号及假设。库内判据取正阶循环群、集合指示函数和非零谱条件。 |
| 26.4 重构 | 对紧群 `G` 及 `r,s∈L¹(G)`，若每个不可约酉表示的 `R(α)` 可逆，且 `a₃,s=a₃,r` 在 `G×G` 上几乎处处成立，验证存在 `x∈G` 使 `s(g)=r(xg)` 在 `G` 上几乎处处成立。 | 53.4 的 [reconstruction](Math/SetTheory/CompactEvaluation.lean) 已证明紧 Hausdorff 群上按 Haar 测度和积测度取等价类的版本。作者稿的逐点结论另需控制代表元，例如两函数连续。`triple_iff_translate` 限有限循环群的指示函数。 |
| 26.4 平移 | 对上述 `G,r,s`，若存在 `x∈G` 使 `s(g)=r(xg)` 几乎处处成立，验证两三阶相关在积测度下几乎处处相等。 | 53.4 的 [translate_preserves](Math/SetTheory/CompactTriple.lean) 由 Haar 测度的左不变性及换元证明，无需谱条件。 |
| 29.2 | 对有限交换群 `G` 的任意子集 `A,B`，验证每个元素有唯一和表示 ⇔ 两集基数积为群阶且对偶群中每个非平凡特征 `χ` 满足 `F_A(χ)F_B(χ)=0`。 | 取计数测度，正向由卷积恒一分平凡和非平凡特征求值，反向由对偶群上的傅里叶反演恢复卷积。现有 `spectral_tiling` 限正阶循环群。 |
| 27.1–27.2 | 核对 Lewin 所用乘法次序换成库内次序后是否给同一保音程条件。若考察感知判断，须为每个已定位判断列出刺激、被试任务及判定指标。 | 需 Lewin 原定义和 Buchler 正文。`equivariant_iff`、`weak_iff` 只涉及结构与赋音，感知部分待有明确观察量后再定命题。 |
| 28.1、28.4 | 逐项比较给定原定义与 `Shapes` 的轨道关系；对不同基数和弦，先确定两种模型是否保留重数、允许空集、如何收费，再比较指定实例的距离。 | 需定位 Tymoczko 的取商步骤，按 Genuys §2 核对离散群作用条件和库内连续移调的差异，按 §§3–4 分别核对 Hausdorff 距离和 `ω` 伪距离。`Entries.single` 给单声部对照值 `min(d,a+b)`，`empty_source`、`empty_target` 给边界值。 |
| 29.1、29.3 | 在原文参数域内，分别检验主型与尾型是否可转成库内支集的旋转，原仿射等价与 `related_equivalence` 是否双向相容。 | 需两种词的起点、方向和仿射参数约束。已证 `bjorklund_rotations`、`canonical_iff` 使用本节明确的约定。 |
