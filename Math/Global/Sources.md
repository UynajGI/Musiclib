# 各地律制模块与来源

本页按 `Musiclib.Global.*` 模块整理 Lean API，并保留论文、原典、版本、页码和建模取值依据。可从[各地律制模块索引](../README.md#调律音阶与地区音列)进入；Core 的基础音高与时间定义见 [Core API](../../Core/README.md)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Global/Greek` | `Musiclib.Global.Greek`：希腊四音列与接续关系 | `Math.Tuning.Basic` | `Math.Global.Greek` |
| `Global/Chinese` | `Musiclib.Global.Chinese`：宫调音集、调式与相关表格 | `Math.Tuning.EqualTemperament`、`Core.Time` | `Math.Global.Chinese` |
| `Global/Lu` | `Musiclib.Global.Chinese`、`Chinese.Repertory`：律名、律高与文献条目 | `Math.Global.Chinese` | `Math.Global.Lu` |
| `Global/Zheng` | `Musiclib.Global.Chinese.Zheng`：宫调正音、主音位置和计数 | `Math.Global.Lu` | `Math.Global.Zheng` |
| `Global/ZhuMeasure` | `Musiclib.Global.Chinese.ZhuMeasure`：朱载堉长度表、递推截位和误差界 | `Math.Global.Lu` | `Math.Global.ZhuMeasure` |
| `Global/ZhuCents` | `Musiclib.Global.Chinese.ZhuCents`：表值到音分的误差界 | `Math.Global.ZhuMeasure` | `Math.Global.ZhuCents` |
| `Global/Indian` | `Musiclib.Global.Indian`：śruti/grāma 次序、周期和 Tihai 条件 | `Math.Tuning.Basic` | `Math.Global.Indian` |
| `Global/Carnatic` | `Musiclib.Global.Carnatic`：母表、派生音列及对数频率偏移 | `Math.Global.Indian` | `Math.Global.Carnatic` |
| `Global/CarnaticEdges` | `Musiclib.Global.Carnatic`：上下行有向禁边与守禁母表判据 | `Math.Global.Carnatic` | `Math.Global.CarnaticEdges` |
| `Global/Maqam` | `Musiclib.Global.Maqam`：不同等分下的 maqam 音程步数 | `Core.Pitch` | `Math.Global.Maqam` |
| `Global/Gamelan` | `Musiclib.Global.Gamelan`：甘美兰实测音分表与声部关系 | `Math.Acoustics.Sethares`、`Core.Pitch` | `Math.Global.Gamelan` |

每行“依赖”列列出源码中的本库直接 `import`；Mathlib 依赖省略。各行导入名是单模块入口，聚合入口见 [`Math.lean`](../../Math.lean)。

按[历史记谱与各地传统](../../Syntax/README.md#历史记谱与各地传统)找行进规则。例如同一列音可以全部落在母表内，同时触犯某一方向的禁边。复算时将母表、上行、下行与流派限制分列，避免从音级归属直接推定乐句许可。

同名音级在不同表中可能采用不同的八度和起点。查算频率时，先确定所引版本按相生顺序、音高顺序还是相邻音程排列，再将条目换成库内坐标。[各地版本对照](../../PLAN4-Chapters39-44.md)另列原书页码和未校材料。

## 律名、宫调名与律高

`Chinese.jingfangName` 按《後漢書》卷九十一《律曆上》的相生顺序列六十律，采用简体字。索引 0 对应黄钟，11 对应中吕，12 对应执始。`jingfang` 用每次折回一个八度内的五度连生法求频率比。`jingfang_distinct` 证明这 60 个比值各不相同。

`yanYueName` 依《新唐書》卷二十二《禮樂十二》列七宮、七商、七角、七羽。`name_tables_nodup` 分别验证两张表内的名字没有重复。这里的组内列次不指定绝对音高。十二律与五声、七声组合的 60 和 84 个位置是另一项计数。

[Lu.lean](Lu.lean) 的 `root_octave` 以正实十二次方根表示等分半音。`zhu25` 取十进制数 1.059463094359295264561825，`zhu25_bound` 证明它在精确值下方且差小于十的负二十四次方；`truncation`、`historical_gap` 和 `cent_drift` 分别给出幂差界、十二步误差区间和音分漂移。[四库本《樂律全書》卷一 6b、10a 与卷二十六 27b、38a 至 38b、43b 至 44a](../../PLAN4-Zhu.md)给出应钟倍律的 25 位数。以黄钟正律一尺为一，卷一「命尺為京」与卷二十六的大数法给出分母 `10^24`。两卷均据文渊阁本电子转录。

按[新法密率的计算](../../Syntax/EastAsia/Sources.md#新法密率的计算)列出的逐次开方与现代应钟数表，`successive_roots` 核对平方根、平方根、立方根三步和正十二次方根的等价。`zhu25_digits` 验证小数点后 24 位向下截断，`semitone_cents`、`cent_truncation`、`zhu25_cents` 分别计算精确音分、正截位值的累积上界和数表实例。蓝图 `thm:east3-cents`。

[ZhuMeasure](ZhuMeasure.lean) 的 `weights`、`precision`、`exact_floor` 对卷二十六 38a 至 42b 与卷三 26a 至 28b 的两表分列倍律、正律、半律。`geometric_loss` 取每步除后按指定精度向下截位的库内模型，`divisor_error` 只近似除数。`total_error`、`zhu_error` 给两种误差方向相反时的上下界。`repeated_or_final` 从二尺求两步，逐步截到寸得十六寸，末步才截位得十七寸。蓝图 `thm:zhu-measure`、`thm:zhu-recursion`、`thm:zhu-last-step`。

[ZhuCents](ZhuCents.lean) 另设正的有效长度与频率之积为同一正常数。`table_cents` 对六项表值分别换算，`zhu_cents` 在逐步截位后长度仍为正时给出音分误差的双侧界。截位只留整尺时，`collapsed` 给一次除法后长度为零的例子。音分及截位频度均为现代分析条件。蓝图 `thm:zhu-table-cents`、`thm:zhu-successive-cents`。

本库以宫为零，五声取 0、2、4、7、9，清乐增 5、11，雅乐增 6、11，燕乐增 5、10。`change_mode`、`shift_roles`、`tables` 比较固定表内的主音、音集和职能；表名的不同历史用法待分版本核对。`counts`、`orbit_iff`、`representatives` 计算具名位置和忘去绝对宫位的轨道。燕乐名表另用 `anchored` 和 `name_ambiguity` 比较给定绝对参照和仅给相对差的两种假设。`distinguish` 把骨干音、终止音和偏音许可作为输入，`shared_evidence` 给出共同许可例。这些判据是库内推论。

四表采用 [Wang 等，ISMIR 2022](https://doi.org/10.5281/zenodo.7316669) *Automatic Chinese National Pentatonic Modes Recognition Using Convolutional Neural Network*，第 345 页图 1、第 346 页表 1、正文与注 2，[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。取五声及三种七声，略去另两种六声。表内宫、商、角、徵、羽为可作主音的正音；燕乐闰又名清羽。转为宫音相对坐标后，[Zheng](Zheng.lean) 用 `degree_note`、`unique_degree` 给出正音取项和各项互异，`valid_iff` 将主音许可与唯一位置对应，`valid_count` 每表得到 60 个具名位置。`same_set_other_tonic` 比较同集异主音，`run_excluded` 给闰属于燕乐音集却不能作正音主音的例子。蓝图 `thm:east-zheng`。

## 印度音级与走向

文献使用的音级术语与现代频率比表分别登记。读第 13 个位置的数值时，须先核对八度端点的处理。

[《舞论》28.21–26，Haresh Bakshi 转写本](https://github.com/lalitaalaalitah/sanskrit-documents-dump/blob/d9eb44f9a48d2c40aa994479e00689d5b7476c07/sanskritdocuments.org/doc_z_misc_major_works/natya28.html#L117-L135) 第 21 颂列七个 svara，22–23 颂区分音间关系及 grāma。第 24 颂从 Sa 向上计 śruti 为 3、2、4、4、3、2、4；25–26 颂把 Ni 到 Sa 的四份移到首项。[Nānyadeva《Bharatabhāṣyam》Part I，Desāī 编，1961，14.36](https://github.com/vishvAsa/kAvyam/blob/ddad637ef8c8a6df3bd3f9041d048bef19f8e394/laxaNam/kalAvisheShaH/sangItam/nAnyadevaH_bharatabhAShyam/sarva-prastutiH/02.md#L1509-L1521) 另列三类 grāma；同篇第 1703–1746 行 14.60–62 将 Pa 所辖一份移至 Dha。`grama_counts` 以 Sa 为零，两表仅 Pa 从 13 变 12。下文现代比值与 `glide` 对数线性插值由库内另选，计数本身不指定频率。

## 卡纳提克音阶、装饰与分组

[方向禁边](CarnaticEdges.lean)使用两张外给的有向音级对表，延续 `Daughter` 的音级位置编码。每列分别配对相邻项，保留重复音形成的自环。`direction_matters` 对上行 0、7 与下行 7、0 比较正反两张禁表；该算例的禁表为库内输入。

[Imai 作者稿 §1](https://arxiv.org/abs/2109.12475) 固定 C、G，在 F 与 F♯ 中取一，另两个四音区各取二。[Koduri 等 2014，§1.1 图 1 邻段](https://doi.org/10.1080/09298215.2013.866145) 区分十二个位置与十六个音名；同一组 svara 可因 gamaka 区分 rāga。`Carnatic.fibers` 在位置 2、3、9、10 各有两个音名。`Daughter` 只定义借母表音、两向都出现 Sa 的派生条件，保留音列顺序和重复。`mothers_iff` 判定全部许可母表，未在此模型设定具体流派的禁行与曲折规则。`adorn_iff` 和 `interior` 以任意连续的对数频率偏移刻画指定骨干采样和音间变化。

[Clarke 2017，§7.2](https://doi.org/10.30535/mto.23.3.3) 描述北印度三叠句末次结束通常与 sam 重合。`Indian.repeated_return` 另约定自 sam 起、末击计一。[Kuriakose 等 2015，§I](https://doi.org/10.1109/NCC.2015.7084906) 采用 mrudangam 击、mātra、tāla 周期层级。南印度 `Grouping` 另取非空正整数分组和各组等时细格数，偏移显式给出，不预设末击与句长的换算。`offset_example` 的混合细分和 `last_attack` 的统一四分均为库内算例。

## 现代频率比与北印度例句

`Indian.ratio` 采用 Komaragiri（2010）[论文第 8 页](http://www.madhumohan.com/Articles/Music%20Academy%202010%20Paper.pdf) 的 Modern Values 一列。用低音 1 代替上方八度 2，第 13 个位置为 64/45。`Raga.frequency` 另外保留八度 2。

[Bhimpalasi](https://ragajunglism.org/ragas/bhimpalasi/) 示例将上行简化为 Sa g ma Pa n Sa，下行为 Sa n Dha Pa ma g Re Sa。ma 为主音，Sa 为次主音，检验的特征片段是 gmPnDP，其中 n→D 是转折。上行跳过 Re、Dha。音高表中的格点选取只为演示有向规则，未模拟滑音、语境音准和更多乐汇。

## 阿拉伯四音列与甘美兰音分

音列步数以等分律的一格为单位，实测表的相邻距离以音分为单位。检查一周的总和时，前者回到指定格数，后者回到 1200 音分。

`Maqam.steps` 的 53 等分版本按 [Alsiadi 升序](https://www.microtonaltheory.com/microtonal-ethnography/arabic-maqamat-in-53-edo-per-alsiadi) 近似，Rast 用 9、7、6，Bayati 用 6、7、9，Hijaz 用 5、13、4。五音 Rast 追加 9。24 等分版本独立计算。

### DaMuSc 的两条实测记录

`Gamelan.measured_steps` 对照 DaMuSc 的 `Data/measured_scales.csv`，提交 `9a4589b99d229691fbefd99b4174e39814789a16`。两行均源于 A. J. Ellis 的 *On the Musical Scales of Various Nations*（1885）。M0404 的相邻音分为 228、256、244、232、240，M0408 为 137、309、129、112、133、278、102。各自相加为 1200 音分。`tone` 可以配上另选的拉伸频谱，表中没有给出该乐器的拉伸指数。
