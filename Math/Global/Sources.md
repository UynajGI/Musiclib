# 各地律制与音级表

[数学库索引](../README.md#各地律制) · [谱本及版本对照](../../PLAN4-Chapters39-44.md)

模块以 `Math.Global` 开头，命名空间以 `Musiclib.Global` 开头。例如 `import Math.Global.Lu` 后，`semitone_cents` 的全名是 `Musiclib.Global.Chinese.semitone_cents`。以下按计算对象区分律名、归一化的频率比、音级位置、相邻格数与实测音分。

## 希腊四音列

[Math.Global.Greek](Greek.lean) 依赖 `Math.Tuning.Basic` 的正频率比。`Greek.Division` 记录三个音程，`width` 取三者之积。`pair` 对两个宽度均为纯四度的输入证明：共用端点时总跨度为 16/9，中间隔一个全音时为 2。

**来源与条件。** [第 25.3 节](../../PLAN4-Chapters23-29.md)列出 Aristoxenus《和声学原理》Macran 校本卷三第 149 页的接合与分离条件。原文谈相继且同形的四音列。库内乘积公式只用两个四度的宽度，分离时取全音 9/8。

## 律名、宫调名与律高

| 模块 | 主要声明与直接依赖 |
| --- | --- |
| [Math.Global.Chinese](Chinese.lean) | 依赖 `Math.Tuning.EqualTemperament` 与 `Core.Time`。`pipeStep` 计算三分损益，`jingfang_distinct` 证明 60 个归一化频率比互异。`name_tables_nodup` 分别检查京房律名和燕乐调名。 |
| [Math.Global.Lu](Lu.lean) | 依赖 `Chinese`。`root_octave`、`successive_roots`、`semitone_cents` 比较逐次开方与正十二次方根；`change_mode`、`shift_roles`、`orbit_iff` 区分音集、主音和职能。 |
| [Math.Global.Zheng](Zheng.lean) | 依赖 `Lu`。`Chinese.Zheng.valid_iff` 把主音许可化为唯一正音位置，`valid_count` 计算各表的具名位置，`same_set_other_tonic` 给出同集异主音例。 |
| [Math.Global.ZhuMeasure](ZhuMeasure.lean) | 依赖 `Lu`。`weights`、`precision`、`exact_floor` 分列倍律、正律、半律的位权和精度。`geometric_loss` 处理逐步向下截位，`divisor_error` 只近似除数，`total_error` 和 `zhu_error` 合并两种误差。 |
| [Math.Global.ZhuCents](ZhuCents.lean) | 依赖 `ZhuMeasure`。`table_cents` 对六项表值换算音分，`zhu_cents` 估计逐步截位后的音分误差。 |

**律名和调名。** `jingfangName` 按《後漢書》卷九十一《律曆上》相生顺序列六十律，索引 0、11、12 对应黄钟、中吕、执始。`jingfang` 每次按纯五度相生再折回八度。`yanYueName` 按《新唐書》卷二十二《禮樂十二》列七宫、七商、七角、七羽。相对音程表须另给绝对参照才能确定律高；`anchored` 和 `name_ambiguity` 对照两种输入。

**宫调表。** [Wang 等，ISMIR 2022](https://doi.org/10.5281/zenodo.7316669)，第 345 页图 1、第 346 页表 1 及注 2，[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。取宫为 0，五声为 0、2、4、7、9；清乐加 5、11，雅乐加 6、11，燕乐加 5、10。每表以十二个宫位和五个正音作主音得 60 个位置。若允许七个音级都作主音，则有 84 个位置。`run_excluded` 说明燕乐闰虽属该音集，仍被正音主音条件排除。

**新法密率。** [《樂律全書》四库本数表](../../PLAN4-Zhu.md)列出卷一 6b、10a 及卷二十六 27b、38a–38b、43b–44a 的应钟倍律。以黄钟正律一尺为一，分母为 `10^24`。`Chinese.zhu25_bound` 验证 1.059463094359295264561825 低于精确值且相差小于 `10⁻²⁴`。`Lu` 中的 `zhu25_digits` 核对截位，`historical_gap` 和 `cent_drift` 分别估计十二步幂差与音分漂移。

卷二十六 38a–42b 与卷三 26a–28b 的两表分别记录长度。`repeated_or_final` 从二尺计算两步：每步截到寸得十六寸，只在末步截位得十七寸。换算音分采用有效长度与频率之积恒为正常数的模型，并要求截位后长度仍为正。`collapsed` 给出只留整尺时长度降至零的算例。

## 印度音级与走向

[Math.Global.Indian](Indian.lean) 从 `Math.Tuning.Basic` 引入正频率比。`Indian.ratio` 给出 22 个位置，`shruti` 取对应音高；`Tala.atBeat` 定位循环拍，`tihai_mod` 和 `repeated_return` 检查三叠句的末击。

**古代计数。** [《舞论》28.21–26，Haresh Bakshi 转写本](https://github.com/lalitaalaalitah/sanskrit-documents-dump/blob/d9eb44f9a48d2c40aa994479e00689d5b7476c07/sanskritdocuments.org/doc_z_misc_major_works/natya28.html#L117-L135)从 Sa 向上列 3、2、4、4、3、2、4 份。[Nānyadeva《Bharatabhāṣyam》Part I，Desāī 编，1961](https://github.com/vishvAsa/kAvyam/blob/ddad637ef8c8a6df3bd3f9041d048bef19f8e394/laxaNam/kalAvisheShaH/sangItam/nAnyadevaH_bharatabhAShyam/sarva-prastutiH/02.md#L1509-L1521) 14.36 列出三类 grāma；14.60–62 将 Pa 所辖一份移至 Dha。[Syntax.Global.Grama](../../Syntax/Global/Grama.lean) 的 `grama_counts` 以 Sa 为零，比较 Pa 从位置 13 移到 12 的两表。

**现代比值与乐句。** `ratio` 取 [Komaragiri（2010）第 8 页](http://www.madhumohan.com/Articles/Music%20Academy%202010%20Paper.pdf) Modern Values 一列，用低音 1 替换高音 2，位置 13 为 64/45。[Raga](../../Syntax/Global/Raga.lean) 另保留高八度 2。[Bhimpalasi](https://ragajunglism.org/ragas/bhimpalasi/) 示例取上行 Sa g ma Pa n Sa、下行 Sa n Dha Pa ma g Re Sa，检查 gmPnDP 中的转折。`glide` 的对数线性插值由库内另设。

**循环首拍。** [Clarke（2017）§7.2](https://doi.org/10.30535/mto.23.3.3)讨论三叠句末次结束与 sam 的重合。实现从 sam 起计第一拍，句长包括末次落点，间隔取两次之间的空拍数。周期为 `N` 时，恰在下一轮首拍要求末击位于 `N + 1`；只检查同余会同时接受后续各轮的首拍。

## 卡纳提克音阶、装饰与分组

[Math.Global.Carnatic](Carnatic.lean) 依赖 `Math.Global.Indian`。`Carnatic.Mother` 记录母表，`Daughter` 保留上行、下行及重复音。`mothers_iff` 检验两列的音都来自母表且两向都有 Sa。[Math.Global.CarnaticEdges](CarnaticEdges.lean) 再用 `Ban` 分方向检查相邻音对，`allowedMothers_iff` 判定满足禁行条件的母表。`adorn_iff` 和 `interior` 用连续对数频率偏移表示骨干采样之间的装饰。

**来源与条件。** [Imai 作者稿 §1](https://arxiv.org/abs/2109.12475) 固定 C、G，在 F 与 F♯ 中取一，另两个四音区各取二。[Koduri 等（2014）§1.1 图 1](https://doi.org/10.1080/09298215.2013.866145)区分十二个位置与十六个音名。`fibers` 在位置 2、3、9、10 各得两个音名。各流派的有向禁表由调用者提供，重复音形成自环。`direction_matters` 以 0→7 和 7→0 比较方向。

[Kuriakose 等（2015）§I](https://doi.org/10.1109/NCC.2015.7084906)采用 mrudangam 击、mātra 和 tāla 周期的层级。`Grouping` 取非空正整数分组和各组等时细格数；`offset_example` 与 `last_attack` 分别展示混合细分与统一四分下的落点。

## 阿拉伯四音列与甘美兰音分

[Math.Global.Maqam](Maqam.lean) 依赖 `Core.Pitch`。`Grid` 选择等分数，`steps` 记录音程格数，`Mode.join` 在折回八度前拼接两个音列，`glue_examples` 核对接续位置。[Math.Global.Gamelan](Gamelan.lean) 依赖 `Math.Acoustics.Sethares` 与 `Core.Pitch`。`measured_steps` 检查相邻音分，`complementary_iff` 和 `split_count` 检查 polos 与 sangsih 互补的条件及分配数。

**等分近似。** [Alsiadi 升序表](https://www.microtonaltheory.com/microtonal-ethnography/arabic-maqamat-in-53-edo-per-alsiadi)的 53 等分近似取 Rast 为 9、7、6，Bayati 为 6、7、9，Hijaz 为 5、13、4。五音 Rast 追加 9。24 等分版本使用独立的格点表。

**实测音分。** DaMuSc `Data/measured_scales.csv`，提交 `9a4589b99d229691fbefd99b4174e39814789a16`，两行均源于 A. J. Ellis（1885）*On the Musical Scales of Various Nations*。M0404 为 228、256、244、232、240；M0408 为 137、309、129、112、133、278、102。各行之和均为 1200 音分。`tone` 使用的频谱拉伸指数须另给。
