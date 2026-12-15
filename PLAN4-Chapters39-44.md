# 律书、谱本与演奏传统的版本对照（39–44）

本册是第四版任务 39–44 的版本来源附录，共保留 26 项。先按[第四版索引](PLAN4-Index.md#律学与各地传统)查编号，再查[律表](Math/Global/Sources.md)、[谱本与演奏规则](Syntax/README.md#历史记谱与各地传统)和[原件与标注](Services/Corpus/audit/world/README.md)。套曲名、谱字、演奏版本和录音位置分别记录。 [第四版总表](PLAN4.md) · [来源总表](PLAN4-Sources.md) · [朱载堉数值附录](PLAN4-Zhu.md) · [木卡姆附录](PLAN4-Muqam-Check.md) · [理论范围](THEORY.md)

[52.1–52.3](PLAN4.md) 对读 [39.1–44.5](PLAN4.md) 时，按底本、转录、论文和录音分别登记年代。后续证明中，[53.11–53.13](THEORY.md#乐句配写与演奏)处理工尺与古琴的联合指法、卡纳提克上下行及合并领答；[54.6、54.7、54.12、54.13](THEORY.md#阶段-54-的证明结果)处理旋法行进、周期落音、骨干和音节内归约。具体谱例沿用各条所列的版本与分句。

| 范围 | 可交叉核查的材料 |
| --- | --- |
| 39–41 | [应钟倍律的位权](PLAN4-Zhu.md) · [工尺谱及乐器版本](Syntax/EastAsia/Sources.md) |
| 42–43 | [音级表](Math/Global/Sources.md) · [达斯坦的转接](PLAN4-Muqam-Check.md) · [两地 Segah](PLAN4-Muqam-Names.md) |
| 44 | [合奏与分声](Syntax/Traditions/Sources.md) · [逐音配词](PLAN4-Waiata.md) · [句末音节](PLAN4-Waiata-Text.md) |

[逐项索引](PLAN4-Index.md)和[既有核对记录](PLAN4-Sources.md)给出编号与出处。未载原文量词的谱例按单例登记。命题中的全称、存在、等价与构造反例归入库内推论。

**版本与导入。** 以 `c543f94` 为基线，按 `57b815e` 补核。[Musiclib](Musiclib.lean) 经 [Math](Math.lean) 与 [Syntax](Syntax.lean) 导入下列模块。「东亚增补」指 `799e101` 已导入的 [Lu](Math/Global/Lu.lean) 和 [Transmission](Syntax/EastAsia/Transmission.lean)。声明按所链文件和命名空间列短名。蓝图：[东亚](Blueprint/src/p4east.tex)、[东亚增补](Blueprint/src/p4east3.tex)、[五正音](Blueprint/src/p4zheng.tex)、[南亚至大洋洲](Blueprint/src/p4regions.tex)、[分声与歌唱](Blueprint/src/p4oral3.tex)、[半行计量](Blueprint/src/p4waiata.tex)。

古籍转录的 WYG、SBCK 分别指文渊阁四库全书本、四部丛刊本。日期取 Kanripo 文件的 `#+DATE`，页标与行号指固定提交的转录。底本刊刻、转录和现代论著出版分别记年。

## 39 中国律学、宫调与旋法

<a id="source-39-1"></a>

### 39.1 三分损益与八度等价

| 文献、版本与年代 | 体系、章节、原术语与规则 |
| --- | --- |
| [《吕氏春秋》电子本，底本年代待核](PLAN4-Sources.md)；对读 [SBCK 卷六 3a，2015-09-11 转录](https://github.com/kanripo/KR3j0009/blob/74dcec0914faecae78b23ed32a2c4490747dd0c2/KR3j0009_006.txt#L58-L64) | 《季夏纪·音律》「三分所生」，益一分上生、去一分下生。取相生操作。 |
| [《後漢書》卷九十一电子本，底本年代待核](Math/Global/Sources.md)；对读 [WYG 卷十一 2a，2015-08-24 转录](https://github.com/kanripo/KR2a0009/blob/6db36b6dcbe843b825354c22e9be9193d0137c04/KR2a0009_011.txt#L30-L33) | 京房律学，《律曆上》「三生二」「三生四」及六十律相生次序。黄钟、中吕、执始、南事依次对应下标 0、11、12、59。 |
| 《後漢書》同一 WYG 转录，[6a](https://github.com/kanripo/KR2a0009/blob/6db36b6dcbe843b825354c22e9be9193d0137c04/KR2a0009_011.txt#L104-L105)、[12a](https://github.com/kanripo/KR2a0009/blob/6db36b6dcbe843b825354c22e9be9193d0137c04/KR2a0009_011.txt#L212-L213) | 6a 作「質未」，12a 作「上生質末」。[蓝图 `thm:east-collation`](Blueprint/src/p4east.tex) 只核对所载字形与库内简体名的对应。 |

「三生二」「三生四」分别以管长乘 2/3、4/3 表示。[Chinese](Math/Global/Chinese.lean)（`Musiclib.Global.Chinese`）将初长定为 1，另规定以 3/4 为折回分界，对任一正有理管长，长于 3/4 则乘 2/3，否则乘 4/3。`reciprocal_step` 给倒数的两种乘因子。库内延长递推，令频率比为管长倒数 `fᵢ`；`pythagorean`：每个自然步 i 存在自然数 m，使 `fᵢ=(3/2)^i / 2^m`。

- 必要：任意自然数 i、j 和整数 k，若 `fᵢ/fⱼ=2^k`，消去折回因子，用 [three_two_independent](Math/Tuning/Basic.lean) 得 i=j，再得 k=0。充分：同一步且 k=0 时两边都为 1。`octave_ratio` 给两向，`octave_equiv_iff` 对 k 取存在量词。
- 限制到 `Fin 60` 得 `jingfang_octaves`，取零次幂得 `jingfang_distinct`。`name_tables_nodup` 另核表内无重名。[Lu](Math/Global/Lu.lean) 的 `zhi_variant` 按 `normalizeZhi` 将两写归至第 48 号「质末」。
- 反例：`octave_examples` 比较 0、12、60 步，60 与 12 不差整数个八度。第 60 步只属于递推。`zhonglu_comma` 算出第 12 步恰为毕达哥拉斯音差，异于 1。

<a id="source-39-2"></a>

### 39.2 十二律、京房六十律与新法密率

| 文献、版本与年代 | 体系、章节、原术语与规则 |
| --- | --- |
| 39.1 两种相生记录 | 取相生的十二项和六十项；各项的比值按同一倒数递推计算。 |
| [《律曆初階上》一《律學》](https://github.com/kujihhoe/qinzang/blob/4945b21c1fa0fea9d34f458afb99de50544fc804/content/key/1-律曆初階/01-律學.md#L4-L8)，2017-12-11 发布，2021-12-06 修订 | [第 483 行起](Syntax/EastAsia/Sources.md)「新法密率」节，以黄钟正律为一，依次求蕤宾、南吕、应钟，开平方两次再开立方。 |
| [朱载堉《樂律全書》四库本，序文题年 1596](PLAN4-Zhu.md) | 卷一 6b 至 7a、10a 以黄钟正律一尺为一求应钟倍律，取其为除数生成次律。卷二十六 3a 至 4b、27b 至 32a 释位权和空寸、空微。按中等数一京为十的二十四次方，故 `q=1059463094359295264561825/10²⁴`。转成向上的频率比另假定频率与有效长度成反比。 |
| [natural-tuner 数表 `f28f5cc` 第 129–140 行](Syntax/EastAsia/Sources.md)，提交日期 2026-12-13 | 现代数表应钟行列 1.059463094359295264561825。与卷一、卷二十六长数一致。卷三 27a 通长只列至尺下 17 位。 |

[Chinese](Math/Global/Chinese.lean) 的 `jingfang` 与 [Lu](Math/Global/Lu.lean) 的 `twelve_step`：对每个 `Fin 12` 下标，十二律取六十律同号值。`fifths_open` 排除每个整数八度指数；与 `root_octave` 的 `r=2^(1/12)`、`r^12=2` 对照。

- `truncation`：任意实数 `0≤q≤r`、`r−q≤ε`，对每个自然数 n 有 `0≤r^(n+1)−q^(n+1)≤(n+1)εr^n`。`zhu25_bound` 对上表 q 给 `0<r−q<10⁻²⁴`；`historical_gap` 给 `6681≤10²⁷(2−q^12)<6682`，截位后十二步不闭合。
- 东亚增补 `successive_roots`：任意非负实数 r，有非负 x、y 满足 `x²=2, y²=x, r³=y` 则 r 为上述精确根；反向取 `x=r⁶, y=r³`。`zhu25_digits` 给 `⌊10²⁴r⌋=1059463094359295264561825`。
- 现代音分函数 `C(x)=1200 log(x)/log 2` 取正频率。`cent_drift` 给 n 次幂的差等于单步音分差乘 n。东亚增补 `semitone_cents` 给精确根 100 音分；`cent_truncation` 对任意 `0<q<r, r−q≤ε, n>0` 给 `0<C(rⁿ)−C(qⁿ)≤1200nε/(q log 2)`；`zhu25_cents` 取上述 q 和 `ε=10⁻²⁴`。

- [ZhuMeasure](Math/Global/ZhuMeasure.lean) 的 `weights`、`exact_floor` 对倍、正、半律 `k=1,2,4` 和两表 `u=10²⁴,10¹⁷` 证明各读数为 `⌊ur/k⌋`。另设原长 `x≥0`，每步以 `0<q≤r` 为除数后向下截到 `1/u` 尺，`u` 为任意正整数。`total_error` 对任意自然步数 n 和 `ε≥r−q` 给出 `−(∑ᵢ₌₀ⁿ⁻¹ q⁻ⁱ)/u ≤ Lₙ−x/rⁿ ≤ xnε/(rqⁿ)`。`repeated_or_final` 从二尺求两步，逐次截到寸得十六寸，末步截位得十七寸。这一计算假设与原表精度分列。

- [ZhuCents](Math/Global/ZhuCents.lean) 另设 `f(x)=c/x`，常数 c 与长度 x 均正。任取卷二十六积算表或卷三通长表 t，任取倍、正、半律 k，令 `m=digits t k`、`u=scale t`、`j=octaves k`。对任一正整数 n，`table_cents` 给 `0<C((u/m)ⁿ)−n(1200j−100)≤1200n/(m log 2)`。n=1 对应单项读数，其余是重复同一比值的推论。[三行读数](PLAN4-Zhu.md)依次见卷三 27a、27b、28b；卷二十六 38a–38b、40b、42b，另见 43b–44a、46a、48a。
- 对任意正除数 q、正初长 x 和正整数精度 u，记 `Gₙ=(∑ᵢ₌₀ⁿ⁻¹ q⁻ⁱ)/u`。`positive` 以 `Gₙ<x/qⁿ` 保证 `Lₙ>0`。取卷一 q、n 正且 `Lₙ>0`，`zhu_cents` 给 `−1200n/(10²⁴ q log 2) ≤ C(x/Lₙ)−100n < 1200Gₙ/(Lₙ log 2)`。`collapsed` 取 x=u=1，首步得零，不能换算频率。

<a id="source-39-3"></a>

### 39.3 宫位、主音与音级职能

[四表的采用范围](Math/Global/Sources.md)：[Wang 等（ISMIR 2022）](https://doi.org/10.5281/zenodo.7316669)第 345 页图 1、第 346 页表 1 与注 2，按现代五声性调式取五声及三种七声，另两种六声未取。该文采用 CC BY 4.0。以十二音级类计律位，宫为相对零。宫商角徵羽取 0、2、4、7、9，清乐另加清角 5、变宫 11，雅乐加变徵 6、变宫 11，燕乐加清角 5、闰 10。注 2 记部分学者又称闰为清羽。此处「雅乐」和 41.1 的日本雅乐分列。

- [Chinese](Math/Global/Chinese.lean) 的 `Mode n` 记录宫位 g 与音级 i。[Lu](Math/Global/Lu.lean) 的 `tonic` 为 `g+a(i)`，`collection` 取全表移 g 的像，`functionName` 读律位相对宫的差。任意单射表 a，同宫时不同级推出不同主音，反向由同级必同音得 `change_mode`；音集不随 i 改变。
- `rotate` 改宫而保留 i。`shift_roles` 对任意表、任意移量 t 和律位 x：主音加 t，x 在旧集当且仅当 x+t 在新集，职能不变。`rename_transpose` 给指定音级偏移的换名与移调交换。
- `Repertory.same_collection` 对任意两表 A、B 和宫位 g、h：同集推出音数相同且 `g−h=oA−oB`，这两项也足以恢复同集。偏移按五声、清乐、雅乐、燕乐取 0、0、5、7。`Repertory.different_tonic` 在此条件下把异主音双向归结为 `oA+A(i)≠oB+B(j)`。`tables`、`Repertory.common_example`：雅乐宫 5、燕乐宫 7 同集，同取第一级时异主音，改取雅乐第二级时同主音。

- [Zheng](Math/Global/Zheng.lean) 的 `table_names`、`degree_note` 将正音的五个位置逐一对应到各表。`valid_iff` 对任一带宫位的音级，主音在五正音中当且仅当它唯一来自一个宫位与正音序号对。`valid_count` 每表得 60 个合法位置，`run_excluded` 表明闰在燕乐音集中却不在主音候选中。`same_gong`、`recover_gong` 给同宫同主音判据及给定主音与正音序号的唯一宫位。`same_set_other_tonic` 将上面的异主音条件限制到正音位置。

<a id="source-39-4"></a>

### 39.4 律调计数、燕乐异读和犯调

| 文献、版本与年代 | 体系、章节、原术语与规则 |
| --- | --- |
| [《新唐書》WYG 卷二十二 1a，2018-03-31 转录](https://github.com/kanripo/KR2a0027/blob/320ec8ace39863ceb2c778178c6074a2348d2973/KR2a0027_022.txt#L13-L22) | 《禮樂十二》燕乐二十八调，七宮、七商、七角、七羽各自有序。七商首列「越調」、末列「林鍾商」。 |
| [《宋史》WYG 卷一百四十二《樂十七·燕樂》9b、10b，2018-03-31 转录](https://github.com/kanripo/KR2a0032/blob/144d5640186b8e519673e5603a18667e55b1f449/KR2a0032_142.txt#L167-L186) | 9b 引蔡元定《燕樂》，10b 七商末列「越調」。[蓝图 `thm:east-collation`](Blueprint/src/p4east.tex) 按两种名次分别读。 |
| [《夢溪筆談》SBCK 卷六《樂律二》2a，2015-09-12 转录](https://github.com/kanripo/KR3j0092/blob/3da051f26d2d63d297c961273b12a9fe45503559/KR3j0092_006.txt#L35-L41) | 黄钟、中吕、林钟三律各四调，蕤宾无调，其余八律各一至三调。取总数约束。 |

- [Chinese](Math/Global/Chinese.lean) 的 `counts` 分计十二律与五声、七声的具名位置 60、84 及燕乐名表 28。[Lu](Math/Global/Lu.lean) 的 `orbit_iff`：任意 n，两位置可由宫位平移相接则级号相同；反向取宫位差。`representatives` 得每轨唯一的零宫级号，故为 5、7 轨。
- `tang_song_order` 核的是库内唐表首末值及末项不为「越調」。`shen_distribution` 令 a、b、c 为一、二、三调律的个数，均为自然数且和为 8，则 `12+a+2b+3c=28` 当且仅当 `a=c` 且 `a≤4`。`shen_fibers` 对每个 a 证解存在恰须 `a≤4`，反向取 `b=8−2a,c=a`。
- 任意两张名到律位的映射，若相对同一名 i 的律差处处相同，`anchored` 给两表相同当且仅当 i 的绝对律位相同。`name_ambiguity` 对每张表整体加一，保留所有律差而改变指定名的律位。
- `Reading` 把骨干许可集、唯一终止音和偏音许可集设为输入。任意观测已通过犯调读法时，`distinguish`：仅犯调通过推出有骨干越界、终止不同或偏音越界；任一项足以排除转调。`shared_evidence` 以骨干 `{0}`、终止 0、无偏音使两套限制同时通过。

## 40 中国谱学、琴律、戏曲与多声部

核对工尺谱时先固定两表的定音。若只比较模十二的音级，八度差会消失。弦序、徽位和开孔数还须按具体乐器另作比较。

<a id="source-40-1"></a>

### 40.1 工尺谱的跨表译读

| 文献、版本与年代 | 体系、章节、原术语与规则 |
| --- | --- |
| [赵凤珠《新高中音乐 2011–2012 粤剧笔记》](Syntax/EastAsia/Sources.md) | 崑劇乙、粵劇戌的工尺与简谱对照。「乙」分属上、下方七级，「凡」「反」按各自表读简谱 4。 |
| [吴新雷《牡丹亭》崑曲工尺譜全印本的探究，年代待核](Syntax/EastAsia/Sources.md) | 第 115–116 页，【皂罗袍】「原来」：冯起凤《吟香堂牡丹亭曲谱》与叶堂《纳书楹牡丹亭全谱》的「工工」「合四」两读；兼收「四」与「士」。 |
| [《御定曲谱》文渊阁本](Services/Corpus/audit/world/README.md)，2020-03-31 转录 | 卷五[目录 `010-2b`](https://github.com/kanripo/KR4j0089/blob/cce89c9a1c789e2ff6f07b0f3a850731013fe12d/KR4j0089_010.txt#L64)、[正文 `011-16b`](https://github.com/kanripo/KR4j0089/blob/cce89c9a1c789e2ff6f07b0f3a850731013fe12d/KR4j0089_011.txt#L436-L441)，陈大声《皁羅袍》起句「翠被今宵寒重」。同名曲牌的文本对照，未赋上述谱字。 |

- [Practice](Syntax/EastAsia/Practice.lean) 的 `Gongche.table_shift`：任意整数音高表 A、B，任意字串与整数 t，整串相差 t 推出各用字 `B(x)−A(x)=t`；逐字恒差也足以整移。`unique_shift` 由非空串的首字定 t；`empty_shift` 中每个 t 均可。
- [Gongche](Syntax/EastAsia/Gongche.lean) 的 `shift_iff` 要求两次译读都成功。`shared_shift`、`uniform_iff` 对非空共译串、同定「上」：可整移只可能全乙或无乙；两种分别以 −12、0 实现，混用失败。`shared_readings` 给音级类一致；`regional_readings` 给音区差和缺字；`zaoluopao` 比较「上」同设 D4 的两版。
- `candidate_iff`：候选音存在恰须有相应异体和表内读音。`independent`：给定移量时，全列可逐位选读当且仅当每位有该音差的候选对。`variants` 的「四、士」同音，「一、乙」为借读测试；`inconsistent_loan` 的两处分别需 0、1，逐位可选却无同一个读音。指法候选见 40.2。

<a id="source-40-2"></a>

### 40.2 减字谱、正徽与指法路径

| [来源与版本](Syntax/EastAsia/Sources.md) | 琴学对象、章节与采用规则 |
| --- | --- |
| 戴群锋、林清海、连嘉俊《古琴減字譜的輸入與呈現》，年代待核 | §2-5、§2-6 及图七，按《梅庵琴谱》分散、按、泛和单声八法，图例大指九徽勾二弦。香港记忆《弹奏技巧》条目以朝演奏者为向内。 |
| 慈济科技大学古琴介绍、戴念祖《琴律的物理试析暨论琴徽的起源》，年代待核 | 前者列自岳山起十三徽分数，后者讨论空弦分音节点及 C D F G A c d 定弦。 |
| Tuning the Chinese Guqin，年代待核 | 末节纯四五度正调表，第一弦为 1。 |
| [Huang 等，GQ39，ISMIR 2020，数据 `f5370f7`](Services/Corpus/audit/world/README.md) | README 行 23–32 与原工作簿。《憶故人》第七段有两种调式标注；《玉樓春曉》演奏簿第六段对谱面第三、四段。1960–1990 年录音的标注与理想弦分列。 |

- [Qin](Syntax/EastAsia/Qin.lean) 的 `readSign` 接收已拆分指法，`sound_retune` 处理逐弦变调。库内取正弦频，正徽按音按有效弦长倒数，泛音用既约分数分母的最低分音。`mirror_harmonic` 对任意同弦镜像正徽给泛音相等；[Practice](Syntax/EastAsia/Practice.lean) 的 `Qin.pressed` 给按音相等推出零基下标 6，反向七徽自镜像。
- 任意调弦、频率比与候选表，`position_iff` 将筛中与候选且同音等同；`unison_iff` 要求能找出两个位置不同的同音候选。位置区分弦、散按泛及徽号，单换指不计。`fingerings_iff`：任意转接谓词、可空前态、逐音候选与路径，枚举命中推出逐音合法；反向按路径逐项取候选。`possible_iff` 在同弦同指连续按滑规则下判定路线存在。
- `two_positions`：正调二弦九徽按音与五弦散音同为 27/16，允许重新发音时能接同一泛音。`disconnected`：只许按滑则不能接散音。

<a id="source-40-3"></a>

### 40.3 联套、配字、板眼与转板

| [谱本、版本与年代](Syntax/EastAsia/Sources.md) | 曲种、谱段与原规则 |
| --- | --- |
| 《粟廬曲譜·牡丹亭·遊園》小工调，版年待核 | 昆曲，一折【遶地遊】【步步嬌】【醉扶歸】【皂羅袍】【好姐姐】【尾聲】，首音五、六、合、合、六、六。`openings` 节取各支开头，略去节奏及指示符号。 |
| 央视戏曲频道《西皮慢板》《二黄原板》，网页条目，年代待核 | 京剧，取慢板中眼起板落、原板眼起板落的西皮常格；二黄原板板起板落，区分老生和旦角上下句落音。 |
| 春醪《梅訊（六）》，《申报》「劇談」1920 年，月日待核，[转录 `1479314`](https://github.com/moss-on-stone/shenbao-txt/blob/14793149029cbfe1058ec86800794dd61e34e406/txt/1920-103-4916940.txt#L435-L440) | 《嫦娥奔月·採花》转录页 14 行 440，西皮慢板「携籃獨出採奇花」接西皮原板「捲長袖把花鐮輕輕舉起」。取唱词、先后和板式。 |

- [Opera](Syntax/EastAsia/Opera.lean) 与 [Editions](Syntax/EastAsia/Editions.lean)：任意模板、参照音、套曲与译音，`verified_iff` 将通过分解为曲序首字相符、非空和逐字译读成功；三项合取即充分。`variation_cues` 改续字保留曲序首字，`witnesses` 追加非法字仍合曲序但译读失败。`dan_subset` 给二黄所选旦角条件蕴含老生条件，`banshi_examples` 给反向失败例。
- 东亚增补 [Transmission](Syntax/EastAsia/Transmission.lean) 的 `Opera.underlay` 要求曲名、逐句唱词一致、句及每字配谱非空且连读回原谱。`two_syllables` 在单句二字、给定曲名和字序下等价于两组各非空、拼回原谱。`robe_grouping` 中「合／四上」「合四／上」均可，第二组空则失败。
- `stretch_xipi` 为二倍特例。[Practice](Syntax/EastAsia/Practice.lean) 的 `phase`、`bars` 对任意正整数 k 同乘周期、时刻、起相、句界及目标相位；由乘法保余数和正因子消去，原判据与扩大后判据互推。`collapse` 排除 k=0。东亚增补 `sings_expand`、`turn_expand` 还保持逐字严格时序、首末字对准句界、逐字相位、两句周期间的不同及间隔同比变化，反向亦成立。
- 东亚增补 `xipi_gap`：任意自然间隔 g，慢板落在 4 的倍数、原板起在奇数，故存在衔接则 g 为奇数；反向取 `[2,4]` 与 `[4+g,5+g]`。`caHua_iff` 另设两句逐字拍点 2 至 8 和 9 至 18，合格恰须 g=1。`caHua_displaced` 保留原句界把「捲」移到 10，任何 g 都失败。
- `strip_embellish` 对任意原字及其后标记的添字列恢复原字；`unmarked_loss` 中「上」添「尺」与原「上尺」同形。`cut_restore` 对任意 n 和原串 x，删前 n 字后补 y 恢复原串当且仅当 `y=x.take n`；`cut_loss` 给删首字的非单射性。

<a id="source-40-4"></a>

### 40.4 南音润腔与丝竹支声

| [作品或条目、年代](Syntax/EastAsia/Sources.md) | 传统、章节与原规则 |
| --- | --- |
| [赵娇《多版本民歌〈茉莉花〉的艺术特色分析》](https://doi.org/10.3969/j.issn.1810-2980.2022.12.009)，《黄河之声》2022 年，期页待核 | 江苏版本，D 为宫，A 为徵，以级进为主。 |
| 福建南音网《南音乐理》，年代待核 | 倚音条目分前后，取本音上方大二度的前倚音。 |
| [徐英辉《广东音乐及江南丝竹》](Syntax/EastAsia/Sources.md)，年代待核；[沈凤泉《江南丝竹传统乐曲旋律音——主干音、支干音》](https://openalex.org/W1015828409)，《中小学音乐教育》2014 年第 11 期，45–48 页 | 前者讨论加花与支声复调，后者摘要区分主干音、支干音和间花音。逐组骨干位置及同步精度由库内另给。 |

- [Melody](Syntax/EastAsia/Melody.lean) 的 `stepwiseZhi` 取五声相邻进行严格过半，`cadence_rotate` 处理同移。`upperGrace_exact` 检查分时正且短于原时值。[Practice](Syntax/EastAsia/Practice.lean) 的 `Melody.phrase` 对任意各组 `0<d<D` 的整句，将 `reduce_grace` 逐项应用，恢复音高与时值并保证两音可响。`unmarked` 固定每两音一组，恢复等式仅需自然数 `d<D`。
- 允许单音独立时，`unique_iff`：若骨干唯一则无相邻正时值下行大二度，否则可合并或保留；反向无此对只剩逐音保留。`optional_pair` 用 `(62,1),(60,3)` 对照合成 `(60,4)`。
- 严格 `heterophony` 要求骨干、偏移和时值对应，`synchronized` 推出同长；`displaced` 两支同为 `(60,4),(62,4)`，总长 8，第一本音分别延后 1、2。骨干和总长相同不推出逐音同步。

<a id="source-40-5"></a>

### 40.5 侗族大歌的声部与时间线

| 文献、版本与年代 | 传统、章节与原规则 |
| --- | --- |
| [Catherine Ingram（2007）](https://openalex.org/W2133143069)，Context: A Journal of Music Research 第 32 期，85–104 页，[脚注 11 后](https://cpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/6/184/files/2016/09/32_Ingram-2f39awp.pdf) | 侗族大歌常见双声部及持续低声部。 |
| [从江国家名录 Ⅱ-28 的公开转录，第二批 2008](Syntax/EastAsia/Sources.md) | 高、低声部称「雄音」「雌音」，句、段为「角」「省」。 |
| [王婷等《侗歌经验对侗族中学生执行功能的影响》，ChinaXiv 201905.00061v1](Syntax/EastAsia/Sources.md) | 引言「众低独高」。另据贵州省 2025 年中考理综物理第 3 题题干转录，低部多人，高部一至三人轮换领唱。 |

- [Practice](Syntax/EastAsia/Practice.lean) 的 `Dong.feasible`：对任意整数相邻起点差 u、v、w 和众和、低部长度 d、s，若三起点闭合且低部覆盖整段众和，必有 `u+v+w=0, v≤0, d≤v+s`；反向取 `0,u,u+v`。`short_bass` 中差为 `2,−1,−1` 且两长均为 4，低部提前一拍但结束过早。
- 东亚增补 [Transmission](Syntax/EastAsia/Transmission.lean) 的 `Dong.score` 另取非空整数时窗列、非负相对起点、正时长、每次换领唱者、高低部各自无缝衔接，低部同音即连音。众和相对领唱延迟 `d≥0`，低部延迟 `z≥d`。此处逐窗低部覆盖高部；与上一条整段覆盖众和的约束分开。
- 高部相对领唱起点与时长为 u、a，低部相对低声部起点与时长为 v、b。`together_iff` 将各窗覆盖双向化为 `u+a−v−b≤z≤u−v` 并要求 `z≥d`。`start_le`、`relay_feasible`：时间线存在推出 `score` 且 d 和每个下界均不大于每个上界；反向取领唱起点 0、众和 d、低部为 d 和所有下界的最大值。
- `held_then_changed` 三窗低音 5、5、4，延迟恰为 `d=1,z=2`；`separate_pairs` 改低部为从 0、3、6 各长 3，前后两对分别可行，全列无解。时窗、音高、轮换频率及覆盖均为构造。

## 41 日本与韩国的谱字、调弦和段落

<a id="source-41-1"></a>

### 41.1 雅乐的渡物与反复

| [来源与版本](Syntax/EastAsia/Sources.md) | 传统、章节与原规则 |
| --- | --- |
| 日本艺术文化振兴会六调、律吕分类、渡物条目，年代待核 | 唐乐现行六调，吕类壹越调、双调、太食调，律类平调、黄钟调、盘涉调。同类间换调。 |
| [Kwok-wai Ng（2007），The modes of tōgaku from Tang-period China to modern Japan](https://hdl.handle.net/2123/8716)，悉尼大学学位论文卷一，页码待核 | 律、吕理论全半音序列分别 TSTTTST、TTSTTST；实奏可异。 |
| 日本艺术文化振兴会 Etenraku: Nokorigaku sanben，年代待核 | 《越天乐》三种律调。每遍 AABB，遍间 CC，每段八小节；A、B 止主音，C 止上方四度。 |

- [Gagaku](Syntax/EastAsia/Gagaku.lean) 与 [Versions](Syntax/EastAsia/Versions.lean)：`repeat_transfer` 对任意访问列、段表和固定源目标调给先展开后移与先移后展开相等。保留段界时，`per_visit` 从两输出相等消去每个已访问非空段的首音得位移相同；反向逐段同移。`silent_visit` 说明空段的位移不受限。
- [Editions](Syntax/EastAsia/Editions.lean) 的 `edition_unique`：任意源调、目标调、1 至 3 遍及源段列，存在唯一目标则源通过 `perform` 且目标属律类；反向逐段 `transfer` 构造，逐项核对得唯一。`transfer_phrases` 将平调 `[4,9,4]` 移到黄钟调 `[9,2,9]`；`[9,4,9]` 合调但未按指定移调。

<a id="source-41-2"></a>

### 41.2 尺八、三味线与都节

| [来源与版本](Syntax/EastAsia/Sources.md) | 学派、章节与原规则 |
| --- | --- |
| [Noguchi 等，Research on an information processing system for shakuhachi tablatures](https://doi.org/10.1002/scj.20553)，Systems and Computers in Japan 38(1)，2007 年，18–27 页，2006-12-28 在线发表 | 管音与谱字对照：都山流 RO、TSU、RE、CHI、HA、HI，竹保流 FU、HO、U、E、YA、I。对应自下开启 0 至 5 孔。 |
| [Ando、Ohyagi（1985），Measuring and calculating methods of shakuhachi input admittance](https://doi.org/10.1250/ast.6.89)，Journal of the Acoustical Society of Japan (E) 6(2) | 图 5 附近列 D、F、G、A、C、D；取一尺八寸管 D4，另记 meri、kari 修饰方向。 |
| [吉川英史（1958），An Introductory Guidance to the Research of the Shamisen](https://doi.org/10.11446/toyoongakukenkyu1936.1958.en52)，《東洋音楽研究》 | 第 61–62 页及 §VI 图 4，本调、二上、三下，依次升二、一、三弦各一全音；地歌按滑取同弦两按位。 |
| [Burnett，Analytical Approaches to World Music 1(2)](https://journal.iftawm.org/wp-content/uploads/2022/02/Burnett_AAWM_Vol_1_2.pdf)，卷期年 2011 据[同刊同期书目，Gómez-Marín 等（2015）第 672 页文献 32](https://doi.org/10.5281/zenodo.1416285)，本篇页码待核 | 小泉文夫的都节四度音列分析，取 E–F–A、B–C–E 两个同形组。 |

- [Shakuhachi](Syntax/EastAsia/Shakuhachi.lean) 与 [Editions](Syntax/EastAsia/Editions.lean)：`alignment_iff` 将两派任意两串全部位置通过与存在同一开孔数列逐表生成两串互推。`aligned_signs` 给错字和缺字例。两串都空可取空列。
- [Versions](Syntax/EastAsia/Versions.lean) 的 `Shakuhachi.different` 对任意共同孔序列、管基音、音区和整数音分修饰：轨迹不同恰须某位的 `100×(管基音半音数+八度项)+修饰` 不同；消去共同孔差，反向取该位置。`compensation` 以 −1200 音分抵消上八度。
- [Shamisen](Syntax/EastAsia/Shamisen.lean) 与 `Versions`：`retuned` 对任意同按位的第二弦，本调修饰 x 与二上调修饰 y 同高当且仅当 `x=y+200`。`nucleus_iff` 对任意整数核 p、q 和有限音列，只有 p 通过则全列相对 p 模十二入表且至少一音相对 q 出表；反向该音兼证非空。`nucleus`：核 0、7 对 `[0,1,5]` 分歧，对 `[0]` 同收，空列同拒。

<a id="source-41-3"></a>

### 41.3 玄琴的弦位、调式与井间谱

| [文献、版本与年代](Syntax/EastAsia/Sources.md) | 体系、章节与原规则 |
| --- | --- |
| Yi，Analysis of Geomungo Sanhyeong in Akhakgwebeom（2020），韩文摘要 | 《乐学轨范》玄琴俗乐七指。六指 팔팔조 以潢为宫，平调「潢汰仲林南」、界面调「潢浹仲林無」取省括号音的五声骨干。摘要末段列散弦，六指定弦黃为作者推定；四指 횡지 有同宫异定弦。 |
| [He Jeong Park（2019），玄琴古谱中《灵山会相》上灵山、中灵山的调式变迁](https://doi.org/10.29028/jngc.2019.39.177) | 按题名登记界面调后世变化的文献线索，具体谱例待核。 |
| [Han（2026），Umulsai](https://doi.org/10.48550/arXiv.2607.24230) 预印本摘要；[Moon（2009），The Interpretation of the Time-Value of Jeongganbo 井間譜 Revisited](https://doi.org/10.35983/sikm.2009.45.89) | 井间谱：Han 用格内位置及份额；Moon 比较一格一拍与依长鼓点、音的位置读时值两解。 |

- [Gugak](Syntax/EastAsia/Gugak.lean) 的 `degree_pitch`、`sixth_position` 按清黄钟为 0 比较两表。东亚增补 [Transmission](Syntax/EastAsia/Transmission.lean) 的 `Gugak` 按 무현、기괘청、대현、문현、괘상청、유현 排弦。`palpal` 散弦黃黃黃黃林林；`naksi` 和 `ujo` 同宫夷，分别为夷夷大夾夷夷、夷夷夷夷夾夾。`tuning_ambiguity`：同宫未定大弦，黃与潢异名同音级类。
- 东亚增补 `degree_iff`、`readDegree_iff`：任意谱表、任意品数 n、散弦或弦与 `Fin n` 品号、按音表、调式与指定级 i，读出 i 推出表项有音名且折算后等于该级的音级类；反向由正查再逆查恢复 i。`palpal_names`、`palpal_reading` 中游弦散音林均为第四级；若某按位读汰，平调为第二级，界面调骨干无解。六指是谱表名，按位表另给。
- [Versions](Syntax/EastAsia/Versions.lean) 的 `merge_grid` 对任意有理起点和相邻时值给起音列等式；`internal_attack` 在两项都正时给内点严格介于两端且合并后消失。东亚增补 `merge_cell` 对任意正有理、总和为 1 的格内列及任意非空连续组，合并后仍为一格。新起音必为原起音且不在该组第二音起的组内起音中；反向所有这样的原起音均保留。`split_beat` 的 `1/4,1/6,1/3,1/4` 合并中两项只失 `5/12`，`[0,1]` 非法。
- `order_iff` 对任意两字互换，音名多重集相同；定序读数相同当且仅当两字相同。`layout_erased` 的黃太、太黃在 0、1/2 起音，忘序后相同。

<a id="source-41-4"></a>

### 41.4 伽倻琴散调的长短与分段

| [来源与版本](Syntax/EastAsia/Sources.md) | 学派、章节与原规则 |
| --- | --- |
| [Bo-hyung Lee（2006）的中中莫里与晋阳比较](https://doi.org/10.35983/sikm.2006.39.189)、[In-Suk Kim（2021）的中莫里研究](https://doi.org/10.33452/amri.2021.49.11)，页码待核 | 前者区分晋阳鼓型四刻与旋律分句，一刻六拍。后者取中莫里十二拍、中中莫里四拍三分。 |
| [Jin Sung Choi（2020），A Study on Choi, Oksam Style Gayaguem Sanjo](https://doi.org/10.46247/nf.41.6)，《남도민속연구》第 41 期，摘要 | 崔玉三流，이재숙、성애순 七段，지갑성 八段。늦은자진모리 分作 굿거리 与 자진굿거리；1971 年录音的一种分法为第 1–91、92–154 周期。 |
| [Gugak Acoustic Descriptor Corpus 1.1.0](https://doi.org/10.5281/zenodo.23156135)，Zenodo 著录 2026-05-02，[散调片段核查](Services/Corpus/audit/world/README.md) | 元数据表和声学特征表，保留推断长短标签；与崔玉三流的具体演奏尚待对齐。 |

- [Sanjo](Syntax/EastAsia/Sanjo.lean) 的 `fits` 按组长和正时值检验，`same_outline` 将认可的七段、八段展开为同一八段。`choi_oksam_examples` 比较分界。两快段均四拍三分，节拍分组无法单独判名。
- [Editions](Syntax/EastAsia/Editions.lean) 的 `origins_iff` 对任意段表：段号与段名配对出现恰须该号有原段且展开含该名；`origins_expand` 擦号保序，`compare_outlines` 给七段版下标 4 对八段版 4、5。
- [Versions](Syntax/EastAsia/Versions.lean) 的 `Sanjo.Setting.constraints` 从已通过的六个有拍段逐段取得长短相符、正时值、等周期长、可逆查及末音为宫。`converted` 保音级换调再还原，`cycle_data` 保逐音时值，`timing` 取额外反复 r 次，总长为原长的 r+1 倍。首尾段另给。
- 对任意两套独立方案，两份段表均经 `recognized` 认可时，`Program.atNote_eq`、`Program.equal_sound_iff`：擦号后相同推出两方案统一按 `eight` 逐位比较时每个自然下标的音高与时值相同或同时越界；反向由逐位相同恢复全列。`Program.split_trace` 在快段第一音给同一方案同声异段号；较简单的整段移调模型见 `performance_iff`、`lost_boundary`。

## 42 南亚的音级、拉格、装饰与回归

<a id="source-42-1"></a>

### 42.1 śruti、svara、grāma 与音准表

| [著作、版本与年代](Math/Global/Sources.md) | 体系、章节与原规则 |
| --- | --- |
| [《舞论》Haresh Bakshi 转写、校订本 `d9eb44f`](https://github.com/lalitaalaalitah/sanskrit-documents-dump/blob/d9eb44f9a48d2c40aa994479e00689d5b7476c07/sanskritdocuments.org/doc_z_misc_major_works/natya28.html#L525-L557)，文本更新 2006-12-10，网页更新 2020-06-10 | 第 28 章第 21 颂列七 svara；22–23 颂分音间关系和 grāma；24 颂从 Sa 向上计 śruti 为 3、2、4、4、3、2、4；25–26 颂把 Ni 至 Sa 的四份置首。 |
| Nānyadeva《Bharatabhāṣyam》Part I，Desāī 编，1961，转录 `ddad637` | 后世注本 14.36 列三类 grāma；14.60–62 将 Pa 所辖一份移至 Dha。 |
| Komaragiri（2010）第 8 页 | 现代音准表 Modern Values 列。表的八度端点与古籍份数分开处理。 |

- [Indian](Math/Global/Indian.lean) 的 `ratio`、`shruti_grid` 以低 1 替上方 2，共 22 个位置。[Raga](Syntax/Global/Raga.lean) 的 `frequency` 再保留上方 2。[Grama](Syntax/Global/Grama.lean) 的 `Raga.grama_counts` 核两种起算及两套累计数，均止于 22。`pa_change` 接入所选现代比值：对八个位置，频率相同恰须下标异于 4；Pa 由位置 13 的 3/2 转为位置 12 的 64/45。前两步的 256/243 与 81/80 给非等距例。
- `index_order`：任意两张严格递增的 23 位有理数表，各自比较大小均化为下标比较。`intervals` 另只需两表处处正：若所有位置对的频率比相等，取第零位的正比值即可把一表变成另一表；反向消去任意共同的正倍数。计数不指定各份频率比。
- `glide_endpoints` 对任意两位置取对数频率线性插值，实参数上连续且正，0、1 处回到两端。`glide_increasing` 在末频较高时给严格递增。`pa_slide` 取 64/45 至 3/2。插值方式为库内选取。

<a id="source-42-2"></a>

### 42.2 拉格的方向、特征句与停驻

[Bhimpalasi 条目](Math/Global/Sources.md)（北印度，网页年代待核）取上行 Sa g ma Pa n Sa，下行 Sa n Dha Pa ma g Re Sa，ma 为 vadi、Sa 为 samvadi，特征句 pakad 取 gmPnDP。上行略 Re、Dha，n→D 属下行。音级位置另取 42.1 的演示值，条目的范围限这两列及特征片段。

- [Raga](Syntax/Global/Raga.lean) 的 `RuleSet` 要求上、下行各严格单向、在 0 与 22 间相接，两个中心不同且各在指定表中，特征句至少两音。`path_sound`：`accepts` 通过则每个相邻对来自某一方向。反向还需两中心和连续特征句。`bhimpalasi_phrase` 中直上八度失败，`legal` 接受 `[6,4,0]`，拒绝 `[0,4,6]`。前者缺 vadi 9 和完整特征句，按定义 `accepts` 也拒绝。
- `route_iff` 对任意规则、状态和有限输入给 `route` 成功与存在 `Walk` 两向对应。从 `initial` 起要求首音 0，末音 22、两中心及特征句均已出现。[Grama](Syntax/Global/Grama.lean) 的 `Raga.check_iff` 对任意语法、起态与有限输入，在枚举覆盖全部状态时从成功取得通往终态的 `Route`，反向每一步的目标态都在枚举内。
- `run_iff` 对任意规则、禁边表、具体状态和有限输入，用 `advance` 逐步构造 `Route`，反向沿每个合法步还原成功。`directed` 初态容许两表中任一首音，允许在 vadi 重复，仍须排除禁边；记最近后缀与命中特征句的标志，结束须已命中且末音为 vadi。`turn` 取独立的 `exampleRule`，加入禁边 13→9 排除 `[7,13,9,7,7]`。
- `forget_iff`：忘向图相等推出任意音对在至少一个方向可行的真值相同；反向逐对相同给函数相等。`direction_loss` 两表音集、无向图相同，对 7→13 许可相反。

<a id="source-42-3"></a>

### 42.3 卡纳提克母表、派生与 gamaka

| [文献、版本与年代](Math/Global/Sources.md) | 体系、章节与原规则 |
| --- | --- |
| [Yusuke Imai，General Theory of Music by Icosahedron 3: Musical invariant and Melakarta raga](https://doi.org/10.48550/arXiv.2109.12475)，2021-09-26 作者稿 | §1 的 mēḷakarta 分组，固定 C、G，F 和 F♯ 二选一，另两个四音区各选二。 |
| Koduri 等（2014） | §1.1 图 1 邻段，十六个 svara 音名对应十二位置，相同 svara 仍可因 gamaka 区分 rāga。 |

- [Carnatic](Math/Global/Carnatic.lean) 的 `exhaustive`：任意自然数 r、g、a、d、n，母表 `[0,r,g,a,7,d,n]` 必有 `1≤r<g≤4, a∈{5,6}, 8≤d<n≤11`；反向按两对下标和中项构造。`distinct` 给升序音列的单射，`count` 给参数及像各 72。`fibers` 逐位置计音名原像：2、3、9、10 各二，余各一。
- `mothers_iff` 对每个母表及两列，候选命中恰有 `Daughter` 实现原列；条件为上行始 Sa、下行终 Sa、全部借自母表，保留次序重复，未加特定流派禁行。`omission`、`missing_ma`：`[0,7]` 与 `[7,0]` 适合所有母表；上行空列失败，加入 5 排除取 6 的表。
- `skeleton` 把任意采样集 S 上正连续频率轨迹相等定义为等价关系。`adorn_iff` 对任意连续实偏移 u：乘 `exp(u)` 后骨干不变，消去正频率得 u 在 S 上为零；反向逐点代入。`adorn_twice` 给复合偏移相加，`interior` 用 `u(t)=t(1−t)` 保两端而升高中点。

<a id="source-42-4"></a>

### 42.4 北印度 tihāī 和南印度 tāḷa

| [文献、版本与年代](Math/Global/Sources.md) | 体系、章节与原规则 |
| --- | --- |
| Clarke（2017） | §7.2，北印度三叠句末次结束通常落 sam。 |
| Kuriakose 等（2015） | §I，南印度 mrudangam 击、mātra 与 tāla 周期的层级。 |

- [Indian](Math/Global/Indian.lean)：另设从 sam 起且末击计一。`repeated_return` 对 `N>0`、自然数 r、G，存在正整数 L 满足 `rL+(r−1)G≡1 (mod N)`，则 `gcd(r,N)` 整除整数 `1−(r−1)G`；反向由 Bézout 等式得解，取余后加 N 得正解。Lean 中 `r−1` 先作自然数减法；计划取 `r>0`。`fixed_gap_mod` 令 r=3。
- `NextSam` 另要求 `3L+2G=N+1`。`fixed_gap` 给正解存在恰须 `2G+3≤N+1` 且差 `N+1−2G` 被 3 整除。`tihai_mod` 从下一次推出某次；`not_every_gap` 的 `N=16,L=11,G=0` 只满足后者，`N=12,G=0` 连同余也无解。`tihai_examples` 取十六拍和十拍、间隔 1、句长分别 5 与 3。
- [Carnatic](Math/Global/Carnatic.lean) 的 `Grouping` 输入非空分组，每组长度与细分数皆正，`size_pos` 给乘积和 P 为正。`lands_iff`：任意自然起点 a、偏移 d、目标 b，击中目标相位与 `P∣b−(a+d)` 在整数中互推；`reaches` 给每对起点目标一个 `d<P`。`uniform`、`return_iff` 给统一细分特例。`last_attack` 的 `[4,2,2]` 每单位四格，32 可回归而 31 不可；`offset_example` 改为 4、3、4 细分，从 2 加 28 回零，加 29 到 1。d 独立指定。

## 43 西亚旋法与中亚套曲

跨版本的同名只能定位到该名称所指的层次。比较两个选段的转接还需逐曲的身份、次序和计量单位。43.4 将这些条件分别列出。

<a id="source-43-1"></a>

### 43.1 阿拉伯 jins 与 sayr

[Alsiadi 的 53 等分升序近似](Math/Global/Sources.md)（阿拉伯 maqām，网页年代待核）取 Rast、Bayati、Hijaz 三组格距 `9,7,6`、`6,7,9`、`5,13,4`，五音 Rast 再加 9。[Maqam](Math/Global/Maqam.lean) 的 24 格音表独立给定。中心、连接位置、有向边和终点均为模型输入。

- [RoutesWest](Syntax/Traditions/RoutesWest.lean) 的 `Segment` 要求中心及各枢纽位在本 jins；`pivot_notes` 从两段都许可推出枢纽音在两表中。[Sayr](Syntax/Global/Sayr.lean) 的 `shared_pivot` 对合法非空路径的首步给共音必要性。`pivot_limits`：24 格中 0、2 节点共有 10，却无直接许可边；经 14 到 1 可行，若要求同一步止于 2 则失败。
- `preserves`：固定同一组节点、任意标号映射 f 与目标关系 L，对所有起点、终点、有限路径单向保持，恰须对每个有向节点对及音 p 从 `link i j p` 推出 `L i j (f p)`。`transport` 将路径和单步两处都改为双向。必要性取单步路径，充分性按路径长度归纳，空路检查终点。
- `ratio_preserves` 对任意正有理数换标取合法边的像，正向总成立。`ratio_exact` 反向成立恰须每条边在同一比值的所有原像上一律许可或拒绝。`fifth_paths` 另指定 24 格的 14 与 53 格的 31 同标 3/2，分别在各自图上得首步。`false_pivot` 若前图的 7 与 14 同标，像图误收 7 对应的一步。

<a id="source-43-2"></a>

### 43.2 土耳其 Rast 的 seyir 与 usul

| [著作或条目、版本](Syntax/Traditions/Sources.md) | 体系、章节与原规则 |
| --- | --- |
| İsmail Hakkı Özkan，[RAST](https://islamansiklopedisi.org.tr/rast)，TDV İslâm Ansiklopedisi 第 34 卷，2007 年，461–462 页，卷页据 [Yüzlüer（2024）书目](https://doi.org/10.32704/erdem.2024.87.231) | 土耳其 makam 的上行倾向、Nevâ 半终止、下行改用 Acem 的变体。 |
| Modeling and Measuring of the Oriental Musical Scale；World Scales Atlas，Rast 条目，年代待核 | 前者区分理论音程和实测；后者给 Rast、Bûselik 四音列格距。库内用 53 格近似。 |
| Özkan，[SOFYAN](https://islamansiklopedisi.org.tr/sofyan)，同百科第 37 卷，2009 年，卷年据 [Genç（2024）书目](https://openalex.org/W7132775783)；[Türk Mûsıkîsi Usûlleri，Sofyan](https://turkmuzigiusulleri.com/usul/sofyan.html)，网页年代待核 | 前者给四拍三击与力度次序；后者的 4/4 基本型 Düm、Tek、Kâ 依次 2、1、1 拍。 |

- [Turkish](Syntax/Traditions/Turkish.lean) 的 `rast_pitches` 取下五音列 `9,8,5,9`，上四音列 `9,8,5`，下行可换 `9,4,9`。库内限两升一降、段内严格单向。`neva_junction`、`opening_separation`：任意合格三段在 31 接续，首段必经 17；同主音的阿拉伯 `rast53` 含 16 而无 17。`mapped_opening` 给映入该表必须改动 17 的必要条件。
- [RoutesWest](Syntax/Traditions/RoutesWest.lean) 的 `common`、`coverage` 从两支表的像皆入目标表推出合格旋律的音级归属。`collision`：将 44 改为 40 会合并同支两音。`retune_tables`、`common_path` 给充分构造：相对整数格位 17 改 16，44 与 48 各改 47，保留八度 53；两支分别严格保序，得到 0→31→53→0、必经 16、47、47。两支合看时 44 与 48 同像。
- `durations` 对任意旋律逐音保时值及计时判定，`keep_usul` 对任意鼓键、周期数和鼓列保持伴奏判定。`synchronized` 从伴奏合格推出时长同步。鼓型和旋律的音级分别检验。

<a id="source-43-3"></a>

### 43.3 波斯 dastgāh、radif、guše 与 forud

| [来源与版本](Syntax/Traditions/Sources.md) | 波斯旋法、章节与原规则 |
| --- | --- |
| Jean During，[DASTGĀH](https://doi.org/10.1163/2330-4804_eiro_com_8142)、[FORŪD (1)](https://doi.org/10.1163/2330-4804_eiro_com_1679)，Encyclopaedia Iranica Online，Brill 网络版 2020-11-09 | 两条分别给主调式、曲调单元次序和返回起始调式的收束。 |
| Bruno Nettl，[ČAHĀRGĀH](https://doi.org/10.1163/2330-4804_eiro_com_7258)，同百科 Brill 网络版 2020-11-09 | 第二、第六级各降四分之一音，动机级数 `6,5,6,5,6,5,6,1,6,1`；1960 至 1970 年代录音常见 Darāmad、Zābol 次序，后续可变。 |
| 波斯文《چهارگاه》条目，版次与年代待核 | 各曲调中心部分列 Zābol 第三级、Moḵālef 第六级。 |

- [Persian](Syntax/Traditions/Persian.lean) 每八度 24 格，选 `Darāmad,Zābol,Moḵālef` 及独立收束，输入已分句。`opening_location` 从匹配成功取得连续动机位置，忽略八度。[Modal](Syntax/Traditions/Modal.lean) 的 `focus` 另取指定音区累计时值严格胜过每一其他音，`different_centres` 排除同句同时以 8、17 为此种中心。
- `path_shift`、[RoutesWest](Syntax/Traditions/RoutesWest.lean) 的 `forud_shift` 对任意整数主音、移量、段列与收束，主音及音高同移、逐音时值不变时新旧判定相等。`discriminate` 固定前段合规，两个路径判定不同当且仅当收束判定不同。`forud_iff` 已知合调、正时值、至少两音、终止于主音时，通过即严格下降，反向严格下降补足最后约束。
- `order_matters`：等时 `8,3,0` 与 `3,8,0` 同音集同末音，仅前者通过；`path_counterexamples` 另对照换段、越出音表及未归主音。

<a id="source-43-4"></a>

### 43.4 Shashmaqom 与维吾尔十二木卡姆

| 文献、版本与年代 | 传统、章节与原规则 |
| --- | --- |
| [UNESCO，Shashmaqom music，00089](https://ich.unesco.org/en/RL/shashmaqom-music-00089)，2003 年宣布，2008 年列入代表作名录 | 器乐引子及 nasr 的两组歌曲。 |
| [Arabov（2024）第 201–203 页](Syntax/Traditions/Sources.md) | Mushkilot 与 Nasr，器乐起 Tasnif；传统 Iroq 缺 Gardun，作者另有补入版本。Muxammas、Saqil 的 do(y)ra usul 分别占 16、24 个 2/4 小节。一次或多次 xona 后回 bozguy，所列两式中二者等长。 |
| [新疆维吾尔木卡姆艺术（十二木卡姆）](https://www.ihchina.cn/project_details/12595.html)，Ⅱ-70，[第一批国家级名录（2006 年）](https://github.com/jialewang17/international-agent/blob/ab9a3354254e7cfdc1a832fe85e4ca43806417b9/obsidian-vault/10%20国家级名录/传统音乐/第一批（2006）/国家名录·新疆维吾尔木卡姆艺术（十二木卡姆）.md#L16-L23) | 穹乃额曼、达斯坦、麦西热甫，整套 20–30 首。 |
| [Yimamu 与 Aimaiti（2018）第 577–578 页](https://doi.org/10.2991/icelaic-18.2018.122) | 序唱后可接三段之一，快速麦西热甫与慢速自由收束分列。穹乃额曼、达斯坦、麦西热甫分别列 10–15、3–10、1–3；间奏计数区分两种读法。 |

- [RoutesWest](Syntax/Traditions/RoutesWest.lean) 的 `ordered` 对任意标题和曲长列保留段首标记，读回全部标题等于原序。`final_section` 保末段标题，`final_piece`：展开末项为末段曲长 t 恰须末段原列以 t 结束。`cycle_limits` 给空末段只剩标题的反例。
- `shashForm`、`muqamForm` 分别给三段顺序，另要求每段非空、每曲正长且为指定正周期的整倍，木卡姆另限总曲数。`Suite.finish` 从合格推出标题次序及存在合规末曲。`suite_counts`：任意正周期下三段各一曲只通过前一模型。`muqam_length` 将前两段各一曲、末段 k+1 曲且各长一周期的木卡姆合格条件双向化为 `17≤k≤27`。
- `return_group` 取额外重复数 e 和等长小节数 b，末段 bozguy，总长 `(e+2)b`。`cycle_transfer` 对任意正 n、m，若所有满足 n 整周期的片段也满足 m，取单段 `[n]` 得 `m∣n`；反向由整除传递。`mushkilot` 同时满足 16、24 恰须满足 48，单独 16、24 不能互换。库内终止指最后一曲及其长度，实际终止音另需谱本。

- [Muqam2018](Syntax/Traditions/Muqam.lean) 的 `fast_entry` 判定快速入口为麦西热甫。`shash_entry` 对任意把首段映到器乐部的单射证明通过整套判据的入口只能为穹乃额曼；`selected_not_full` 取快速选段反例。`recover`、`section_order` 对任意段列删去收束标记恢复原展开。`ends_iff` 对末段麦西热甫给末曲为 t 且另标慢速自由收束的充要条件。`metered_return` 取计量回返作反例。
- `totals` 对独立整数区间给全部总数 14–28。间奏计入中段时，`joint_totals` 与整套单位一致才得 20–28。另计时 `extra_tracks` 给新增曲数的上下界。`full_comparison` 固定相同曲长与按段位对应的周期，在分段计数合规时，木卡姆模型恰比 Shashmaqom 模型多出总数至少 20 的要求；`full_separation` 取 10、3、1 曲。仅核[谱本目录与论文描述](Syntax/Traditions/Sources.md)，具体节奏型另需原谱。
- [MuqamMetre](Syntax/Traditions/MuqamMetre.lean) 按第 578 页左栏列 `4/2,4/3,4/4,8/3,8/5,8/6,8/7,8/9,4/5,4/6`，下标从 0 起。原文前三项 regular，后七项 complexed。分别假设前数或后数为拍数 c，另一个数为单位音符分母 d。全音符取 2520 格，`grid` 保证单位长 p=2520/d 无余数，小节长 w=cp 为正。任意格数，`candidates_iff` 给长为该值的全部编号。固定读法仅第 1、5 项异号等长，单位长相差一倍，`recover` 由小节长与单位长恢复编号。跨读法仅两个 `4/4` 等长。
- 同起点下 `transition` 以两个小节长的最小公倍数整除时刻判共同边界。`substitute`、`grouped` 对所有时值列分别以整除、等长刻画单向和双向整周期替换。若两个传统的全音符等长，`compatible_iff` 对 Muxammas、Saqil 的任意整周期时值列判定是否也满指定拍号的整小节。拍数在前时依次允许全部、`{0,1,2,5,8,9}`；拍数在后时依次允许 `{0,2}`、`{0,1,2,3,5,9}`。如 `8/5` 按前者长 4032 格，可整分 20160 格而不能整分 30240 格。`one_bar` 给所有反向替换的单小节反例。

- [整套展开](Syntax/Traditions/MuqamTransfer.lean) `accepted_iff`、`accepted_end` 还原唯一完整段列与末曲；`performed_iff` 另要求慢速自由收束。`transfer_iff` 对任意正周期和段名映射给出由木卡姆到 Shashmaqom 保留曲长的普遍替换条件：按位改名且逐段目标周期整除来源周期。`probe_iff` 只检验一套 10、9、1 曲的例子即得同一条件。[模型假设与三类反例](PLAN4-Muqam-Check.md#整套展开与替换)。
- [İnayet（2007）§1.2.8、§1.3](PLAN4-Muqam-Check.md) 分别记 Uşşak 三首叙事歌、六支曲调，以及 Selike 经 Tekit 到达斯坦、每首歌后接一支 mergul。按[达斯坦](Syntax/Traditions/Dastan.lean)的 `parse_iff`，任意输入可识别为指定片段恰须完全按此前缀和配对次序展开且有 3–6 对。`ordered` 对任意对列分别保持两类顺序，`terminal` 以末对判末支过渡曲，`missing_tekit` 省接续曲时失败。这里 3–6 计歌曲，2018 年文献另计曲目与间奏。
- 共同计拍单位下每曲长度为正整数，`pair_boundaries` 用前缀总时长确定任一歌曲起拍，加该曲时长确定其过渡曲起拍。正整数 n 拍一小节，从小节首开始，`aligned_iff`、`pair_alignment` 给全部边界对齐恰须逐曲长被 n 整除。三对各一拍、三拍的总长能被二整除而内部错位。将两类标记对照 xona、bozguy，`return_iff` 给一次器乐回返能逐对读完恰须仅一段 xona。`same_count` 取三对与五段 xona 后接 bozguy，同为六项而次序不同。

- [两地同名的 Segah](PLAN4-Muqam-Names.md) 依 De Zorzi 第 233–235 页、Botirova 第 38–41 页分开处理。布哈拉选段的 [Segah](Syntax/Traditions/Segah.lean) `ordered`、`parse_iff`、`bridge_iff`、`finish_iff` 给十一项次序、第七首过渡和末曲时间；`first_barline` 只按首曲原转录检验第一处边界。若保留 Talqini、Nasri 的相邻歌曲角色，`incompatible` 排除嵌入任意达斯坦逐对展开，`equal_counts` 以六项同数异序作证。此比较取两套规则，喀什同名套曲只核到套曲名。

## 44 东南亚、非洲、美洲与大洋洲的合奏和歌唱

合奏中按共同时间格对齐，歌唱中按各自音节分组对齐。只留下所有起音的并集会丢失声部归属，展平逐音配词也会丢失分界。

<a id="source-44-1"></a>

### 44.1 巴厘互锁、爪哇调律和锣周期

| 文献、版本与年代 | 传统、章节与原规则 |
| --- | --- |
| [Gaining Insight into Cultural Geography through the Study of Musical Instruments（2010），6(1)，图 6](https://doi.org/10.21977/d96110016) | 巴厘乐曲 Capung Gantung 片段，骨干旋律 pokok 上方的 polos、sangsi 合成。逐格互斥及休止另设。 |
| [Ellis，On the Musical Scales of Various Nations（1885）](Math/Global/Sources.md) | DaMuSc `9a4589b` 的 `measured_scales.csv`，M0404 五音与 M0408 七音的相邻音分。两列各和为 1200，未给拉伸指数。 |
| [Heins（1970），Cueing the Gamelan in Javanese Wayang Performance，Indonesia 第 9 期，第 114 页注 22](https://doi.org/10.2307/3350625) | 所述爪哇皮影戏片段中一个 gong 对应四个 kenong。各段正整数长度由模型给定。 |
| [Ishida（2008）第 479 页](https://doi.org/10.1163/22134379-90003652)，篇名依 [2009 年勘误](https://doi.org/10.1163/22134379-90003645) | pélog 的两套 gendèr 或 gambang 用键。lima、nem 共一套，barang 用另一套。曲中可有经过音。 |

- [Gamelan](Math/Global/Gamelan.lean) 的 `Complementary` 逐格分配同一目标音，每格至多一部发声。`kotekan` 从任意布尔掩码生成互补分声；`complementary_iff` 反向以第一部是否发声造掩码。给定互补三列，`splits_iff`：生成该分声必在每个发声格取指定声部，反向满足这些格即够。`restChoices`、`split_count` 把原像与休止格的布尔选择配对，s 个休止格有 `2^s` 解；有一个休止即失唯一。
- `measured_steps`、`unequal_steps` 取上述两列，区分实测音分与等分。[Ensembles](Syntax/Traditions/Ensembles.lean) 的 `keys` 取 lima、nem 均为 `{1,2,3,5,6}`，barang 取 `{2,3,5,6,7}`。`shared_keys`：任意键集三表皆允恰须包含于 `{2,3,5,6}`。`pathet_observation` 表明仅凭键位无法区分前两表。`sounding_iff` 对任意严格递增七键表，由同音分推出同一键号，反向取该键。`tuned_example` 的 1098 音分属 barang 不属 nem，0 音分相反。
- `gong` 对任意四个自然段长及自然倍率给累计再扩拍与逐段扩拍再累计相等。任意边界集 E、自然数 i、`0≤r<k`，`gong_boundary` 从 `ik+r∈kE` 推出 `i∈E` 且 `r=0`；反向代入。因此段内新增细格与原边界分开。

- [JavaCycle](Syntax/Traditions/JavaCycle.lean) 的 `instrument` 对任意键号集合检验同一件乐器是否可奏，`common` 给三种 pathet 共有的四键，`indistinguishable` 说明只观察键位时 lima 与 nem 同判。任取四个正段长与正整数细分倍率 k，`skeleton` 证明骨干格恰是范围内 k 的倍数，`kenong_origin` 证明每个细分后的段界都在骨干层且有唯一原像，`extra` 给 k 大于一时的非骨干格。

<a id="source-44-2"></a>

### 44.2 钟型、领答和其他非洲分支

| [文献、版本与年代](Syntax/Traditions/Sources.md) | 传统、章节与原规则 |
| --- | --- |
| [Stevens（2004），Cross-cultural studies of musical pitch and time，433–438 页](https://doi.org/10.1250/ast.25.433) | §3.1 *Temporal Structures and Forms* 所列三个埃维群体和约鲁巴音乐的 `2212221` 时间线，取十二格内 0、2、4、5、7、9、11。 |
| [Poole，Comparing Timeline Rhythms in Pygmy and Bushmen Music，卷 12 第 3–4 期，172–193 页](https://doi.org/10.18061/emr.v12i3-4.5823)，OpenAlex 著录年 2018 | *A Generative Approach* 所列三对二交叉节奏 `222`。叠置同一钟型为库内练习。 |
| [Amakye-Boateng（2019），Music of the Tabom: An Emblem of Identity，第 95 号文](https://doi.org/10.3390/h8020095) | §10 *Singing in Agbe Performance* 所述加纳塔博姆人 Agbe 领唱、合唱。等长模仿和半周期延迟为库内练习条件。 |
| Fürniss（2006），第 177–182 页，图 5.3–5.6 | 中非 Aka，D、E、G、A、C 相对五音，十二拍。主声部 mòtángòlè 首词为第 1 拍，低声部 ngúé wà lémbò 从主部第 6 拍起算。变体 a 发声段在主部第 7–12 拍，七个主部变体均在末拍休止。 |
| [Conklin 与 Weisser §16.2 表 16.2](https://doi.org/10.1007/978-3-319-25931-4_16)；[Sinshaw 2020，SH-2019-594](https://doi.org/10.18535/ijsrm/v8i01.sh02) | bagana 的 tezeta 与 anchihoye 按最接近的平均律音记录，3、4 弦同指同音。krar 的 tizita 为 C、D、E、G、A、高八度 C。Bati、Ambassel 保留输入表。 |
| [Perman（2020）第 64–65 页图 3、4](https://doi.org/10.1515/sem-2018-0057)；[Peterman（2010）第 237、239、240 页](https://doi.org/10.31091/mudra.v25i3.1560) | 前者取 Shumba 的低音和根音序列。后者取 Luken Pasipamire 授曲版本，以领左首击为零，领左右手为 0134、135，跟左右手为 1245、024，hosho 主拍 H 为 14。 |

- [WestAfrica](Syntax/Traditions/WestAfrica.lean) 的 `bell_phase`、`three_over_two` 取主拍每三格、交叉拍每两格。[Ensembles](Syntax/Traditions/Ensembles.lean) 中 `WestAfrica.joint_bell` 调用 [30.1 的 joint_iff](Math/Meter/LayerFamily.lean)：任意整数相位 a、c，有共同击点当且仅当有一个候选钟击 b 的三层两两相容。`joint_bell_iff` 从共同点相减得 `3∣b−a`、`2∣b−c`；反向取时刻 b。`bell_phases` 原位只有 0；`shifted_bell` 的 5 适合 `(2,1)`，不适合 `(2,0)`。
- `WestAfrica.answer_origin` 在非空领句起音均在前六格、答句逐击延后六格、双方各占一周期时，把每个答句起音追溯到一个领句起音。`Ensembles.phase` 改观察为任意正周期 n 的起音集合 P：两次旋转相同恰须延迟差落在稳定子 H。`unique_answer` 对任意许可延迟集 D，延迟到答句的映射单射，恰须任意 a、b 属 D 且 `a−b∈H` 时 `a=b`；`unique_finite` 推出有限候选数保持。音高、时值、同格重数已略去。
- `swap_delay` 对反向应答给两延迟之和属于 H 的充要条件；`joint_phase` 对有序两声部给两共同移量之差属于两稳定子交集的充要条件。`aka_entry` 的低部零基格 1 至 6 正移 5 到 6 至 11，再移 5 不能返回，逆移量为 7。`aka` 对任意两整数音域，所有可归属的音都只能来自一部恰须两域不交；交集中任一点会有两个标签。
- `kinit_shift` 对每个输入的单射五音表与任意整数移量保持互异。`kinit_exchange`：同移后交换有序两音所得与未交换相同当且仅当级号相同。`shumba` 的六格 `{0,1,3,4}`、`{0,2,4}` 共同稳定相位只有 0；另例 `{0,3}` 移 1 得 `{1,4}`，交换后移 1 失败、移 2 成功。

- [VoiceCycles](Syntax/Traditions/VoiceCycles.lean) 的 `Timeline.coincidence` 对任一共同原点给出三层同击恰在整十二格。`Response.unique` 对任意许可移位向量族 D 和固定领句 P，证明每个可实现的带标签回答 q 恰有一个向量 f 属于 D 使 `sing P f = q`，当且仅当 D 中任意两向量的差逐分量属于 P 的稳定子时两向量相等；`attack` 给每击唯一来源，`ambiguous` 给不同移位同答句的反例。`Aka.labels` 在主声部首击、末休的条件下给交换判据：位移六格且主部恰占前六格。
- `Bagana.distinction` 对两表各自施加任意整数移量，原表第 3 指与第 2 指（零基下标 2、1）的音高差在 tezeta 为 2，anchihoye 为 1。`strings` 对任意单射指音表证明交换后有序音高对不变恰需同弦或互换 3、4 弦。`Shumba.bass` 取低音，跟奏可为一格或四格。`recover` 另取 Peterman 双手互锁，有一格与五格两解，固定 H 行后仅一格。按完整双手表比较，领奏转跟奏的唯一移量为 1，反向为 5。`right_phase` 检出前述六格练习与原谱的右手相位差。

<a id="source-44-3"></a>

### 44.3 美洲的循环词与排箫轮奏

| [文献、版本与年代](Syntax/Traditions/Sources.md) | 传统、谱型与采用范围 |
| --- | --- |
| [Toussaint，The Rhythm that Conquered the World](https://cgm.cs.mcgill.ca/~godfried/publications/Percussive-Notes-Web.pdf)，Percussive Notes，2011 年 11 月，52–59 页，见[作者自引文献 17](https://doi.org/10.4236/jcc.2016.415011)；[Clave Rhythm](https://makeaudio.app/clave-rhythm)，网页日期待核；[Bøhler（2021），twentieth-century music 18(2)，例 1](https://doi.org/10.1017/S1478572220000614) | son 从 0、3、6、10、12 起，rumba 把第三击推迟半拍；例 1 将 rumba 五击写作两个 4/4 小节，分 3–2、2–3 两种方向。库内取三击小节在先，每格八分音符。 |
| [Howard（2019），Performing Rhythms of the Brazilian Bateria，General Music Today 33(1)](https://doi.org/10.1177/1048371319867426)；[Viecili 与 Vieira（2023），21(46)](https://doi.org/10.5212/rif.v.21.i46.0005) | samba 的 surdo de primeira 主击第二拍，segunda 回答，条件允许时音高较高；terceira 在两者之间加花。库内只取双鼓交替。后一篇仅作社会史背景。 |
| [Demaine 等（2009），The distance geometry of music，Computational Geometry 42(5)，429–454 页](https://doi.org/10.1016/j.comgeo.2008.04.005)，另有[开放稿](https://arxiv.org/abs/0705.4085)；[Inayatullah（2016），Gigging on the World Stage，38(2)](https://doi.org/10.1590/S0102-8529.2016380200001) | bossa nova 循环间隔 `33334` 从第三击起读作 `33433`；后文分拇指低音和其余手指切分。取每拍低音配 0、3、6、10、13 的和弦。 |
| [Tully，Intro to Accompaniment – Rhythm](https://www.adamtully.com/single-post/2017/04/27/intro-to-accompaniment-rhythm)，网页署期待核；[Pérez 等（2023），Revista Arte y Creación 第 1 卷](https://doi.org/10.36436/30283388.462) | 探戈 marcato、síncopa 与突出一、三拍的 yumba 分列。只取 marcato en cuatro 的低音、和弦每拍齐奏。 |
| [Horniman 馆藏 M25-1990](https://www.horniman.ac.uk/object/M25-1990/)，说明页署期待核 | 安第斯排箫两器逐音交替。M25-1990 为藏品编号。美国国会图书馆原住民乐器目录只作定位。 |

- [Clave](Syntax/Traditions/Clave.lean) 与 [Accompaniment](Syntax/Traditions/Accompaniment.lean) 各取十六格。巴西两小节 2/4、探戈一小节 4/4 均按十六分音符计。[Ensembles](Syntax/Traditions/Ensembles.lean) 的 `fixed_origin` 对任意正周期两型，固定段首的零移匹配当且仅当原型相等。
- `latin` 同步旋转有序两层：son、rumba 各自稳定子 `{0}`，轨长各 16；samba 两鼓各 `{0,8}`，轨长 8；bossa nova 低音 `{0,4,8,12}`、切分 `{0}`，轨长 16；探戈两层各 `{0,4,8,12}`，轨长 4。`same_gaps` 的 `[3,3,4,2,4]`、`[3,4,3,2,4]` 同多重集，五种词旋转和十六种格旋转均不相配。
- `playable` 对任意两整数音域及有限旋律：有轮奏分配则首器必居两者之一，按音符下标奇偶逐项入相应音域；反向任一首器方案通过即得分配。`pipes_example` 取音域 `{1}`、`{2}` 与 `[1,2,1]`，只允许前者先奏。

<a id="source-44-4"></a>

### 44.4 Inuit katajjait 与 Māori waiata

| [文献、版本与年代](Syntax/Traditions/Sources.md) | 传统、章节与原规则 |
| --- | --- |
| [Bagemihl（1988），加拿大语言学杂志 33(1)，1–58 页](https://doi.org/10.1017/S0008413100012640)，摘要 | Inuit 声乐游戏 katajjait，单数 katajjaq。 |
| [Stévance（2015）第 5 段](https://doi.org/10.4000/itineraires.2765) 转引 Cavanagh（1976）第 44–45 页；[Velička（2024）第 9 页](https://doi.org/10.3389/fpsyg.2024.1285394) | 前者记吸气与呼气的模式，后者描述两人交替。严格逐格反转、等距及闭圈是库内假设。 |
| [Berthiaume-Zavada（1980）第 37 页 §3 第 2 段，Mauger（2010）第 92 页](Syntax/Traditions/Sources.md#呼吸与分节444) | 两声部动机常常错开，第二声部以很短的时间差复现动机，与吸呼交替相应。库内取一格半拍，分别按个人发声序号和共同时间格比较。 |
| Te Ara，Māori music（1966）第 4 页 | Māori 歌唱的吟诵音及上下辅助音。音节内容、分组与吟诵音作为输入。 |
| [Rangimarie 纪念册（1991）第 17 页、Sharples 讲稿（2006）、Sheehan（2017）第 210、215 页](PLAN4-Waiata.md) | 前两者记旧曲改配动作歌及旅游演出的唱词，后者释 rangi 为曲调，分列当代歌曲与传统吟唱。两例未标逐音节分组。 |
| [McLean（1982），The “Rule of Eight” and Text/Music Relationships in Traditional Maori Waiata](https://www.jstor.org/stable/30027844)，摘要 | 所选十五首 waiata 每半行八单位，短元音计一，长元音计二。未列逐音分节。 |
| [Williams（1957）第六版 Ī (ii)、Aute、Huatau](PLAN4-Waiata-Text.md) | 歌行或歌节末尾可有无特定义的 `i`，另有为歌辞顺畅而改词的例子。Kawa 的首音节延长限于 karakia 诵念。 |

- [Oral](Syntax/Traditions/Oral.lean) 的 `katajjait`：任意自然 n，每步反转的布尔呼吸序列在第 n 次回到初态必有 n 偶；反向按奇偶构造。`duet_iff` 另假设两人同序号同方向、起点 `2i,2i+d`、两人都闭圈，存在双序列恰须 n 偶且自然延迟 d=1，含 n=0。`duet_unique` 由首个方向定两列。`duet_examples` 中 `(4,1)` 可行，`(3,1),(4,0)` 失败。
- `waiata` 对任意整数吟诵音 s、t 和两列，减掉各自吟诵音后相等，当且仅当后列逐音移 `t−s`。`setting_iff` 对所有每音节非空的分节列，保留顺序和重复、允许换词，逐音节相对音列相同与逐音节对应同移互推。`setting_flat` 推出展平后同移。`setting_cuts_iff` 给出完整判据：逐音节相对音列相同，当且仅当展平后相对音列相同且每个对应音节的音符数相同。`resegmented` 中 `[0,1],[0]` 与 `[5],[6,5]` 展平同移 5，音符数列 `[2,1]` 与 `[1,2]` 不同。

- [Singing](Syntax/Traditions/Singing.lean) 的 `Katajjait.duo_iff` 给初相 a、b 与任意固定延迟 d 的可行条件：周期为偶数且第二人在第 d 格的方向等于 a。`half_beat` 取 d=1，要求初相相反。`Waiata.fits_iff` 对连续非空配音给出文本长度不超过音符数、空文本须配空列的双向条件。
- [WaiataMetre](Syntax/Traditions/WaiataMetre.lean) 的 `mem_patterns` 对任意计量值证明递推枚举的双向条件；`enumeration` 给八单位的 34 种无重复序列。库内另取一个元音一个非空音组，`unbounded` 证明音符数无上界。对元音数 m、k 的合格两行，`common` 证明给定相对旋律共用恰需音符数 N 至少为二者的最大值；`different_cuts` 证明存在两组长度列不同的连续配音，当且仅当 `N ≥ max(m,k) ∧ (m ≠ k ∨ N > m)`。`synthetic` 用四长元音、五个音符示例。

- [WaiataEnding](Syntax/Traditions/WaiataEnding.lean) 以音节为单位。对任意整数吟诵音及任意给定的前段配词，`same_suffix` 消去按相同音程移调的前段。`canEnd_iff` 证明保持相对旋律而在余段另加句末音节恰须余段音节数严格少于音符数。`last_iff` 限只拆末组，`finalSize_iff` 给原组 N 音时新音节占 k 音的全部条件 `0<k<N`。`example_ending` 用同一条三音旋律分离全句重配与只拆末组。

- [Davies，1855 年版第 327 页、另本转录第 241 页](PLAN4-Waiata.md#分行与演唱停顿) 区分书面分行和演唱者的停顿。[WaiataBreaks](Syntax/Traditions/WaiataBreaks.lean) 的 `split_iff` 将单节配音沿给定位置拆开。两节各自按指定内部边界分段，前后段分别取音节数的最大值 L、R。`shared_iff` 对任意 N 音旋律和吟诵音给出共用位置 `L ≤ k ∧ k + R ≤ N`；`unique_iff` 要求 `L + R = N`。`different_stops` 的三音例各节分别可唱却不能共用停顿。

- [Grey（1855）第 329 页第一例](PLAN4-Waiata.md#第一例的逐音配词)首两小节的末两音各配一个音节。[WaiataDavies](Syntax/Traditions/WaiataDavies.lean) 另设每音有正整数时值。对任意两列与参照音 s、t，`score_iff` 将逐音节保持相对旋律和时值等价于展平音列同移 t−s、逐音时值不变、逐音节音符数不变。`opening` 取原谱，`cut_matters`、`duration_matters` 分别改音节分界或末组内时值，构成两个反例。

<a id="source-44-5"></a>

### 44.5 其余四种分组解释

| [作品、版本与年代](Syntax/Traditions/Sources.md) | 传统、章节与原规则 | [Oral](Syntax/Traditions/Oral.lean) 的参数、方向与反例 |
| --- | --- | --- |
| [Phaksuchon 与 Rungrueang（2017），Yodaya: Thai Classical Music in Myanmar Culture，Manusya 20(2)，§4.2 第 67 页](https://doi.org/10.1163/26659077-02002003) | 缅甸 Yodaya 伴奏，第二张 Plengching / Plengcha 表。四栏各解为四等格，略大小写。零基位置：Chau Loung Pat 取 4、7、12、15；Sa Khun 取 1、3、6、9、11、14。 | `yodaya` 逐一验十六种移量：两鼓各自及并集只在 0、8 稳定，两栏平移可行，单栏 4 失败。 |
| Goldsworthy（2008）公开摘要 | 库克群岛 ʽimene tuki，多声赞美诗中的节奏性喉音。 | `tuki` 对同一周期的任意有限起音集 V、W、G：加 G 后并集不变推出 G 全含于 V、W 的并集；反向由包含恢复相等。`hidden` 取 `{0,2}`、`{1}`，新增 `{1,2}` 与两层均异却被并集遮盖。 |
| Turpin 与 Laughren（2013）§1 | 澳大利亚 Warlpiri yawulyu，每音节对应一个节奏音，韵律短语边界落在节奏单元边界。 | `yawulyu` 按序号配对等数音节与音符。`added_edges`：对任意计数和边界集，加入音步边界后通过恰须原判据通过且所有新增边界也落在节奏边界。`feet` 六音例中 `{3}` 可落在 `{2,3}`，加 1 后失败。 |
| Hofmann（1997）第 262 页；Goertzen（2001）第 74 页例 1 | 北美 powwow。前者述 honor beats 可标记多轮交接；后者讨论重音位置、加速和偏离鼓拍的起音。 | `honor` 另设等长正整数轮长 n，标记集 M 各项小于 n。对每个自然时刻重音与轮界一致，取轮内代表得 `M={0}`；反向按余数判定。`extra_mark` 四格轮取 `{0,1}`，1 是重音而非轮界。 |

## 正文未得或原谱未核

下表只登记既有材料明确限于摘要、目录、转录、二手引述或仍缺具体版本的部分。未核署期或版次的网页和表项限于所列片段。名录年份指公布或列入时间，百科网络版日期依 DOI 著录，纸本初刊另核。没有正文记录的其他章节未计入本次核对。

| 编号 | 已有材料 | 所缺正文、谱本或演奏资料 |
| --- | --- | --- |
| 39.1、39.4 | WYG 转录《後漢書》卷十一 6a、12a 的两写，《新唐書》卷二十二 1a 和《宋史》卷一百四十二 10b 的七商表；SBCK 转录《夢溪筆談》卷六 2a 的调数约束 | 各卷页影与电子转录的逐字校勘；蔡元定《燕樂》独立传本；沈括所述其余八律的逐律调数。 |
| 39.2 | 《樂律全書》四库本卷一、二、三、二十六转录，卷一应钟倍律积算共 25 位 | 卷二 10b 至 11a 微、纎异文及 13b 半律二寸或三寸的页影，明刻本与四库本的异文。 |
| 39.3、39.4 | Wang 等所列现代四表和两类读法输入 | 若转用其他历史版本，需重核清乐、雅乐、燕乐的音名及犯调、转调许可依据。 |
| 40.1–40.4 | 教学表、图七、曲谱节录、唱词转录及润腔描述 | 借字的一致性约定与具体指法表；GQ39 未公开录音；《採花》有板眼的逐字谱和过门；可逐音核对支声起点的版本。 |
| 40.5 | [UNESCO 名录入口](PLAN4.md)、从江转录、Ingram 的一般描述、论文引言与题干 | 具体歌种和演唱版本中上下部对应的角、省、领唱者、起止时码、低部保持及换音位置。 |
| 41.1、41.2 | 网上曲式、指法与调弦表 | 逐段实奏的装饰、跨流派音高修饰与孔位的对应。 |
| 41.3 | Yi 韩文摘要、Han 摘要、Moon 的读法比较 | 《乐学轨范》玄琴散形原图与实按音表；Yi、Han 的相应正文谱例；特定井间谱的长鼓点和格内起音。后世界面调演变只作书目线索。 |
| 41.4 | Choi 摘要及 GADC 片段表 | Choi 所据 1971 年演奏、两套分段的全谱、逐音时码及各长短的边界标注。 |
| 42.1–42.4 | 古籍指定颂、现代比值、简化例句与分组文献 | 具体流派派生拉格的禁行与装饰轨迹、具体南印度乐句的指定击偏移。古籍计数、现代比值与实奏分列。 |
| 43.1–43.4 | 升序近似、百科条目、套曲概述与 Arabov 的器乐规则 | 各自谱例的对应枢纽、分句及变体；维吾尔木卡姆原谱的各段节奏型、衔接和终止音。 |
| 44.1、44.2 | 分声图、实测表、锣周期、键位、钟型、Aka 变体 a、两张 bagana 音表、两份 Shumba 记录 | 各 pathet 的走向与落音；Bati 和 Ambassel 的五音表；跨版本的微时差。 |
| 44.3 | [美国国会图书馆目录](PLAN4.md)、Horniman 藏品说明 | 两支排箫的实际音域和逐音分配；五种伴奏所对应的录音、时码和转写者。 |
| 44.4、44.5 | 论文正文、百科条目、摘要和指定谱表 | Bagemihl 只取摘要中的术语，[Inuit Vocal Games](https://thecanadianencyclopedia.ca/en/article/inuit-vocal-games-emc) 的版年和原句待核。双人逐次吸呼和延迟需实录；Davies 第 329 页前两小节已核，两节完整唱词的配音另待谱本。Goldsworthy 仅有摘要，缺各声部起音谱。其余三项限所引表、节、例。 |

## 最小待证陈述与依赖

以下为尚未由已登记材料落实到指定版本的检验。先固定原文或谱本给出的参数，再判断相应命题或给出失败见证；已有一般定理不重复列作待证。39.1 的无限步命题已证，异文只需校勘。其他编号只列超出现有证明范围的部分。

| 编号 | 最小待证陈述或待判问题 | 前提与依赖 |
| --- | --- | --- |
| 39.2 | 对卷二异文的两种读数，分别检验能否由同一正律按给定位权折半得到。 | 页影核校、卷二各表单位和半律末位取舍。卷一长数已由 `zhu25_digits` 和 `historical_gap` 核实。 |
| 39.3 | 给定另一历史版本，逐级折算后是否与现代四表的音名及主音许可同时一致？ | 该版本音级名、宫位、律高到十二音级的映射、取整和主音条件；`table_names`、`valid_iff`。 |
| 39.4 | 给定两版名表、相对律差及一处绝对参照，判定指定同名项是否同高；给定一段骨干、终止和偏音，判定哪种读法独占。 | 原表和同名映射、两个许可集及实际观测；`anchored`、`distinguish`。 |
| 40.1、40.2 | 对一个给定谱段，是否存在同一借字选择函数使逐位译高相符并能选出合法指法列？ | 每字允许借读、共同参照音、音区、调律、整数音高到有理频率比的映射、实际调弦、起始指法前态、候选指法及转接规则；`candidate_iff`、`fingerings_iff`。逐位独立选择可能出现同字异读。 |
| 40.3 | 《採花》指定版本两句的实记拍点是否满足 `turn`，若满足，间隔为何值？ | 逐字拍点、周期和句界的统一单位，原谱过门；`sings`、`xipi_gap`、`turn_expand`。 |
| 40.4 | 一对指定丝竹支声的骨干相同且总长相等时，有无同组本音起点不同？ | 原谱组界、骨干标注及逐音时值；`phrase`、`heterophony`、`displaced`。 |
| 40.5 | 指定演唱的实际交接是否满足 `score`？若满足，实测低部延迟是否同时落在每窗的允许区间？ | 对齐时码、人员与延音标记；先核 `relay`，再用 `together_iff`。若延迟未知，用 `relay_feasible` 判存在。 |
| 41.1、41.2 | 对给定两版《越天乐》，目标各段是否为指定 `transfer`？对一段跨流派尺八谱，同孔时实测轨迹在哪一位首次分歧？ | 段序和逐音转写；孔序、管基音、音区、音分修饰与统一采样次序；`edition_unique`、`alignment_iff`、`different`。 |
| 41.3 | 游弦哪一品的实按表项为汰？对给定一格，原谱读法与合并后的读法少哪些起音？ | 品号和读音对照、格长与长鼓点、分组界；`readDegree_iff`、`palpal_reading`、`merge_cell`。 |
| 41.4 | 1971 年两套划段的原音列在第 91、92 周期交界处是否同音同时值、异段号？ | 同一演奏的逐音时码、长短周期与原段号；确定第 92 周期首音的全曲音符下标，比较两版 `trace` 在该处的段号与音符。依赖 `sectionAt`、`compare_outlines`、`Program.atNote_eq`、`Program.split_trace`。 |
| 42.1、42.2 | 对一份指定转写，给定的有向规则是否接受整句；若有实测频率表，与选表是否逐区间同比？ | 原始音级对位、正频率表、完整 `RuleSet`、禁边表和初态 `(none,false,[])`。须已命中特征句且末音为 vadi；`intervals`、`run_iff`。 |
| 42.3 | 给定流派禁边表，判定命中母表且上下行每个相邻对均通过检查，是否等价于存在遵守禁边且实现这两列的 `Daughter`。 | `mothers_iff` 检验上行始 Sa、下行终 Sa 和音级归属。另需分方向的禁边表及音级坐标换算。 |
| 42.4 | 给定南印度鼓句的实记偏移是否回到目标相位？ | 鼓击位置和分组细分，`Grouping.lands_iff`。 |
| 43.1–43.3 | 对指定版本换标，逐边的枢纽许可是否恒定？对给定的土耳其、波斯谱段，分别检查三段走向和独立收束是否合规。 | 有向图、频率比映射、实际分句与时值；`ratio_exact`、`seyir`、`forud_iff`。 |
| 43.4 | 给定一个木卡姆谱本，末段末曲是否满该段节奏周期，实际末音是否符合所载收束？ | `candidates_iff` 只从小节长求候选；需逐曲拍号、速度、鼓点和终止音。`Suite.finish`、`final_piece`、`ends_iff` 分别处理次序、曲长与收束标记。 |
| 44.1 | 对同一组可奏键，加入有据的终止规则后能否找到区分 lima、nem 的短句？ | 同一调律、键表及两种实际落音规则；`sounding_iff`、`pathet_observation`。 |
| 44.2 | 若只见领答合并的击点集 U，已知领句 P 和许可延迟 D，求 `∃! d∈D, U=P∪rotate d P` 的判据。 | 合并观察另需标明同时起音如何计数；`unique_answer`、`Response.unique` 处理能单独观察回答的情形。 |
| 44.3 | 给定一对馆藏排箫音域及一条逐音转写，两种起手中恰有一种可行吗？ | 两器音域、发音次序；`pipes`、`playable`。 |
| 44.4 | 给定实际双人呼吸记录，是否闭合且同序号同向？给定两节完整 waiata，逐音节归一后是否同高同长？ | 原始吸呼序号、半拍延迟及两节逐音配词、参照音和统一时基；`duet`、`setting_iff`、`score_iff`。Davies 的 `opening` 仅取相邻两小节。 |
| 44.5 | 对一份 ʽimene tuki 分声谱，喉音层是否增加可观察起音？另三种分组解释限所选谱型及明列模型条件。 | 分声起音、共同时基；`tuki`。Yodaya 若更换格长需重新换算，powwow 若轮长可变需另给轮界。 |
