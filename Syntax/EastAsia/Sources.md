# 东亚谱字、调律和演奏版本的对读依据

## 模型条件与证据范围

本页来源对应 `Syntax.EastAsia`。谱字、音级、绝对音高、调弦、孔序、徽位、曲序和段号分开建模；源码中的音级整数通常采用十二平均律近似，具体传统的音律和装饰另列。文献与谱本支持所引字表、版本、曲序和理想化调律；Lean 定理只覆盖指定表、有限字符串及构造的谱例，不替代原件校勘、完整演奏记录或地域传统的整体描述。

按[谱本与传统](../README.md#历史记谱与各地传统)查模块时，先注明要比较的是谱字、音级、绝对音高还是演奏动作。两表共用谱字「乙」可相差八度；尺八孔序相同仍须另查管基音和装饰。原件及缺测位置见[谱本审计](../../Services/Corpus/audit/world/README.md)。

本目录的音级整数采用十二平均律近似，音高差以半音计。乐器原有的音律由各节另列。`Fin` 的下标从零起，谱面上的弦序与徽序从一起。除下列标明出处的字谱、曲序与节奏型外，正反例均为检验判据而构造的短句。

| 比较对象 | 对齐依据 |
| --- | --- |
| [新法密率](#新法密率的计算)与[应钟原数](../../PHASE1.md#zhu) | 先辨倍律与正律，再核单位和位权 |
| 工尺、减字与曲牌 | 对读定音、音区、指法和首音。工尺的同音级仍可相差八度 |
| 尺八、井间谱与散调 | 分列开孔数、格内时值和段号。原件位置见[各地谱本](../../Services/Corpus/audit/world/README.md) |

## 新法密率的计算

[《律學》「新法密率」节](https://github.com/kujihhoe/qinzang/blob/4945b21c1fa0fea9d34f458afb99de50544fc804/content/key/1-律曆初階/01-律學.md#L483)叙述先求蕤宾、再求南吕、再求应钟的算法。[Lu.lean](../../Math/Global/Lu.lean) 的 `successive_roots` 以黄钟正律为 1，把依次开平方、开平方、开立方的每步写成非负根方程。`zhu25_digits` 验证精确根乘以十的二十四次方后向下取整所得的整数。[现代数表第 129、140 行](https://github.com/juv4uk/natural-tuner/blob/f28f5cc09be7738b1af7644eaddda4bef9bf5be6/docs/CHINESE-TUNING.md#L129-L140)的应钟行也列 1.059463094359295264561825。该表用于对照现代转写。六十律的律名及相生次序见[原有资料](../../Math/Global/Sources.md)。

[《樂律全書》四库本转录与逐位核查](../../PHASE1.md#zhu)所据序文题年为 1596 年。卷一《律吕精義内篇一》6b 至 7a 以黄钟正律一尺为单位，取应钟倍律作除数求次律，10a 列积算。卷二十六《筭學新説》3a 至 4b 以亿、兆、京分别表十的八、十六、二十四次方，27b 至 32a 第七问的空寸、空微各占一位。应钟倍律长为 `1059463094359295264561825 / 10^24` 尺。下一律长度等于当前长度除以此比值，另取频率与有效长度成反比时才转为频率相乘。`zhu25_digits` 判定所录值与向下截位相合，原书末位取舍及卷二两处异文另待页影校对。

## 版本与演奏的联合条件

[Editions.lean](Editions.lean) 以各节注明的史料和谱例为输入。`Opera.verified` 对非空套曲同时检查曲序、首字和逐字可译性。`evidence` 比较【皂罗袍】头两字，《粟庐曲谱》节选的「合四」与另见的「工工」可分辨。`modalRoute` 用各段五声调式、末音与下段共同音连接，`silkBamboo` 同时检查加花后的骨干落音和支声对齐。这里把宫音及调式主音作为两个独立变量。

`Gagaku.edition` 在《越天乐》段落与落音方案外逐段核对旋律移调。`Shakuhachi.parallelText` 比较都山、竹保两流派的指法、谱字、音分方向与正时值。`Sanjo.schoolVersion` 将下文崔玉三流的两种划段展开为同一个有拍段次序，逐段检查长短分组、调式音列、终音和奏时。示例的旋律、终止于宫音、分段转调与同音接续均为库内练习，谱本依据限于下文注明的曲序、字谱与乐种资料。

`Shakuhachi.alignment` 按位置核对两列谱字，查至较长一列的末尾。`alignment_iff` 证明全部位置通过当且仅当存在同一列开孔数，使两列谱字分别由各自流派的字表逐项读出。开孔数取 0 至 5。两列皆空时，空的开孔数序列满足条件。单侧缺字、字表外的字或同一位置开孔数不同都会失配，`aligned_signs` 列出缺字与错字的位置。音色、实际音高与口传装饰另需演奏记录。

`Sanjo.origins` 为每个展开后的段落保留原段号。`origins_iff` 证明，对任意段落表，原段号与展开段的配对出现当且仅当该下标有原段，且该原段展开后包含这一段。`origins_expand` 证明删去段号恰得逐段展开再拼接的原序列，保留顺序和重复项。`compare_outlines` 对照下文崔玉三流的两种划段，七段方案中下标 4 对应八段方案的 4、5。演奏者、录音时间戳和具体装饰待有来源的演奏补齐。

## 工尺谱 `Gongche`

[整段借读与指法](GongcheQin.lean)在全段共享一张从谱字到借字与音高的表。对出现过的字检查许可，按参照音、十二半音音区和给定频率比映射产生目标音高。`solutions_iff` 将枚举结果与给定调弦、前态及转接条件下的 `Qin.Plays` 对应。`loan_conflict` 以同一谱字的两个指位要求说明逐处有解时整段可能无解。

对能由两表共同译出的字串，先将「上」定在同一音高，再分别比较十二音级与绝对音高。「乙」在两表的音区差异会影响后一种比较。

- 赵凤珠《新高中音乐 2011–2012 粤剧笔记》[崑劇乙、粵劇戌的工尺谱与简谱对照](https://xich.eduhk.hk/f/page/1205/2794/35.pdf)。采用这两份教学表的相对唱名，保留音区。昆曲表的「乙」记作上方七级，粤曲表的「乙」记作下方七级，两者折成音级类后相同。「凡」「反」按表中简谱 4 处理。只接受模块列出的常用字，未列的加偏旁谱字返回 `none`。
- 吴新雷[《牡丹亭》崑曲工尺譜全印本的探究](https://theatre.ntu.edu.tw/journal/text/pdf/01/01-3.pdf)，第 115–116 页比较冯起凤《吟香堂牡丹亭曲谱》与叶堂《纳书楹牡丹亭全谱》【皂罗袍】开头「原来」的「工工」「合四」。据此兼收「四」与上表的「士」。`zaoluopao` 为便于比较把两版的「上」都设为 D4。

[共用谱字定理](Gongche.lean)沿用上述字表。`shared_readings` 以两次 `readLine` 对同一字串、同一「上」都返回音高序列为前提。两表共用合、士、乙、上、尺、工、六、五，共八个字，只有「乙」相对「上」分别为 11 和 −1 个半音。任意长度的共用字串译出的十二音级序列相同，绝对音高序列相同当且仅当字串中没有「乙」。`shared_classes` 将音级结论用于任意相同的记谱参照音。`regional_readings` 保留「乙」相差八度和粤曲表拒绝「凡」的例子。

[《御定曲谱》卷五《皁羅袍》](../../Services/Corpus/audit/world/README.md#文渊阁本的页标目录和句读)开头是陈大声的「翠被今宵寒重」，与《牡丹亭》的「原来」唱词不同。曲牌名称的对应只用于目录定位。两传本的开头谱字只用于《牡丹亭》所引段落。

[Practice.lean](Practice.lean) 的 `table_shift` 和 `unique_shift` 对任意整数音高字表证明逐字差与整体移调的等价性及非空串的唯一性。`shift_iff`、`shared_shift` 和 `uniform_iff` 另处理两份教学表中可能缺字的情形。`candidate_iff` 将异体候选与译音表合成；`variants` 对照「四、士」同音与假定借读「一、乙」相差八度。后者是人工候选。`independent` 允许逐位选择，`inconsistent_loan` 说明全篇同字同读需另加一致性条件。

## 减字谱与琴律 `Qin`

- 戴群锋、林清海、连嘉俊[《古琴減字譜的輸入與呈現》](http://chur.chu.edu.tw/bitstream/987654321/42164/3/%E5%8F%A4%E7%90%B4%E6%B8%9B%E5%AD%97%E8%AD%9C%E8%BC%B8%E5%85%A5%E8%88%87%E5%91%88%E7%8F%BE.pdf)，第 2-5、2-6 节及图七。按《梅庵琴谱》指法分类取散、按、泛与单声八法，图七为大指九徽勾二弦。`readSign` 处理已拆分的指法与弦序。右手朝向据香港记忆[《弹奏技巧》](https://www.hkmemory.hk/sc/collections-qin_story-on_the_qin-basic_techniques.html)的通行解释，向内指向演奏者。
- 慈济科技大学[古琴介绍](https://ged.tcust.edu.tw/p/412-1023-951.php?Lang=en)列出自岳山起的十三徽分数。戴念祖[《琴律的物理试析暨论琴徽的起源》](https://ir.ihns.ac.cn/handle/311051/1260)讨论空弦分音节点及 C D F G A c d 定弦。按音取理想弦长倒数，泛音取既约分数分母给出的最低分音序数，只算正徽。镜像两徽的泛音同高，按音一般不同。
- [Tuning the Chinese Guqin](https://www.microtonaltheory.com/microtonal-ethnography/tuning-the-chinese-guqin) 末节列出按纯四五度定弦的一组正调频率比，以第一弦为 1。`zheng` 使用这一组，`retune` 支持逐弦调整。

[GQ39 的原谱和实演标注](../../Services/Corpus/audit/world/README.md#古琴谱面和实演标注)按原表保留弦、徽位和左右手技法。《憶故人》第七段有两种调式标注，《玉樓春曉》第六段演奏簿的谱面可由第三、四谱段接成。这里按作者标注核对版本，`Qin` 的正徽频率比仍按上述理想弦长模型计算。

[Practice.lean](Practice.lean) 中 `pressed` 用正弦频和十三正徽证明镜像按音仅七徽同高，徽位下标从零计。`unison_iff` 的位置由弦、散按泛和徽位决定，仅换手指仍在同一位置。`fingerings_iff` 逐音检查给定调弦下的频率比、候选谱字及转接规则，起始前态可空；`two_positions` 以正调二弦九徽按音和五弦散音接二弦九徽泛音。`possible_iff` 和 `disconnected` 另限同弦同指连续按滑。以上转接条件由模型指定。

## 曲牌联套与板腔体 `Opera`

- [《粟廬曲譜·牡丹亭·遊園》](https://gongchepu.net/reader/284/print/)小工调。`garden` 校验这一折的六支曲牌及首音，`openings` 依次节取「梦回、袅晴、你道、原来、遍青、观之」的工尺谱，去掉节奏和指示符号。`vary` 允许改动首音以后的音列，`readSuite` 另行校验谱字并译谱。
- 央视戏曲频道[西皮慢板](http://www.cctv.cn/opera/20040217/100172.shtml)与[二黄原板](https://www.cctv.com/opera/20031023/100564.shtml)。以板位为第 0 拍，取西皮原板眼起板落、慢板中眼起板落的常格。`stretch_xipi` 证明加倍拍号内的拍位及总拍数保持该结构。二黄原板取板起板落，按所列老生与旦角区分上下句落音。`Fin 7` 下标 0 至 6 对应简谱 1 至 7，未纳入变格。

`Opera.bars` 将周期、起止和指定句界相位同时乘任意正整数，`collapse` 检查零倍率。`strip_embellish` 把加花定义为每个原字后插入任意标记字列，`unmarked_loss` 比较「上」后添「尺」与原有「上尺」。`cut_restore` 和 `cut_loss` 对前缀减字分别给精确复原条件及无标记损失例。上述加减规则为库内模型。

[Transmission.lean](Transmission.lean) 的 `underlay` 核对曲牌名、分句唱词、每字非空的谱字组与连读结果。【皂羅袍】的「原來」「合四上」沿用上列《粟廬曲譜》节录。「合／四上」和「合四／上」是仅保留两列顺序后可能的两种配法。无谱字的第二字会被拒绝。

春醪〈梅訊（六）〉，《申报》「劇談」栏《嫦娥奔月·採花》，[转录第 14 页第 440 行](https://github.com/moss-on-stone/shenbao-txt/blob/14793149029cbfe1058ec86800794dd61e34e406/txt/1920-103-4916940.txt#L440)载「（西皮慢板）……携籃獨出採奇花（西皮原板）捲長袖把花鐮輕輕舉起」。`xipi_gap` 用上述板眼常格求可行间隔。`caHua` 取这两句的板式、句序和唱词，另设逐字拍点 2 至 8 与 9 至 18。每字一拍、间隔一拍为检验用的设定。`turn` 处理两句周期改变、起止有指定间隔的转板，`turn_expand` 同时变换周期、拍点、相位和间隔。

## 旋法、润腔与支声复调 `Melody`

- [赵娇（2022）](https://doi.org/10.3969/j.issn.1810-2980.2022.12.009)在[《多版本民歌〈茉莉花〉的艺术特色分析》](https://www.fx361.com/page/2022/1124/11518062.shtml)中讨论的江苏版本以 D 为宫、A 为徵，以级进为主。`cadence` 检验五声音列与末音，`stepwiseZhi` 把「级进为主」具体化为五声音列相邻音级之间的进行严格超过全部进行的一半。该阈值由模型选定，按音级类计算，忽略八度。
- [福建南音网《南音乐理》](http://www.fjnanyin.com/index.do?id=30&method=musicTheoryLink)列举前后倚音及高于本音大二度的前倚音。`upperGrace` 采用这一种润腔，从本音分出指定的整数时值。判据要求倚音和本音各自占有正时值。
- 徐英辉[《广东音乐及江南丝竹》](https://www.edb.gov.hk/attachment/tc/curriculum-development/kla/arts-edu/resources/mus-curri/guangdongyinyue-jiangnan-sizhu-c.pdf)讨论支声复调与加花。沈凤泉（2014）[《江南丝竹传统乐曲旋律音——主干音、支干音》](https://cqvip.com/QK/80261X/201411/662979583.html)的[摘要](https://openalex.org/W1015828409)区分主干音、支干音和间花音。`heterophony` 取严格对齐的情形，输入已标明骨干音的分段，各段的骨干音、起音偏移和时值均须对应，实际演奏音列须有差异。`synchronized` 推出两声部总长相等。

`Melody.phrase` 把上倚音的时值条件逐组用于整句。去掉组界后，`unmarked` 仍要求每组恰为两音；若单音也能独立成组，`Reading` 允许逐音保留，或把两个正时值、相隔下行大二度的音合成一音。`unique_iff` 证明骨干唯一恰须没有可合并的相邻音对。`displaced` 的两条支声用相同骨干和总长，放宽 `heterophony` 的偏移相等条件，分别从首音分出一拍和两拍。这是检查对齐条件的构造例。

## 侗族大歌 `Dong`

[来源登记](../../PHASE1.md#v4-sources) 的 40.5 条列出 Ingram 对常见持续低声部的描述。`Entries` 分列领唱、众和与低声部的起点，`feasible` 取三个相邻起点差及低声部覆盖众和的条件，`short_bass` 给出覆盖失败例。整段覆盖是库内假设，所对应的演唱版本与谱段待核。

[从江县国家名录Ⅱ-28](https://www.ihchina.cn/project_details/12467.html)的[公开转录](https://github.com/jialewang17/international-agent/blob/ab9a3354254e7cfdc1a832fe85e4ca43806417b9/obsidian-vault/10%20国家级名录/传统音乐/第二批（2008）/国家名录·侗族大歌（贵州省从江县）.md)称高、低声部为「雄音」「雌音」，句、段称「角」「省」。王婷等[《侗歌经验对侗族中学生执行功能的影响》](https://doi.org/10.3724/SP.J.1041.2019.01040)引言（ChinaXiv 201905.00061v1）载「众低独高」。2025 年贵州省中考理综物理第 3 题[题干转录](https://github.com/122-syf-wcy/PhysicsOS/blob/2004befab364dfc392973cfba750e51055335e8e/scripts/ingest-gz-2025-physics.mjs#L312)有「多人演唱低声部，一至三人轮换领唱高声部」。持续低音取自本库上列 Ingram 文献记录。

[Transmission.lean](Transmission.lean) 的 `Window` 分列高部领唱者、相对进入时间、时长与低部时窗、音高、是否延续前音。`together` 以领唱、众和、众人开始持续低音三个事件为时间参照。演唱声部取高低两部，众和与持续低音可以同起。`relay` 选取每次交接换领唱者、上下声部各自无缝衔接、低部同音即延续的情形。每窗低部覆盖高部、众和不晚于持续低音等约束与 `held_then_changed`、`separate_pairs` 的相对时刻和音高均为模型设定。具体演唱版本与时码待核。

## 日本雅乐 `Gagaku`

- 日本艺术文化振兴会 [The six modes of tōgaku](https://www2.ntj.jac.go.jp/dglib/contents/learn/edc22/en/category/kangen/on1.html) 和[六调的律吕分类](https://www2.ntj.jac.go.jp/dglib/contents/learn/edc22/en/category/kangen/on4.html)。采用现行曲目中的吕类壹越调 D、双调 G、太食调 E 和律类平调 E、黄钟调 A、盘涉调 B。音名为近似对应，平调、太食调即使同以 E 为终止音也分属两类。
- [The modes of tōgaku from Tang-period China to modern Japan](https://ses.library.usyd.edu.au/bitstream/handle/2123/8716/THE_MODES_OF_T%C3%94GAKU_FROM_TANG_PERIOD_CHINA_TO_MODERN_VOL_1.pdf) 所述理论音程序列为吕 TTSTTST、律 TSTTTST，T 为全音，S 为半音。`scale` 采用理论序列，实际管弦声部可有差异，例如壹越调。`watashimono` 依据[渡物](https://www2.ntj.jac.go.jp/dglib/contents/learn/edc22/en/category/kangen/on2.html)的同类条件换算相对音级，具体装饰与旋律走向另由各版决定。
- [Etenraku: Nokorigaku sanben](https://www2.ntj.jac.go.jp/dglib/contents/learn/edc22/en/appreciate/kangen/s1.html)列出《越天乐》的三种律调版本。`extra` 的 0、1、2 分别对应一遍、二遍、三遍，每遍核心 AABB，遍间插入 CC。每段八小节，A、B 止于主音，C 止于上方四度。判据逐段核对次序、小节数与落音。

## 尺八 `Shakuhachi`

- Noguchi 等 [Research on an information processing system for shakuhachi tablatures](https://doi.org/10.1002/scj.20553) 的管音与谱字对照。五孔从下逐孔开启，依次取都山流 RO、TSU、RE、CHI、HA、HI 和竹保流 FU、HO、U、E、YA、I。跨流派转换范围限于这六个基本指法。
- [Measuring and calculating methods of shakuhachi input admittance](https://doi.org/10.1250/ast.6.89) 图 5 附近列出的六个基本音为 D、F、G、A、C、D。按一尺八寸管的筒音 D4 计算相对音高，保留全开与全闭超吹的指法差别。`fits` 以半音坐标的百分之一为单位，按俯吹 meri 下降、仰吹 kari 上升检验相对中心的方向。示例的偏移量由测试指定。

## 都节音阶与三味线 `Shamisen`

`Versions.lean` 的 `nucleus_iff` 固定下列两组四度音列的构造，对任意两核音分别减核音并模十二。仅第一种分析成立，当且仅当全列均属于第一张表且有一音落在第二张表外。交换两核音得到反向判据。`nucleus` 中核音 0、7 和列 `[0,1,5]`、`[0]` 为库内对照；空列按 `inMiyako` 的非空条件排除。

- Burnett，[Analytical Approaches to World Music 1(2)](https://journal.iftawm.org/wp-content/uploads/2022/02/Burnett_AAWM_Vol_1_2.pdf) 讨论小泉文夫的都节四度音列。按 E–F–A 与 B–C–E 两个同形音列构造，`inMiyako` 检查任意八度的音级归属。
- 吉川英史 [An Introductory Guidance to the Research of the Shamisen](https://doi.org/10.11446/toyoongakukenkyu1936.1958.en52)，第 61–62 页及第 VI 节图 4。取本调子、二上、三下的相对音程，依次升二弦、一弦、三弦各一全音，最后回到整体高一全音的本调子。`jiutaSlide` 取地歌中左手按弦后滑到目标位置的技法，检验两端按位不同、同弦且均有按弦，音程大小由输入给出。

## 韩国玄琴调式 `Gugak`

- S. Yi，[Analysis of Geomungo Sanhyeong in Akhakgwebeom](https://doi.org/10.35983/sikm.2020.67.157)，摘要所列玄琴俗乐七指中的六指，清黄钟为宫。取平调「潢、汰、仲、林、南」和界面调「潢、浹、仲、林、無」五声骨干，省略括号内的两音。以清黄钟为相对零点得到 `[0,2,5,7,9]` 与 `[0,3,5,7,10]`。`degree` 执行逆查，`recast` 保持音级序号换调，`common_degrees` 确认两列固定同宫时的共同位置。
- 以上取《乐学轨范》的特定玄琴谱表。界面调在后世发生变化，参见[《灵山会相》的调式变迁研究](https://doi.org/10.29028/jngc.2019.39.177)。

[Transmission.lean](Transmission.lean) 按 Yi（2020）韩文摘要末段，取 `Wire` 的次序为 무현、기괘청、대현、문현、괘상청、유현。`palpal` 六指（팔팔조）宫潢，散弦依次为黃、黃、黃、黃、林、林。作者据七指的宫汰、定弦太推定六指定弦黃。四指（횡지）的 `naksi` 与 `ujo` 同以夷为宫，散弦分别取夷、夷、大、夾、夷、夷和夷、夷、夷、夷、夾、夾。`Name` 保留音名，用 `pc` 折入十二音级类。六指为谱表名称，品位由 `Place.stopped` 的弦与品号给出。作者指出谱图与实际品位音高有差异，故按音表为独立输入，缺项读为 `none`。`palpal_reading` 中游弦按得汰为条件例，具体品号待原谱核对。

## 井间谱 `Gugak`

一个格子在谱面上的位置与音符占该格的比例须分别记录。对照不同格式的谱面时，还需按声部匹配。[井间谱与 MusicXML](../../Services/Corpus/audit/world/README.md#韩国正乐的井间谱与-musicxml)列出配对范围。

Han [Umulsai](https://doi.org/10.48550/arXiv.2607.24230) 摘要以格内位置和所占份额表示时值。Moon [The Interpretation of the Time-Value of Jeongganbo Revisited](https://doi.org/10.35983/sikm.2009.45.89) 比较一格一拍与依据长鼓点及音的位置读谱的解释。`cell` 把一格的长度归一为 1，每个正有理细分各有一次起音。`merge_cell` 取连续若干细分合为一音，删除除首音外的组内起音。`split_beat` 所用分数及 `Versions.lean` 的黃、太次序为模型例。

## 长短周期与散调 `Sanjo`

[Versions.lean](Versions.lean) 的 `Setting` 将 `Performance.check` 已通过的音列与指定长短配对。`constraints` 分解检查；`converted` 在两张五声表间保持音级，`cycle_data` 逐音保留时值，`timing` 取初次演奏加指定次数的完整反复。序奏与终段的音列另给。`Program.equal_sound_iff` 对两套方案逐位置比较，`split_trace` 证明同一方案的两次展开在 자진굿거리 首音处分属原段号 4 和 5（从零计）。下文文献提供分段依据；换调、反复次数、相对音高与时值的比较均为库内规则。

[GADC 1.1.0 散调片段](../../Services/Corpus/audit/world/README.md#韩国散调片段)按原相对路径对照乐器、推断长短和声学特征。原分类来自规则提取，缺少与下文崔玉三流特定演奏的逐句对应。长短标签与段内的弄弦、装饰分别记录。

- Bo-hyung Lee [对中中莫里与晋阳长短的比较](https://doi.org/10.35983/sikm.2006.39.189)区分晋阳鼓型的四刻结构与旋律分句，一刻六拍。In-Suk Kim [中莫里长短研究](https://doi.org/10.33452/amri.2021.49.11)讨论现行中莫里的十二拍与中中莫里的四拍三分。`grouping` 分别取晋阳四组六拍、中莫里十二拍、中中莫里等四拍各三小拍。`phase` 以各表最内层单位计数，跨表换算时间须使用输入的 `Duration`。`fits` 校验组长和正时值，旋律分句仍可跨周期。
- Jin Sung Choi [A Study on Choi, Oksam Style Gayaguem Sanjo](https://doi.org/10.46247/nf.41.6)，摘要列出 이재숙、성애순 的七段与 지갑성 的八段划分。`seven` 的 늦은자진모리 在 `eight` 中分成 굿거리 与 자진굿거리。按文中 1971 年录音的后一种分法，`sectionAt 91 154` 将第 1 至 91 周期和第 92 至 154 周期分别归入两段。`same_outline` 表达两种分段下的段名对应。两段同属四拍三分，节拍分组本身无法区分这两种长短。
