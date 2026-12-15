# 旋法、合奏与歌唱传统的版本和计量依据

## 模型条件与证据范围

本页来源对应 `Syntax.Traditions` 及其与 `Math.Global` 的接口。模型保留各传统的音级表、方向路径、节奏周期、分轨声部、套曲次序或音节边界；参照音、周期起点、音分近似、分句和收束条件由调用者显式提供。文献、资料表和语料审计支持所列传统、版本和计量范围；Lean 定理只覆盖源码选择的短句、参数和离散判据，不把单一版本或近似音级推广为该传统的全部实践。

对读领答声部时要注明是否分别保留两部的击点。分轨记录可直接比较回答与移位领句；合并记录会将同时击点合为一处，恢复唯一延迟须核对[覆盖条件和候选数](MergedResponse.lean)。按传统查[模型入口](../README.md#历史记谱与各地传统)，按曲目查[原谱与标注](../../Services/Corpus/audit/world/README.md)。

| 对读对象 | 先确定的单位 | 资料 |
| --- | --- | --- |
| 波斯、土耳其与中亚套曲 | 音级表、调式行进、具名选段及转接顺序 | [音级来源](../../Math/Global/Sources.md) · [套曲转接](../../PLAN4-Muqam-Check.md) |
| 西非应答、巴厘互锁与美洲伴奏 | 共同时间格、各自声部、初始相位 | [节奏输入](#节奏输入) · [鼓谱与标注](../../Services/Corpus/audit/world/README.md#互锁声部古巴节奏型和鼓乐信号) |
| 双人呼吸与毛利歌唱 | 个人发声序号、计量元音、逐音节分组 | [配词记录](../../PLAN4-Waiata.md) · [词典条文](../../PLAN4-Waiata-Text.md) |

## 曲式中的旋法与节奏

[Performance.lean](Performance.lean) 结合下列各节和[世界乐理数据表](../../Math/Global/Sources.md)。这些练习的组合条件及短句由本库给定，实测音分与文献音级仍各用原来的表。

- 印度例用 Bhimpalasi 的有向骨架，结尾乐句按一音一格实奏三次，空格保留为 `none`。五音句加两次一格的间隔，在十六拍循环起点开始时，末音落在下一首拍。
- 阿拉伯例把 `Sayr.route24` 的四段路径与逐音音阶、每段时长、实际相接的枢纽音和末音联合核对。波斯例在 Čahārgāh 的 `path` 之外核对分段时值与收束起点。土耳其例每段各配一个 Sofyan，第三音取第 17 格，保留与 `Maqam.rast53` 第 16 格的差异。
- 西非应答练习在半周期延迟外另指定答句的整句移调。古巴例取 A–B–A 三个双小节段，每段都有同向的 clave。两例的移调和段落结构均为分析参数。甘美兰练习核对两声部互锁和指定落点的实测音分，示例取 M0404 的 228 和 728 音分。

`Interlock.measured_offsets` 将 DaMuSc M0404、M0408 从起点累计的音分分别减去 240、171 音分的整数步长参照。第二项为近似格距。`Clave.changed_attacks` 分别列出两个方向删去和加入的击点。只取资料表数值与上述节奏型，所有演奏时间戳、转写者与录音版本均待独立材料。

## 节奏输入

`Pulse.fits` 读取 `Core.Voice` 里的音符与休止，按四分音符为一单位累计有理数时值。调用者给定一格的时值，循环起点为第 0 格。判定要求每个事件时值为正、声部总长恰好覆盖一个周期、全部发音起点与指定格点逐一相等。音高、力度和发音后的延音比例不参与这一项判定。谱例使用人工编写的短句。

## 波斯 Čahārgāh

- Jean During 的 [DASTGĀH](https://www.iranicaonline.org/articles/dastgah/) 与 [FORŪD](https://www.iranicaonline.org/articles/forud/) 分别说明主调式、曲调单元的次序和回到起始调式的收束。`Persian.follows` 接受指定的 `Radif` 片段和已分句的音符。`path` 检查三段及其后的独立收束。练习里的 `forud` 要求至少两个音，音高严格下行至原主音。
- Bruno Nettl 的 [ČAHĀRGĀH](https://www.iranicaonline.org/articles/cahargah/) 记述第二、第六级各降四分之一音的音阶，开头动机为 6、5、6、5、6、5、6、1、6、1。文章还记述了 1960 至 1970 年代录音中常见的 Darāmad、Zābol 顺序和后续变化。此处取包含 Moḵālef 的一条短路径。`hasOpening` 在任意位置匹配连续的十个音级，忽略八度。
- [波斯文《چهارگاه》条目关于各曲调中心的概述](https://fa.wikipedia.org/wiki/چهارگاه) 列出 Zābol 的第三级和 Moḵālef 的第六级。`Modal.focus` 用目标音在指定音区的累计时值严格大于每一个其他音来近似中心音。`Modal.Note` 记录带八度的整数格位和 `Core.Duration`，`Persian` 每八度 24 格，中心相对主音为 8 和 17。全程限制在一个理论音阶，覆盖静态音准练习，省略变音转调、装饰变奏和未分句的录音分析。

[旋法路径](ModalPaths.lean)逐段检查带时值的旋律，每个分支给出段名和收束类型。`Chahargah.optional_iff` 允许在 Darāmad、Zābol 后直接收束，或再经 Moḵālef。两条短路径及省略选择由本库构造，沿用上列文献中的段名、次序和既有中心判据。

## 土耳其 Rast 与 Sofyan

- İsmail Hakkı Özkan 的 [RAST](https://islamansiklopedisi.org.tr/rast) 说明 Rast 的上行倾向、在 Nevâ 上的半终止及下降时改用 Acem 的变体。[Modeling and Measuring of the Oriental Musical Scale](https://www.chrysalis-foundation.org/wp-content/uploads/s17.pdf) 列出理论音程与实测差异。[World Scales Atlas 的 Rast 条目](https://worldscalesatlas.com/scales/makam-rast/) 列出 Rast 与 Bûselik 四音列的格距。
- `Turkish.seyir` 采用每八度 53 格的近似。Rast 五音列步长为 9、8、5、9，Nevâ 上方四音列为 9、8、5，下行可换为 9、4、9。这里的第三级为 17 格，库中 `Musiclib.Global.Maqam.rast53` 的第三级为 16 格。谱例限于两段严格上行和一段严格下行，要求显出第三级、第七级和位于第 31 格的分句接点，省略实际旋律的折返及音准浮动。
- Özkan 的 [SOFYAN](https://islamansiklopedisi.org.tr/sofyan) 给出四拍三击和力度次序。[Türk Mûsıkîsi Usûlleri](https://turkmuzigiusulleri.com/usul/sofyan.html) 给出 4/4 的 Düm、Tek、Kâ 基本型，依次占 2、1、1 拍。`DrumKeys` 让调用者指定三个区分击法的记谱键。`accompanied` 比较整周期的击法、时值和旋律总长，允许旋律自由细分。省略加花击法和力度曲线。

[Rast 的下行分支](ModalPaths.lean)分别检查第 48 格和第 44 格。`disjoint` 由两套音表相互排除对方的指定音推出，`both_iff` 证明两支合起来与原 `Turkish.seyir` 等价。互斥性依赖本库的音表限制。

[旋法路径装饰骨干](ModalSkeleton.lean)以 `Turkish.seyir` 的严格三段行进为基线。下列格位、分段及删音条件由本库选定。`Turkish.rast` 取相对音高 `[0,9,17,22,31,40,48,53]`。低段从 0 经 17 上行到 31，高段从 31 经 48 上行到 53。下行从 53 回到 0，基线与候选须同用含 48 的 Rast 分支或含 44 的 Acemli 分支；后者的音表将 48 换成 44。

`recognizes_iff_all_constraints` 要求候选各段按原顺序包含基线的相对音高，保留首末音、上行枢纽和下行分支。每个候选音的时值均为正有理数，以四分音符为单位。`recognizes_of_reduction` 从已识别的装饰旋律逐段取音符子列；删后仍须包含基线骨干，保留端点和两个上行枢纽。这里允许总时长缩短。`recognizes_transpose_iff` 将主音、基线三段与候选三段同时平移任意整数格，逐音时值不变。重复音可以保留骨干却破坏严格行进。删去枢纽、改变端点或终止、越出音表和零时值各有反例。

## 中亚器乐段与中非声部

[Arabov，2024，第 201–203 页](https://doi.org/10.5281/zenodo.12609991) 分 Mushkilot 和 Nasr。Tasnif 开始器乐部，传统 Iroq 缺 Gardun；作者另有补入版本。按 2/4 小节计，Muxammas 与 Saqil 的 do(y)ra usul 分别为 16、24 小节。一次或多次 xona 后回 bozguy，所列两种曲式中二者等长。此处为器乐段内部的回返，另见 [套曲层次](../../PLAN4-Sources.md#传统音乐的文献和模型)。

[Yimamu 与 Aimaiti（2018）§II.A–B，第 577–578 页](https://doi.org/10.2991/icelaic-18.2018.122)列序唱后可接 Naghma、Dastan、Mashrap 的选段方式；第 578 页左栏区分快速 Mashrap 和慢速自由节奏的整套收束。[Muqam2018](Muqam.lean) 只取序唱后首个段名，把收束另作不计曲数的标记。`ends_iff` 同时检查末曲和收束。按段位映射到 Shashmaqom、共用周期参数及其整倍条件为本库比较设定。`metered_return` 区分器乐段内回返与整套收束。

第 578 页左栏 “Rhythm and beat feature level” 依次列 regular `4/2, 4/3, 4/4` 和 complexed `8/3, 8/5, 8/6, 8/7, 8/9, 4/5, 4/6`，未作逐曲配对。[MuqamMetre](MuqamMetre.lean) 保留印刷顺序；将左数或右数读为拍数、另一数读为单位音符的分母，分别作条件分析。统一全音符为 2520 格，两个谱系全音符等长且同起点时才比较共同边界。`compatible_iff` 只比较整周期总时值，重音、鼓点与实际速度另需谱例。蓝图 `thm:p4muqam-metre`、`thm:p4muqam-usul`。

同文列三段曲数 10–15、3–10、1–3，中段原文为 “3 to 10 tunes and interludes”。[中国非物质文化遗产网](https://www.ihchina.cn/project_details/12595/)列整套 20–30 首。`joint_totals` 只在间奏已计入、各项单位相同时取交集，`extra_tracks` 对间奏另计给出补入数的界。[Imin 等（2019）第 78–79 页](https://doi.org/10.2991/icassee-19.2019.15)和 [Tursun 等（2019）第 180–181 页](https://doi.org/10.2991/icassee-19.2019.35)定位 1960、1993、1997 年谱本。各曲实记拍号、鼓点及终止音待核。蓝图 `thm:p4muqam-entry`、`thm:p4muqam-end`、`thm:p4muqam-counts`。

[MuqamTransfer](MuqamTransfer.lean) 在[整套模型](../../PLAN4-Muqam-Check.md#整套展开与替换)上证明 `accepted_iff`、`accepted_end`、`performed_iff`，分别还原完整段列、末曲和演出标记。`transfer_iff` 另设共同计量单位与任意正周期，判定保留曲长的普遍替换。段位映射不涉及词源。蓝图 `thm:p4muqam-decode`、`thm:p4muqam-transfer`。

[İnayet（2007）第 369–371 页](../../PLAN4-Muqam-Check.md)另以歌曲为单位计 3–6 首，每首后有一支 mergul。[Dastan](Dastan.lean) 采用 Selike 经 Tekit 接达斯坦的次序。`parse_iff` 检查歌曲与过渡曲的逐对展开，`pair_boundaries` 另取共同拍长单位，`return_iff` 对照 Shashmaqom 的一次器乐回返。蓝图 `thm:p4dastan-parse`、`thm:p4dastan-time`、`thm:p4dastan-bars`、`thm:p4dastan-return`。

[De Zorzi（2019）第 233–235 页和 Botirova（2025）第 38–41 页](../../PLAN4-Muqam-Names.md)给出布哈拉与喀什的套曲名。[Segah](Segah.lean) 只在布哈拉声乐选段使用七首 tarona 及末首 suporish 的次序。`parse_iff`、`bridge_iff`、`finish_iff` 判展开、转接与终点，`first_barline` 只用 1954 年首曲转录的 2/4。`incompatible`、`equal_counts` 另按指定角色比较达斯坦的成对展开。蓝图 `thm:p4segah-parse`、`thm:p4segah-time`、`thm:p4segah-roles`。

[Fürniss 2006，第 177–182 页，图 5.3–5.6](https://doi.org/10.1093/acprof:oso/9780195177893.003.0006) 采用相对 D、E、G、A、C 五音和十二拍。主声部 mòtángòlè 首词定第 1 拍，低声部 ngúé wà lémbò 的记谱周期由主声部第 6 拍起。按图示拍号相减得偏移 5；低声部变体 a 的发声段为第 7–12 拍。主声部七个变体的第 12 拍都休止。下列西非应答模型另有独立来源。

## 西非合奏与应答

- [Cross-cultural studies of musical pitch and time](https://doi.org/10.1250/ast.25.433) 讨论三个埃维群体和约鲁巴音乐中的 `2212221` 时间线型。`WestAfrica.bell` 从该排列的第一击开始计数，十二格内的击奏落在 0、2、4、5、7、9、11。`bell_phase` 证明其与库中七击欧几里得节奏相差一个格点。
- [Comparing Timeline Rhythms in Pygmy and Bushmen Music](https://doi.org/10.18061/emr.v12i3-4.5823) 讨论三对二交叉节奏、舞步与鼓的不同分工及标准时间线型。`ensemble` 将两个六格的三对二单元与十二格钟型叠置。每三格一次主拍，每两格一次交叉拍。这是对齐三层脉冲的练习，省略演奏中的微时差和音色变化。
- [Music of the Tabom: An Emblem of Identity](https://doi.org/10.3390/h8020095) 描述加纳塔博姆人的 Agbe 领唱与合唱。`echo` 选用等长、节奏模仿的应答练习，要求非空领唱起点全在前六格，合唱逐个延后六格。半周期延迟是练习约束，允许尾音延续。应答和钟型分别判定，来源涉及不同音乐群体。

`WestAfrica.joint_bell` 将每个候选钟击分别与两层等距脉冲接到 [30.1](../../Math/Meter/LayerFamily.lean)。`joint_bell_iff` 取整数相位，`bell_phases` 和 `shifted_bell` 比较原位与移动主拍、交叉拍。`Ensembles.unique_answer` 用允许延迟的任意子集检验同一领句能否唯一反推出延迟。`swap_delay` 检查反向应答，`joint_phase` 同时比较两个声部。此处观察的是一周期内的击点集合，不保留时值、音高和同格重数。

## 巴厘与爪哇（44.1）

[Gaining Insight into Cultural Geography through the Study of Musical Instruments（2010）图 6](https://doi.org/10.21977/d96110016) 取 Capung Gantung 片段，标出 pokok 上方的 polos 与 sangsi。[Gamelan](../../Math/Global/Gamelan.lean) 的逐格互斥、允许休止和掩码计数为库内条件。Ellis（1885）经 DaMuSc 转录的 M0404 与 M0408 仅用于音分表。[Heins（1970）第 114 页注 22](https://doi.org/10.2307/3350625) 限定所述片段：“In this specific case there are four kenong to one gong beat.”

`Ensembles.keys` 采用一基键号，lima、nem 同取 {1,2,3,5,6}，barang 取 {2,3,5,6,7}。这是可奏键的库内选择，未编码旋律走向、终止和各键功能。`sounding_iff` 对任意严格递增七键表成立，M0408 的第一与第七键用于区分。`gong` 对四段任意自然数长度成立；`gong_boundary` 按统一正整数细分比较骨干边界与细分格，排除段内新格。

[周期落音](PathetCadence.lean)在正 kenong 位置将给定许可表与可奏键相交。`lima_nem_iff` 给出对全部落音记录均不可区分的条件，`candidates_scale` 要求周期、落音位置和许可表一并细分。例中四段各长两格，第 8 格对 lima、nem、barang 分别只准 5、6、7。此表用于检验可辨识性。Heins 的引文只涉及该片段的周期划分，具体调式的收束习惯需要另给版本依据。

## 声部和相位（44.2）

先把各声部的本地格号换到同一个起点，再量应答的延迟。若只能观察全部起音的并集，哪一击属于应答声部还须另行确定。

- `aka_entry` 以上述 Fürniss 低声部变体 a 为例，从零开始计拍。低声部当地的格位 1 至 6 加五格得到主声部坐标的 6 至 11；逆向须加七格。`aka` 对任意两音域检验只靠音高能否认出声部，音域不交是判据，未对原曲预设此条件。
- `Kinit` 的 tizita、bati、ambassel、anchiHoye 各由输入给定五个互异整数音高。`kinit_shift` 和 `kinit_exchange` 比较同移与交换声部，未指定以十二平均律或某次实测为准。四种调式的具体版本与音表待核。
- `shumba` 取六格双手练习 {0,1,3,4} 与 {0,2,4}；另以 {0,3} 和 {1,4} 比较交换前后的延迟。这两组均为库内构造，曲名所指演奏版本与双手原谱待核。

## 呼吸与分节（44.4）

[Berthiaume-Zavada（1980），《Pour l’adéquation de la transcription en ethnomusicologie : l’exemple du katajjaq》](https://www.erudit.org/fr/revues/cumr/1980-n1-cumr0413/1013734ar.pdf)第 37 页 §3 第 2 段记两声部动机常常错开（“souvent déphasés”），节奏型包含呼气音和吸气音。[Mauger（2010），《Bouche à bouche》](https://www.erudit.org/fr/revues/as/2010-v34-n3-as5003503/1006202ar.pdf)第 92 页以 “Ce double chant de gorge” 开头的一段记第二声部复现同一动机，极短的时间差与吸呼交替相应（“un très court décalage”）。[Inuit Vocal Games](https://thecanadianencyclopedia.ca/en/article/inuit-vocal-games-emc) 保留为百科入口，固定半拍另作库内取值。

[Oral](Oral.lean) 的 `duet` 按个人的发声序号 i 比较两人，起音定在 `2i` 和 `2i+1` 格。各人方向逐次反转，同序号方向相同，经过 n 次回到初态。布尔值只记方向，零次允许。三次后方向相反，四次后同向。

[Te Ara，1966，Māori music 第 4 页](https://teara.govt.nz/en/1966/maori-music/page-4) 描述吟诵音与辅助音。`Syllable` 为每个音节保留歌词、首音和任意多个后续音。`setting` 允许换词，固定音节序号与每个音节内的音高位置，减去各节吟诵音后比较。给定分组后，`setting_cuts_iff` 证明展平相对音列与逐音节音符数列共同决定分节旋律。严格逐音节移调与切分例为库内条件。`resegmented` 说明只观察全部音高会丢失配词边界。

[音节内辅助音](OralOrnaments.lean)以整数表示音高，以正整数格数计时。同一音节内，吟诵音、上方或下方一步的辅助音、原音可合并为一个吟诵音，时值取三音之和。`insertion_iff` 给出反向拆分所需的最短时值三格。以 [Davies 开头两小节](../../PLAN4-Waiata.md#第一例的逐音配词)为骨干，把首音节四格改成 1、1、2 格是自拟变体。`across_boundary` 将返回音移入下一音节，改变音节边界；`terminal_auxiliary` 删去句末未返回的音，改变实际末音。

本库规定辅助音与吟诵音相邻、折返须在音节内完成。归约保留每个音节的时值和与歌词次序。`Reduces.translate_iff` 证明吟诵音、原句和归约句同时平移任意整数步时，归约关系双向保持。移调保留两句各自的逐音时值与音节划分。

## 四种分组比较（44.5）

- [Phaksuchon 与 Rungrueang（2017），§4.2 第 67 页](https://doi.org/10.1163/26659077-02002003) 的 Yodaya 第二张 Plengching / Plengcha 伴奏表。四栏各解释为四个等长位置，忽略击音大小写。从 0 起，Chau Loung Pat 取 4、7、12、15，Sa Khun 取 1、3、6、9、11、14。`Oral.yodaya` 比较按一栏与两栏平移。
- [Goldsworthy 2008，公开摘要](https://openalex.org/W2285233461) 将库克群岛的 ʽimene tuki 描述为有节奏性喉音的多声赞美诗。`tuki` 比较新增节奏层前后合并的起音集，`hidden` 用合成谱区分起音集相同与声部标签相同。取同一周期和只观察起音属库内约定。
- [Turpin 与 Laughren 2013，§1](https://doi.org/10.1080/07268602.2013.857569) 中 Warlpiri yawulyu 的每个音节对应一个节奏音，韵律短语边界落在节奏单元边界。`yawulyu` 以序号配对。`added_edges` 比较要求音步边界也对齐的附加规则；`feet` 的六音和边界序号为库内例。
- [Hofmann 1997，第 262 页](https://doi.org/10.2307/40240274) 述 honor beats 可标记多轮交接。[Goertzen 2001，第 74 页例 1](https://doi.org/10.2307/852634) 讨论重音位置、加速与偏离鼓拍的起音。`honor` 在等长轮次上比较按轮次分组与按全部重音分组；`extra_mark` 的四格两重音为库内例。

## 古巴 clave

- Godfried Toussaint 的 [The Rhythm that Conquered the World](https://cgm.cs.mcgill.ca/~godfried/publications/Percussive-Notes-Web.pdf) 给出 son 的起点 0、3、6、10、12。[Clave Rhythm](https://makeaudio.app/clave-rhythm) 将 rumba 的第三击从第四拍移至第四拍后半拍。[Bøhler（2021）例 1](https://doi.org/10.1017/S1478572220000614) 把 rumba 的五击记作两个 4/4 小节，按各小节击数区分 3–2 与 2–3。
- `Clave.plays` 每格取八分音符，`son` 与 `rumba` 从三击小节开始，`swapBars` 将整小节顺序交换得到二击在先的方向。这里选定等分的二拍细分版本，省略三连音格的变体。

## 巴西与阿根廷伴奏

`Accompaniment` 每格取十六分音符，巴西谱例为两个 2/4 小节，探戈谱例为一个 4/4 小节。吉他与钢琴练习用 `Core.Score` 的独立声部表示和弦，至少两个上声部同节奏发音。低音与各上声部按音区从低到高输入，全程音域互不交叠。和弦音选择留给调用者。

- [Howard（2019），Performing Rhythms of the Brazilian Bateria](https://doi.org/10.1177/1048371319867426) 描述 samba 的 surdo de primeira 主击第二拍，surdo de segunda 应答，条件允许时音高较高。`samba` 选用两鼓交替的练习，低鼓固定在 4、12，高鼓在 0、8，省略第三面鼓和学校间的加花差异。桑巴在巴西的社会史背景见 [Viecili 与 Vieira（2023），Samba: da margem social a identidade nacional](https://doi.org/10.5212/rif.v.21.i46.0005)。
- Demaine 等的 [The distance geometry of music](https://doi.org/10.1016/j.comgeo.2008.04.005)（*Computational Geometry* 42(5)，2009，第 429–454 页；[OpenAlex](https://openalex.org/W1497963486) 著录日期为 2008-12-25；另见[开放稿](https://arxiv.org/abs/0705.4085)）列出 Bossa Nova 循环间隔 `33334`，从第三击开始得到 `33433`。[Inayatullah（2016），Gigging on the World Stage](https://doi.org/10.1590/S0102-8529.2016380200001) 描述 Gilberto 用拇指弹低音、其他手指弹切分节奏的分工。`bossaNova` 选用每拍低音和 0、3、6、10、13 的和弦起点，限于这一种固定伴奏练习。
- Adam Tully 的 [Intro to Accompaniment – Rhythm](https://www.adamtully.com/single-post/2017/04/27/intro-to-accompaniment-rhythm) 介绍探戈伴奏的 marcato 与 síncopa。[Pérez 等（2023）](https://doi.org/10.36436/30283388.462) 的[风格改编研究](https://revistas.ucundinamarca.edu.co/index.php/arteycreacion/article/download/462/452) 讨论 marcato en cuatro 及突出第一、三拍的 yumba 变体。`tangoMarcato` 取基本四拍的齐奏练习，低音与和弦均在 0、4、8、12 起音，省略力度变化、拖拍及切分变体。

## 爪哇乐器与骨干层（44.1 补核）

- [Ishida 2008，第 479 页](https://doi.org/10.1163/22134379-90003652)（[Brill 公开版](https://brill.com/downloadpdf/journals/bki/164/4/article-p475_6.pdf)，OpenAlex 标注 CC BY-NC）。篇名依[2009 年勘误，第 127 页](https://doi.org/10.1163/22134379-90003645)为 *The texture of Central Javanese gamelan music; From prenotation to notation*。pélog 七音依次为 panunggul、gulu、dada、pélog、lima、nem、barang。供 pathet lima 和 nem 使用的 gendèr 或 gambang 具有第 1、2、3、5、6 音，供 barang 使用的另一件乐器具有第 2、3、5、6、7 音。作者另述曲调有时经过其余两音。`JavaCycle.instrument` 检查同一件乐器的可奏键。`measured` 将序号配给 [Ellis 表 M0408](../../Math/Global/Sources.md) 的实测音分，配法由库指定。
- [Heins（1970）第 114 页注 22](https://doi.org/10.2307/3350625) 所举片段的一锣四段见[项目来源表](../../PLAN4-Sources.md)。`JavaCycle.Gongan` 取四段任意正整数长度，累计点包含首末边界。`skeleton`、`kenong_origin`、`extra` 依库内统一细分规则检验 balungan 骨干层、原段界的唯一来源和新增分点。

## 领答、双手互锁与指位（44.2 补核）

[合并领答](MergedResponse.lean)只保留合奏中出现过的击点。`unique_merged` 先检验领句是否包含在观测内，再从许可延迟中筛出既覆盖新增击点又不引入观测外击点的回答。`masked` 在周期 3、领句为 0 和 1 时给出两个不同回答，合并后均覆盖全部三拍。

- [VoiceCycles](VoiceCycles.lean) 的 `Timeline` 取上列西非时间线型，给每一击配周期 12 的网格，与周期 3、2 的脉冲共用原点，应用 [LayerFamily](../../Math/Meter/LayerFamily.lean)。`Response` 另取有标签的多个声部，在任意允许的移位向量集合上比较起音。`ambiguous` 用规则主拍和七击钟型构造对照领句。`Aka` 取上述 Fürniss 图 5.3 至 5.6 的低声部变体 a 第 7 至 12 拍，主声部只固定第 1 拍发声、第 12 拍休止。使 `labels` 中交换成立的其余起音是推导结果。
- [Tony Perman 2020，第 64 至 65 页图 3、4](https://doi.org/10.1515/sem-2018-0057)（[公开版](https://www.degruyter.com/document/doi/10.1515/sem-2018-0057/pdf)，CC BY 4.0）列 Shumba 根音序号 `351361462457`。kushaura 低音在拍上，kutsinhira 低音在后一脉冲。`Shumba.origin` 保留根音顺序，`bass` 把两组低音单独取成六格等距起点，忽略微时差。
- [Lewis Peterman 2010，Mudra 25(3)](https://doi.org/10.31091/mudra.v25i3.1560)（OpenAIRE 公开版，OpenAlex 标注 CC BY-NC-SA）。第 237 页图例 H 为 hosho 主拍。第 239 页右栏末幅 Shumba 图据 Luken Pasipamire 2004 年 7 月授曲，x 表示拨弦，Rt、Lt 各记右、左手；第 240 页左栏依次给领奏、跟奏与合奏。按领奏左手首击为零，六格内领奏左右手取 `{0,1,3,4}`、`{1,3,5}`，跟奏左右手取 `{1,2,4,5}`、`{0,2,4}`，H 行为 `{1,4}`。`page239`、`periods`、`recover` 检验双手周期与互锁。`right_phase` 把领奏整体移三格与 `Ensembles.shumba` 的偶数格右手比较；固定 H 行后主拍交点不同。
- [Retta 等，导言](https://doi.org/10.1371/journal.pone.0284560) 列四种 kiñit：Tizita、Bati、Ambassel、Anchi-hoye。[Emiru 等 2025](https://doi.org/10.3934/aci.2025007)（CC BY 4.0）第 95 页列四类，第 98 页表 2 将录音分成六类。`Bagana.table` 中 Bati 与 Ambassel 的五音表仍需外给；录音标签只用于核对名称。
- [Conklin 与 Weisser，第 16.2 节表 16.2](https://doi.org/10.1007/978-3-319-25931-4_16) 按 bagana 指号 1 至 5 列最接近的平均律音。tezeta 为 E2 或 F2、C2、D2、A2、G2，anchihoye 为 F2、C2、D♭2、A2、G♭2。实际调律为非均分音程。`Bagana` 取 C2 为零，将文中 tezeta 上行指序 `[2,3,1,5,4]` 改为零起算；对另一表取同一指序是库内比较。表中六条发声弦依次为 1、3、4、6、8、10，第 3、4 弦同指同音。该章开放授权待核。
- [Sinshaw 2020，SH-2019-594](https://doi.org/10.18535/ijsrm/v8i01.sh02)（[期刊公开版](https://ijsrm.in/index.php/ijsrm/article/download/2493/1969)，OpenAlex 标注 CC BY）页首另列六弦 krar 的 tizita 为 C、D、E、G、A、高八度 C。`krar` 仅比较音级。该页 begena 条目另述第 3、4 弦由食指弹奏。

## 双人呼吸与音节配音（44.4 补核）

双人呼吸的交替可以按个人发声次数计，也可以按共同时间格计。比较两节歌辞时，旋律展平后的音列相同仍允许不同音节划分。这两组判据分别保留时间和配词边界。

- [Bagemihl 1988，标题和摘要](https://doi.org/10.1017/S0008413100012640) 给 Inuit 的 katajjait（单数 katajjaq）一名。[Stévance 2015，第 5 段](https://doi.org/10.4000/itineraires.2765)（[公开版](https://journals.openedition.org/itineraires/pdf/2765)，OpenAlex 标注 CC BY-NC-ND）转引 Cavanagh 1976 第 44 至 45 页的 “patterns of inhalation and exhalation”。[Velička，第 9 页](https://doi.org/10.3389/fpsyg.2024.1285394) 描述两人交替。`Singing.Katajjait.Duo` 按共同时间格 i 比较气流方向，另行规定每格严格交替、双方初相、固定延迟 d、`g(i+d)=f(i)` 和整圈回到初相。每格半拍且 d=1 时，`half_beat` 要求两人第零格的初相相反。
- [Te Ara，Māori Music，第 4 页](https://teara.govt.nz/en/1966/maori-music/page-4) 的吟诵音和上下辅助音见[项目来源表](../../PLAN4-Sources.md)。`Singing.Waiata.Group` 给每个音节一个起音和任意多个后续音。`fits_iff`、`stanza` 仅涉及保持文本次序、连续非空分组的配音假设；`Same` 保留全部重复音，忽略时值和音节边界。`changed_syllables` 为合成例。
- [Grey（1855）第 329 页第一例](../../PLAN4-Waiata.md#第一例的逐音配词)首两小节依 Davies 谱下歌词和弧线分组。每音配正整数格数，[WaiataDavies](WaiataDavies.lean) 的 `score_iff` 按组长恢复相对音高与时值。`opening` 检验原谱，`cut_matters`、`duration_matters` 各改变一个条件。蓝图 `thm:waiata-davies`。
- [waiata 改配与术语](../../PLAN4-Waiata.md)分列动作歌、旅游演出和传统吟唱。Sheehan（2017）第 215 页的 rangi 指曲调。Panther 等（2024）第 13 页举长元音占两个音拍的单音节词；语音音拍与音乐拍点分开使用。
- [Davies 所记停顿与书面分行](../../PLAN4-Waiata.md#分行与演唱停顿) 见 1855 年版第 327 页、另本转录第 241 页。[WaiataBreaks](WaiataBreaks.lean) 另设连续非空分组，`break_iff` 包含空段，`shared_iff`、`exists_iff`、`unique_iff` 判两节共用的内部停顿位置。蓝图 `thm:waiata-breaks`。
- [Williams（1957）第六版 Ī (ii)](../../PLAN4-Waiata-Text.md) 记歌行或歌节末尾的 `i`。[WaiataEnding](WaiataEnding.lean) 另设保持相对音列和前段分组。`canEnd_iff`、`last_iff`、`finalSize_iff` 比较余段重配和只分末组的条件。`example_ending` 用合成旋律，未采用 karakia 的诵念延音。蓝图 `thm:waiata-ending`。
- [Mervyn McLean（1982），The “Rule of Eight” and Text/Music Relationships in Traditional Maori Waiata](https://www.jstor.org/stable/30027844)，*Anthropological Linguistics*，仅核摘要。所选十五首符合半行八单位规则，短元音计一，长元音计二。[WaiataMetre](WaiataMetre.lean) 的 `mem_patterns`、`enumeration` 证明恰有 34 种有序长短配置。`fits`、`unbounded`、`different_cuts` 另设每元音配连续非空音组，检验八单位与音符数、旋律分组的关系。摘要未列逐音对位，`synthetic` 为合成例。蓝图 `thm:waiata-metre`、`thm:waiata-setting`、`thm:waiata-cuts`。
