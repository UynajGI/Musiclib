# 爵士、旋法与各地谱本的数据审计

从[固定快照的导入](#三个固定快照的导入)开始，使用 [world.py](../../world.py) 对照三个 Git 仓库的版本与文件摘要。复核已有结果时，可直接按下表定位原始文件，再比较 [align.py](../../align.py) 生成的事件对齐记录。其他谱本及录音的版本、输入路径和观察单位分别列在各节中。

[汇总与每个快照的提交号、路径、SHA-256](summary.json) · [南曲分区计数](qupu-sections.csv) · [导入器](../../world.py)

从[风格与各地音乐理论](../../../../Syntax/README.md)核对实例时，先区分原件记载的内容和程序据此推导的结果。三个固定快照各有一种定位方法：

1. WJD 按 `melid` 和 `eventid` 找旋律事件。核对[大三度循环](../../../../Syntax/Styles/ModernJazz.lean)时，另查第 8 至 13 小节的九个拍位与和弦标签，保留进行方向。
2. Saraga 按 `mbid` 找录音元数据。要把[拉格路径条件](../../../../Syntax/Global/Raga.lean)与具体乐句对读，还需乐句音名和时间标注。359 份元数据中有 170 份录音附乐句文件，文件存在与有可读乐句分开计数。
3. 《钦定曲谱》按卷和原行定位。`world.py` 的 130 条南曲引子样本、逐行索引的题名候选和文渊阁本页标分别核查。电子本原行保留题签、正文及注文的文字关系。

其他资料分别注明来源、版本与复算条件，见[本地原件](../../../README.md#本地原件的集成复算)。

| 材料 | 复核单位与位置 |
| --- | --- |
| 爵士与印度音乐 | [WJD 起音与标签](#对齐方法) · [Saraga 乐句与周期](#saraga-的乐句与周期标注) |
| 西亚与东南亚 | [旋法行进](#土耳其-seyir-与阿拉伯旋法路径) · [Shour 分句](#波斯-shour-的分句和音程) · [甘美兰实测](#damusc-的甘美兰乐器调律) |
| 合奏与应答 | [逐格互锁](#互锁声部古巴节奏型和鼓乐信号) · [鼓谱与版本](#八首-mandingue-鼓谱与-kuku-的两个版本) |
| 东亚谱本与演奏 | [昆曲字框](#昆曲工尺谱的字框与音符) · [古琴实演](#古琴谱面和实演标注) · [尺八](#尺八纸谱版本与琴古流数字谱) · [井间谱](#韩国正乐的井间谱与-musicxml) · [散调](#韩国散调片段) |
| 曲牌文献 | [卷号](#钦定曲谱卷级定位) · [原行](#御定曲谱逐行句韵与题签) · [页标与异文](#文渊阁本的页标目录和句读) |

## 三个固定快照的导入

在仓库根目录用 Python 3.12 和 Git 执行。首次运行 `--fetch` 从 GitHub 取缺少的固定提交，只建裸库。已有 `weimar.git`、`saraga.git`、`qupu.git` 时，将 `repos` 指向三者所在目录并省去 `--fetch` 即可离线复查。

```sh
work=$(mktemp -d)
repos="$work/repos"
python Services/Corpus/world.py "$repos" --fetch --output "$work/world" --report "$work/report"
python Services/Corpus/test_world.py --root "$repos" -v
python Services/Corpus/align.py "$repos" "$work/aligned.jsonl" --meter "$work/meter.json"
python Services/Corpus/qupu_index.py "$repos" "$work/qupu.json"
```

明细和汇总分别写入临时目录下的 `world` 和 `report`。`test_world.py` 从原始字节重算并与仓库的 CSV 和 JSON 对照。要复查逐音和弦，继续读 `aligned.jsonl`；要查原卷范围，读 `qupu.json`。`saraga.json` 只含元数据，逐句记录需另按[乐句与周期标注](#saraga-的乐句与周期标注)读取同一提交的 ZIP。以下三库的明细和节拍记录取自同次运行。请依各来源授权使用明细。

## Weimar Jazz Database

采用 [ML_Jazz 中的 WJD 镜像](https://github.com/ldriever/ML_Jazz/tree/9b725e6d936c49c19034a5afa900d250b76a8956/code/datasets)，WJD v2.1、数据库 2.2。数据库为 [ODbL](https://opendatacommons.org/licenses/odbl/1-0/)，内容为 [DbCL](https://opendatacommons.org/licenses/dbcl/1-0/)。使用或再发布派生数据库前请核对署名与相同方式共享条件。[Jazzomat 项目](https://jazzomat.hfm-weimar.de/)

校验 42,512,384 字节的 SQLite 对象后在内存中反序列化，禁用可信模式并只读查询。四张 CSV 通过 `melid` 对齐，分别给出 456 条独奏、200,809 个旋律事件、132,329 个拍点和 27,102 个 CHORD 段落，四张表均覆盖 456 条独奏。30,548 个拍点有非空和弦标记，其中 401 个写作 NC。没有对空标签向后填充。

《Giant Steps》的 `melid=222`，第 8–13 小节按拍点读出 `F-7 Bb7 Ebj7 | A-7 D7 Gj7 | Db-7 Gb7 Cbj7`。每组两小节，目标音级 E♭、G、C♭ 沿大三度上行。`Syntax.Jazz.giantSteps` 展开大三度下行循环。[ModernJazz.lean](../../../../Syntax/Styles/ModernJazz.lean) 按两个方向复用同一 `bridge`。CI 从重算的 `summary.json` 取 `weimar.giantSteps`，将九组小节号、拍位和和弦标签逐项与 `WJD.source` 核对。`melid222` 在解码后检验上行通过、下行与小节偏移失败。

### 对齐方法

[align.py](../../align.py) 将逐事件明细保存到 `"$work/aligned.jsonl"`。每首按 `eventid` 排序后从零编号。`CHORD.start/end` 取两端均含的序号区间。程序逐首核对首段从零开始、全部 26,646 个接缝相邻、末段至最后一个事件。拍点按 `onset, beatid` 另排，原库浮点秒的十进制表示转成有理数后计算结束时刻。

`beat` 保留起奏时或之前最近一拍的原标签，允许空白。`lastNonempty` 按另一项假设延用最近的非空标签，直到下一次标记，`NC` 参与更新。程序把 `section` 的和弦与 `lastNonempty` 比较：起奏时仍无可延用标记或段落标签为空计入 `unmatched`，去除首尾空白后不同计入 `conflict`，其余计入 `agree`。因此一条事件即使最近一拍空白，也可能计入 `agree`。

复核输出时，`sectionStatus` 对应段落，`beatStatus` 对应延用的标签，汇总中分别记作 `section/` 和 `active/`。要统计拍点原文的空白数，查 `direct/`。`crossed` 仅取严格位于起奏和结束之间的非空标记，含相同标签重标。每条都保留原始位置和音符身份，一个持续音可能跨过多个标记。

218 复算 `7803854` 的 200,809 个事件全部对应相同起奏标签，冲突 0，未匹配 0。18,149 个事件共跨过 18,325 个非空拍点标记。`melid=222` 共 1,127 个事件，195 个跨界。按和弦段统计可解析 161,460、未知 31,520、NC 7,829。按最近拍原文统计空白 151,286、可解析 41,066、未知 8,154、NC 303。段内经过音候选 7,587 个。

`sectionStatus` 与 `beatStatus` 分开报告空白、NC、未知、可解析。解析范围见 [FORMS](../../align.py)。9、♯11、13 仅按根音半音差提示。段内相邻两和弦音之间的同向级进给出经过音候选。跨界保留同一事件的前后身份。若该音由和弦音变为非和弦音，且下一旋律事件起点晚于本标记、早于下一个非空标记，再核对是否下行一或两个半音到和弦音。`held/stepDown` 是此条件下的延留解决候选，`gap` 保留后音起点与前音终点的有理秒差。缺少后音、重叠起音、已越过下一标签及无法解析的情况各有独立计数。分母取跨界标记次数。实奏伴奏、低音与转位在独奏库中记为未知。

`b8f364e` 逐次核对以下跨界标记。全库有 974 次符合下行解决的音程与标签条件，未另设起奏间隙的上限。

| 分类 | 全库 | `melid=222` |
| --- | ---: | ---: |
| 下行解决候选 | 974 | 28 |
| 后音在同一标签内，未满足解决条件 | 2,156 | 38 |
| 前后标签有未解析项 | 4,865 | 1 |
| 未发生和弦音到非和弦音的变化 | 10,168 | 125 |
| 后音已至下一标签或更晚 | 147 | 3 |
| 无后音 | 14 | 0 |
| 后音已在本标记或之前起奏 | 1 | 0 |
| 后音音高未知 | 0 | 0 |
| 合计 | 18,325 | 195 |

### 节拍与段落回归

同一次 `align.py` 运行通过 `--meter` 将节拍记录保存到 `"$work/meter.json"`。程序另查 `solo_info` 中的演奏者、曲名、风格、律动、拍号及平均速度。按 `beatid` 读拍点，每行检验零基行号等于小节号差乘每小节拍数加拍位减 1。`beatRows` 保留拍号原值、`form` 和 `chorus_id`。`windows` 从第一个 A1 到最后一个拍点按相邻起点构成半开窗，保留事件号，之前及末点起的音另列。`sections` 逐段统计，`contour` 从每个剩余至少十二拍的拍点取十二拍除以实际秒数，再乘 60。局部速度保留波动。末段只统计有实测右端点的窗口。

| 曲目 | 资料 | 小节 | 拍点 | 旋律音 | 首个 A1 | A1 间隔 |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| John Abercrombie，Ralph's Piano Waltz | 214，POSTBOP | 3/4 | 260 | 298 | 0 | 84 |
| John Coltrane，Giant Steps | 222，HARDBOP | 4/4 | 724 | 1,127 | 8 | 64 |

第 214 首的 A1、B1 交替出现在第 0、60、84、144、168、228 拍。第 222 首的 I1 在第 0、712 拍，11 个 A1 始于第 8 拍。按两首各自的第一个 A1 对齐，`alignedBlocks` 逐组比较十二拍的时长与起音数。相同拍数对应的实际秒数各异。两份独奏旋律的相邻事件在 10⁻⁶ 秒容差内均无重叠，实奏伴奏留空。[四重奏与赋格](../../README.md#乐章与赋格)在各自三拍和四拍小节中统计同时起奏的谱行数，四行同起分别为 426、22 处。这里的织体统计按记谱起点计算。

`b23aac1` 从首个 A1 开始，214 有 259 个完整拍窗，起音 0、1、2、3 次的窗依次为 53、130、60、16 个，覆盖 298 音。222 有 715 窗，起音 0、1、2、3、4 次的窗依次为 90、183、390、50、2 个，覆盖 1,121 音，首个 A1 前另有 6 音。两个文件在末拍点及之后都没有起音。

下表速度单位为拍每分钟。起点编号按整份拍表从零开始。首 12 拍从首个 A1 起算。`wholeBpm` 包含引子，`bpm` 只计算从 A1 到末拍点的时间。

| 独奏 | 全段 | A1 起 | 首 12 拍起音 | 首 12 拍速度 | 滑窗数 | 最低速度与起点 | 最高速度与起点 |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| 214 | 196.486482 | 196.486482 | 12 | 184.990766 | 248 | 184.990766，第 0 拍 | 206.946445，第 210 拍 |
| 222 | 290.288968 | 290.242365 | 22 | 290.654779 | 704 | 277.351222，第 490 拍 | 302.610386，第 30 拍 |

[网格定理](../../../../Math/Meter/Layers.lean)要求共同命中的时间差为两个周期最小公倍数的倍数。A1 对齐时小节每 12 拍重合，A1 间隔的最小公倍数为 1,344 拍。按两个文件的起始拍点对齐，A1 的相位为 0 和 8，按周期延续后的首次重合为第 840 拍。两种段落回归都超出观测窗。把相位 8 改为 9 时，4 不整除相位差，两者不再相交。交换两首的拍号或只错移第一个 A1 都会破坏实测行序。

[编配例](../../../../Syntax/Styles/Arrangements.lean)中吉他每六个八分音符重复，鼓组每八个重复。前三个吉他边界相对鼓组的位置为 6、4、2，第四次回到 0。二十四个八分音符的回归是周期条件，军鼓位置与定弦来自编配的风格选择。独奏分析偏好用十二拍等长组比较，段落起点取原表的 A1，二者均独立于两套音列逐音重复的假设。

## Saraga

[MTG/Saraga](https://github.com/MTG/saraga/tree/bd103295689ad11a5ed19038b7469e91b5c3c124/dataset) 按 [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/) 使用。`world.py` 只取元数据。按 POSIX 路径排序 `dataset` 下全部 JSON，对每个文件拼接 UTF-8 路径、一个零字节、原始 Git 字节的 SHA-256 二进制摘要，再对整个串做 SHA-256。文件换行转换会改变结果。

`saraga.json` 保留路径、传统、唯一 `mbid` 和两组标签数组。南印度取 `raaga/taala`，251 条中 184 条标有拉格。北印度取 `raags/taals`，108 条中 93 条标有拉格，57 条有多个塔拉标签。82 条空拉格记录都保留。这里统计元数据覆盖率，无法从标签判断录音中每个乐句是否符合某个走向。

### Saraga 的乐句与周期标注

[乐句复核](../../saraga.py)读取同一提交的 [ZIP](https://api.github.com/repos/MTG/saraga/zipball/bd103295689ad11a5ed19038b7469e91b5c3c124)。将其保存为 `$studies/saraga.zip`，选择未占用的输出目录。去掉归档顶层目录，复核 359 份 JSON 的原摘要，再按相同方法核对 `dataset/` 下的全部 `.txt` 和 `.json`，合并 SHA-256 为 `557d1e8c9cdafa13f33a43c69513db2a0d19e1b12fd837e1187385def898137a`。

```sh
python Services/Corpus/saraga.py "$studies/saraga.zip" "$work/saraga"
python Services/Corpus/test_saraga.py --archive "$studies/saraga.zip" -v
```

[许可](https://github.com/MTG/saraga/blob/bd103295689ad11a5ed19038b7469e91b5c3c124/LICENSE.md)覆盖录音、人工与自动标注。[贡献者名单](https://github.com/MTG/saraga/blob/bd103295689ad11a5ed19038b7469e91b5c3c124/contributors.md#L5)列 Vignesh Ishwar、Kaustuv Kanti Ganguli 协助标注。[文件说明](https://github.com/MTG/saraga/blob/bd103295689ad11a5ed19038b7469e91b5c3c124/docs/organization.md#L61-L78)将 `mphrases-manual.txt` 的四列定义为起始秒数、标志、持续秒数和音名串。标志 1 表示该录音的代表性乐句，2 表示该拉格的代表性乐句，同时代表该录音。其余标志保留原文，含 8 个 `0.5` 和 1 个 `1.05`。3 行缺音名。逐行转写者和逐音音分未给出，保留空值。

`recordings.jsonl` 每条含源文件、MBID、传统、原拉格与塔拉列表、`ctonic.txt` 的定调频率（Hz）、乐句及 `sama-manual.txt` 的周期起点。文件缺失记 `null`，文件存在而无记录记空列表。原行号从 1 起，原小数按有理秒计算。以相邻的两个 sama 为一个周期，乐句与周期均取左闭右开区间。`startCycle` 和 `endCycle` 分别指首个、最后一个占用的周期，列出两端标记行、起止时刻在相应周期中的秒数偏移及所占比例。句尾恰在周期起点时，末周期的比例为 1。`crossed` 仅列严格落在句内的标记行。标记范围外的端点不外推。

218 从原件独立核对两组记录。共 170 份乐句文件、216 份周期文件、305 份定调文件。每条有乐句的记录均有定调。南印度定调文件实有 197 份，[说明表](https://github.com/MTG/saraga/blob/bd103295689ad11a5ed19038b7469e91b5c3c124/docs/organization.md#L22)列 249 份。下表的两类文件均指乐句与周期标注。

`withBoth` 统计两类文件均存在的录音，`withBothNonempty` 要求两类文件都有记录。`phraseSamaFiles` 按乐句、周期的次序列出非空、空、缺失的组合。南印度两类文件均存在的录音中，2 份仅周期为空，15 份仅乐句为空，2 份两者皆空。

| 传统 | 录音 | 有乐句文件 | 两类文件齐备 | 两类均非空 | 周期起点 | 乐句 | 完整单周期 | 完整跨周期 | 首标记前起句 | 末标记起或更晚起句 | 无周期标记 | 句尾越界 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Carnatic | 251 | 117 | 117 | 98 | 16,882 | 1,474 | 633 | 520 | 286 | 30 | 5 | 0 |
| Hindustani | 108 | 53 | 53 | 53 | 11,263 | 3,100 | 1,982 | 462 | 608 | 46 | 0 | 2 |

[Omkar Dadarkar 的 Raag Bhimpalasi](https://github.com/MTG/saraga/tree/bd103295689ad11a5ed19038b7469e91b5c3c124/dataset/hindustani/Raag%20Bhimpalasi%20%26%20Multani%20by%20Omkar%20Dadarkar/Raag%20Bhimpalasi) 的 MBID 为 `bcb1c58d-e3f1-4fb7-a026-7d5a56c59107`。定调 155.563492 Hz。原拉格名为 Bhimapalās，塔拉列 Jhaptāl 与 Tīntāl，保留录音级两项标签。乐句第 11 行 `nSm` 始于 286.696780045 秒，持续 4.969070294 秒，跨过周期表第 3 行的 286.752 秒。第 12 行 `mgRS` 始于 292.408888888 秒，持续 2.948934240 秒，位于第 3、4 行的 286.752 至 295.483 秒之间。两行标志均为 0。测试逐句回读标记及时间坐标，并检查篡改归档内容、颠倒周期顺序和句尾恰好到达周期边界的情况。

## 土耳其 seyir 与阿拉伯旋法路径

[复核程序](../../modal_paths.py)分别读取 [SymbTr 固定版本的 txt 目录](https://github.com/MTG/SymbTr/tree/246bbe362ef17cf9d200b5296e06473f29768be3/txt)与 [DiArMaqAr 固定版本的 data 目录](https://github.com/Music-Intelligence-Lab/DiArMaqAr/tree/f05803941445fb110fe61f2cd5a59d26bd90cf1a/data)。把下表五份乐谱和 `maqamat.json`、`sources.json`、`ajnas.json` 按原文件名存入同一外部目录 `$sources`。SymbTr 按 CC BY-NC-SA 4.0 使用。DiArMaqAr 的再分发许可待核，原件及逐步明细仅在研究环境中读取。`SCORES` 与 `TABLES` 逐件固定 SHA-256。

```sh
python Services/Corpus/modal_paths.py "$sources" "$work/modal"
python Services/Corpus/test_modal_paths.py --sources "$sources" -v
```

`scores.jsonl` 的原文件行号从 1 起。`Kod=51` 的 `Soz1` 给出 usul，`Pay/Payda` 为拍号。随后每个 `Kod=9` 的 `Pay/Payda` 按全音符比例累加，`Offset` 与该事件终点除以小节长度相核，容差为十亿分之一小节。保留 `Sira`、`Nota53`、`NotaAE`、`Koma53`、`KomaAE`、`Ms` 和原偏移。`Es` 计入时长，末音取最后一个发声音。`Ms` 是谱面字段，未据此推断录音起点。

| 文件 | 事件 | 休止 | 全音符总时值 | 末音原行 | 末音时值 | 末音 Koma53 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `acem--seyir--sofyan--1--erol_bingol.txt` | 100 | 1 | 16 | 101 | 3/4 | 305 |
| `acem--seyir--sofyan--1--sefik_gurmeric.txt` | 101 | 2 | 16 | 103 | 1/2 | 305 |
| `rast--seyir--duyek--1--sefik_gurmeric.txt` | 106 | 6 | 16 | 108 | 1 | 296 |
| `rast--seyir--semai--1--rauf_yekta.txt` | 75 | 6 | 24 | 76 | 1/2 | 296 |
| `rast--seyir--senginsemai--1--erol_bingol.txt` | 85 | 0 | 12 | 87 | 1/2 | 296 |

两份 Acem 为同类的不同曲目，最后三个发声音的 `Koma53` 依次为 312、305、305。三份 Rast 以 Sol4 的 296 为参照，差值模 53 后落在第 17 格的事件依次有 20、9、14 个，第 16 格均为零。`summary.json` 保留相应原行号。这组数值仅描述三份谱的记法。

`paths.jsonl` 按原数组顺序保留一基序号、`id`、`idName`、来源与页码。145 条 maqam 中 134 条含 `suyur`，共 193 条路径。1,582 个步骤含 `note` 604、`jins` 559、`direction` 335、`maqam` 84。逐步保留 `type`、`value`、`startingNote` 和 `direction`。`jins` 与 `maqam` 的 `value` 按对应表的 `id` 核对，涉及 44 条 jins 及 145 条 maqam 的索引，来源另查 19 条 `sources`。有 1 个 `maqam` 步骤缺起音，保留空值。

按路径自身的 `sourceId`、`page` 对照所属 maqam 的 `sourcePageReferences`，129 条同源同页，9 条同源但页码字符串不同，55 条在所属条目的参考列表中缺该来源。maqam 与 jins 的参考列表分别有 62、4 条复合页码，照录原字段。`maqam_rast` 的 `alshawwa_1946` 第 42 页、`alsabbagh_1954` 第 24 页、`alhilu_1961` 第 107 页依次为 6、4、13 步。第二条路径的来源缺于所属条目的参考列表。程序列出三对路径最早不同的序号和字段。上述页码来自数据表，原书逐页核对待补。两种传统的原术语及本库练习分别保留。

## 波斯 Shour 的分句和音程

将 [Persian_Music_Shour](https://github.com/kakakeyvan/Persian_Music_Shour/tree/44f378b955cf755f8fed89cbff29a52b97054e4b) 根目录十份 CSV 按原名前两位存为 `$sources/shour01.csv` 至 `shour10.csv`。按文件名排序，依次拼接 UTF-8 文件名、一个零字节和文件内容的 SHA-256 原始字节，再取 SHA-256，结果为 `8e1efb45a134bd511948a36bf4023982f104c167cafbbf0c6f5460c52c3322de`。原件再分发许可未明，保留原名、原行号与派生统计。下列命令同时读取下一节的 DaMuSc 表。

```sh
python Services/Corpus/shour_damusc.py "$sources" "$work/tunings"
python Services/Corpus/test_shour_damusc.py --sources "$sources" -v
```

[导入器](../../shour_damusc.py)按列名读取，保留第 7 份的空格列名和第 10 份的列次序。`shour.json` 按曲列出左右括号、嵌套深度、配对与缺值。左右括号各 77 个，配成 76 对。第 6 曲第 145 行 `]` 与第 10 曲第 2 行 `[` 各自孤立。1,627 个具名音中 4 个缺 MIDI、790 个缺 `Bend`、14 个缺 `Intervals`。跳过 121 个空行和 6 个非空无名行，遇括号或缺 MIDI 清除前音。

以四分之一全音为一格，假定 `Ak`、`Dk` 比所列 MIDI 高一格，其余用 MIDI 的两倍。`Bend` 仅作字段缺值核查。相邻模型音高差与 `Intervals` 共可比 1,552 次，一致 1,548 次。按计算值和原值的次序，四处差异为 Ouj 第 122 行 −4 与 0，Molla Nazi 第 98 行 −3 与 −6，Naghmehye avval 第 242 行 3 与 4、第 244 行 −3 与 −4。该比较限于上述 Shour 谱，Čahārgāh 及其他传统各需相应的独立谱例。

## DaMuSc 的甘美兰乐器调律

[DaMuSc 固定版本](https://github.com/jomimc/DaMuSc/tree/9a4589b99d229691fbefd99b4174e39814789a16)数据库采用 CC BY 4.0，第三方原始资料另计。将 `Data/measured_scales.csv`、`Metadata/sources.csv` 以各自文件名存入 `$sources`。SHA-256 分别为 `b697a951f603283eb876a72efda308380c96a8be33cb738bfd79a053b3f4f755`、`eefe4598a5d73c07066a6f85736c25fed22b16bfde55f1e9390c005d3aaf2b4d`。

434 条测量、60 条出处中，`Culture` 恰为 `Gamelan` 的 68 条来自 7 个出处，全部是乐器测量，`Octave_modified` 均为 N，`Reduced_scale` 为 Y 和 N 的各有 55 和 13 条。`damusc.json` 通过 `RefID` 连接两表，保留乐器、别名和原 `Tonic` 字符串。将原表起点记作 0，按原音程累加，保留末端总音分。含 4、5、7、9、17、24、25 个音程的记录依次有 1、35、26、2、2、1、1 条。

[库内调律](../../../../Math/Global/Gamelan.lean#L18-L27)的 M0404 和 M0408 均出自 `RefID=3`，Ellis（1885）*On the Musical Scales of Various Nations*。原表乐器分别拼作 `Gambang and Saron and Slentem`、`Gamband and Bonang and Saron`。[对照算例](../../../../Syntax/Traditions/Performance.lean#L144-L149)将末端之前的各累计值减去等距参照。M0404 按每格 240 音分得 `[0,−12,4,8,0]`，M0408 按每格 171 音分得 `[0,−34,104,62,3,−35,72]`。调律表不含互锁声部的起音信息。

## 互锁声部、古巴节奏型和鼓乐信号

将以下六份固定版本的原件按文件名放在 `$sources`。原件的再分发许可未取得，仓库仅提供[派生统计与解析程序](../../rhythm_scores.py)。程序校验六个 SHA-256 后读取指定行及活动标签，不运行来源程序。击点从 0 编号，行号从 1 编号。

```sh
python Services/Corpus/rhythm_scores.py "$sources" "$work/rhythm.json"
python Services/Corpus/test_rhythm_scores.py --sources "$sources" -v
```

[kotekan_intro.ly](https://github.com/hsinhaoyu/kotekan/blob/278f398fd51372c362aaeeab0ec7767a7ab96d7e/kotekan_intro.ly#L200-L227)第 200–212、214–227 行的 `polos` 和 `sangsih` 两段分别保留原音名、撇号和时值。按十六分音符计，每部 32 格，起音分别有 22 和 23 个。延音仅计首格。两部没有同时缺少起音的格子，2、5、8、11、13、15、16、17、18、21、24、27、30 格同时起音，违反 [Complementary 的互斥条件](../../../../Math/Global/Gamelan.lean#L52-L57)。谱面未与 DaMuSc 的乐器测量关联。

[site/js/patterns.js](https://github.com/rootsofsalsa/afrocuban-metronome/blob/720225f2e49c7616a96b58462160a61ff189f6e8/site/js/patterns.js#L11-L19)第 11–19 行给出九种节奏型，依次有 5、7、5、5、7、7、10、11、7 个击点，后三种另核对左右手和双击标记。`tresdos` 与 `dostres` 分别符合本库 [son、rumba](../../../../Syntax/Traditions/Clave.lean#L7-L19) 的起音集合，第三击分别在 6 和 7。把 `son` 在 16 格周期上移 8 格得到 `[2,4,8,11,14]`，与原标 `Clave Dos Tres` 的落点不同。保留教材名称。

[DjembeRhythms](https://github.com/roelstappers/DjembeRhythms/tree/725aa44cfb9d09d5dc6ad74326465af4fac0e3c6) 根目录 `Kuku.html`、`Sunu.html`、`Yankadi.html`、`Macrou.html` 各有 3、2、2、1 条活动的 `djembe-rhythm`。前三份 `Signal` 从 `0m` 开始，循环鼓声分别在 `2m`、`4m`、`4m` 进入，`bpb` 依次为 4、4、3。Macrou 的信号在注释内，鼓声从 `0m` 开始。

按 [dom.js 的节拍和调度参数](https://github.com/roelstappers/DjembeRhythms/blob/725aa44cfb9d09d5dc6ad74326465af4fac0e3c6/dom.js#L188-L202)，本次比较取每拍两格，每个非连字符记一次击点。以信号时长为半周期，后半段按 `loop` 重复鼓声，前后合计对应 [WestAfrica.echo](../../../../Syntax/Traditions/WestAfrica.lean#L53-L59) 的 12 个单位。前三份半周期各有 16、32、24 格，信号有 9、13、15 个击点。Kuku 两个声部的后半段各有 8、12 击，Sunu 有 22 击，Yankadi 有 14 击。四次比较均不满足严格的半周期平移。`missing` 和 `extra` 给出缺失和新增的绝对格号。材料记录入奏信号与伴奏谱式，未给出领唱、答句音高、演出录音或地域归属。

## 八首 mandingue 鼓谱与 Kuku 的两个版本

将 [cercle 的 lib/rhythms.lua](https://github.com/pinktentacle/cercle/blob/34c39d62e1b68c4ec7e6a8d16e741d4343dad4c7/lib/rhythms.lua#L4-L135) 存为 `$sources/rhythms.lua`。该库采用 MIT 许可，原件 SHA-256 为 `3932b9c7a40c9f0543781ff82a7e2c3421f424c31ffd655ea9a643f708233d88`。另用上一节的 `Kuku.html`。[程序](../../cercle.py)按原行读字符串，不执行 Lua。

```sh
python Services/Corpus/cercle.py "$sources" "$work/cercle.json"
python Services/Corpus/test_cercle.py --sources "$sources" -v
```

[曲目表](https://github.com/pinktentacle/cercle/blob/34c39d62e1b68c4ec7e6a8d16e741d4343dad4c7/README.md#L227-L234)及[来源表](https://github.com/pinktentacle/cercle/blob/34c39d62e1b68c4ec7e6a8d16e741d4343dad4c7/README.md#L259-L264)将 S1–S4 对应到 Paul Nas、Michael Pluznick、Upbeat Studio、B. Michael Williams。`origin`、`src`、`conf` 取谱本自列的地域、参考编号和置信度。按[入奏和循环次序](https://github.com/pinktentacle/cercle/blob/34c39d62e1b68c4ec7e6a8d16e741d4343dad4c7/cercle.lua#L723-L731)比较 `call` 与随后同长的 `djembe1`、`djembe2`，排除中途的 `brk_call`。B、T、S 分别为低音、普通音和拍击音，`f` 保留为装饰性双击，按一个起音格计。4/4 每拍四格，12/8 每拍三格。Sorsonet 以两次 12 格循环对应 24 格领奏。

按 Kuku、Kassa、Djole、Diansa、Soli rapide、Mendiani、Tiriba、Sorsonet 的顺序，后半周期各声部的起音集合与领奏平移后的对称差大小依次为 `(6,10)`、`(6,6)`、`(11,7)`、`(7,7)`、`(1,5)`、`(6,2)`、`(4,4)`、`(11,11)`。16 次均不满足严格模仿。各项缺击和新增击点在 `comparisons` 内。

cercle 第 26 行将 Kuku 记为 Manian (Konianke)，地域为几内亚森林地区和科特迪瓦。第 28、30、31 行与另一版本 `Kuku.html` 第 37、39、40 行按 16 格对齐，只比较次序。统一大小写、空格和休止符后，两个伴奏声部的符号分别一致，入奏信号的起音集合仅在第 11 格不同，符号在第 0、10、11、12 格不同。地域记录仅属于 cercle 这一版，实时时值仍按各自谱本读取。

## 昆曲工尺谱的字框与音符

[Jade Dragon Transcriber](https://github.com/Kellyyzy888/Jade_Dragon_Transcriber/tree/ff219df0244a2b0b8f79eebb23ef3ecb9a495842) 的 `lyric_dataset/images/val/107.jpg`、`demo_lyrics/107.json`、`outputs/dual_yolo/107/107.alignment.json` 和同目录 `107.musicxml` 依次存为 `$sources` 下的 `107.jpg`、`107_gold.json`、`107_alignment.json`、`107.musicxml`。下列命令还需要下一节的尺八文件及 Poppler 的 `pdftotext`。两库原谱的再分发许可未明，原件在外部提供，[程序](../../east_asia.py)列出 SHA-256 并导出核查结果。

```sh
python Services/Corpus/east_asia.py "$sources" "$work/east-asia.json"
python Services/Corpus/test_east_asia.py --sources "$sources" -v
```

[标注说明](https://github.com/Kellyyzy888/Jade_Dragon_Transcriber/blob/ff219df0244a2b0b8f79eebb23ef3ecb9a495842/LABELING.md)与字表 `_source` 标明 Lilu Qupu 第 107 页经 YOLO 和视觉语言模型初标、人工订字。作者记录初标的 41 个检测框中 40 个正确，另漏 6 个字。漏字位置未列。页图为 1,653 × 2,338 像素，按原坐标四元组一一匹配，订字表与对齐表的 41 个字框、文字完全相同，原数组次序分别保留。对齐表第 16 条「而」没有对应音符。

对齐表的 89 个音高标签逐个对应 XML 音高，40 个起字和 49 个延长分别核对歌词及 `syllabic`、`extend`，曲末另有 3 个休止。每个事件保留图框和小节内序号。人工订字与导出音高的证据分开记录。XML 和音高标签同源，此页与《钦定曲谱》的卷级条目尚无页码对应。

## 古琴谱面和实演标注

Yu-Fen Huang、Jeng-I Liang、I-Chieh Wei、Li Su 的 [ISMIR 2020 论文](https://doi.org/10.5281/zenodo.4245377)介绍 GQ39。[作者仓库](https://github.com/yufenhuang/Guqin-dataset/tree/f5370f70073f501fc29f87490f30f81e8408fee9)的 README 第 23–32 行列出十首琴曲的演奏者、谱段数、录音段数及唱片出处。核对使用 README 与原始工作簿。作者注明 1960–1990 年间的录音受版权保护，未公开音频。仓库未列再分发许可，压缩包和逐格结果保留在外部。

将该提交的 [GitHub zipball](https://api.github.com/repos/yufenhuang/Guqin-dataset/zipball/f5370f70073f501fc29f87490f30f81e8408fee9) 存为 `$sources/GQ39.zip`。[程序](../../guqin.py)校验 ZIP 注释中的提交号及整包 SHA-256 `c04ff7f60d0a67e9124c9631b6f75bc4888cc58cbfa1b446e3ff7997dbfbe0c6`。按包内路径排序，仅取 72 份 `.xlsx`，逐份拼接去掉首层目录的 UTF-8 路径、一个零字节及原文件字节，合计 SHA-256 `6c175cb395328d38be343db76192c41f507df55d85071d40661fa894774ea3ad`。

```sh
python Services/Corpus/guqin.py "$sources/GQ39.zip" "$work/guqin.json"
python Services/Corpus/test_guqin.py --archive "$sources/GQ39.zip" -v
```

`0_piecelist.xlsx` 表 1 的 A–G 列保留片段号、调式、宫音、起止时间、音数和宫音编号，表 2 的 A1–A10 保留曲名与演奏者原文。各标注表从第二行起取 E 列有值的行，文件名、工作表序号、原行号、表头和原值随行可查，空白单元格记 `null`。

| 对象 | 工作簿数 | 音数 | 核对字段 |
| --- | ---: | ---: | --- |
| 原谱表 1 | 32 | 1,929 | E、F 为音级与音区，H–M 为弦、徽位、左右手指、右手技法和左手音高技法。N 按表头分实演音高技法和音色技法。 |
| 演奏簿表 1 | 39 | 2,344 | 以曲名代码、B2 段号和音数筛选原谱，逐行核对 E、F。 |
| 演奏簿表 2 | 39 | 2,303 | 各段音数均合 `n_note`。G 为谱面起音，H 为左手音高技法，I、J 为实演起音与音高。K 多为时值，`ciou02`、`jiou04` 为 `contour`。`guan01` 的 I、K 保留 `noset`、`duraion` 原拼写。 |

31 个谱段中《憶故人》末段有两种调式标注。`yi07` 与 `yi07_modulation` 的 E、F 全同，与 `yi07_originalmode` 有 65 行不同。《玉樓春曉》`yu06` 无等长单段，依次拼接 `yu03` 的 49 音和 `yu04` 的 5 音，54 行的 E–M 全同。其余 37 段各有唯一候选，E、F 全同。

演奏簿的两表有 27 段等长，其中仅 `yu01` 和 `yu04` 共 56 音的 E、F、G 逐行全同。`differencesEFG` 在等长时记录同序比较的异列和两端行号，其余 12 段记 `null`。此处核对作者标注，逐音的实演动作和音频测量留待原录音复查。

## 尺八纸谱版本与琴古流数字谱

[shakuhachi-ro 固定版本](https://github.com/chrisrauh/shakuhachi-ro/tree/7d132c59d0c838fac1cea69127e3a82e60719039/reference)的 `honkyoku-scores/Kyorei.pdf`、`honkyoku-scores/Choshi.pdf` 及 `score-data` 下的 `kojo-no-tsuki.json`、`kuroda-bushi.json`、`sakura-sakura.json`、`shika-no-tone.json`、`tsuru-no-sugomori.json` 按原文件名存入 `$sources`。五份 JSON 按 Shour 同一算法计算的汇总摘要为 `5b010eceebc63cb380567b020ff19e9f5189322ae3447e2187210c1010787400`。

两份 PDF 各两页，按 `pdftotext -layout` 文本的页、行、列定位带圈编号 ① 至 ⑲，各曲按同号对读。四页均注明神如道原谱、普大寺所傳与倉橋容堂記。《虚鈴》第一页记 2022/2/15，第二页记 2022/2/16 并标都山譜。《調子》第一页记 February 2024 和 January 2026，第二页仅有 February 2024。纸谱对读限于题签、编号和页脚，调弦及装饰留空。

五份独立数字谱的 `style` 均为 `kinko`，按上述顺序各有 44、43、43、35、38 条事件。后两份分别有 4 和 3 个休止，`shika-no-tone` 有一处 `chu-meri`。逐文件保留题名、作曲者原字段、谱字、音区、时值与变音。五份数字谱曲目各异，和两份纸谱分别列出。

## 韩国正乐的井间谱与 MusicXML

[Jeongganbo_dataset 固定版本](https://github.com/danbinaerinHan/Jeongganbo_dataset/tree/def967175be081b679a4c32307becf6a2dca92ce)的[使用说明](https://github.com/danbinaerinHan/Jeongganbo_dataset/blob/def967175be081b679a4c32307becf6a2dca92ce/index.html#L493-L501)允许研究使用并要求引用。Danbinaerin Han 等，[Six Dragons Fly Again: A Journey of Reviving 15th-Century Korean Court Music](https://doi.org/10.5334/tismir.286)，*Transactions of the International Society for Music Information Retrieval* 9(1)，2026。将原库根目录的 `jg_text.zip` 和 `musicxml.zip` 存入 `$sources`，SHA-256 分别为 `5e233a2cbc859cd8e5bca3fb4f7ff88ed8e756b9a2d3b987bd2ef3704a183338` 和 `7113fbe34dba631509601356606c05d18db21397fb288555d9c8906a3c27f2ff`。

```sh
python Services/Corpus/jeongganbo.py "$sources" "$work/jeongganbo"
python Services/Corpus/test_jeongganbo.py --sources "$sources" -v
```

[对读程序](../../jeongganbo.py)按同名文件匹配两种表示。按文件名下划线后各乐器的顺序取声部，另存 XML 原声部标识和名称。井间谱文本按空行分部、换行分行、竖线分格，保留各格原文、内嵌空格和 `:位置` 标记。`scores.jsonl` 的乐器、文本行、小节及小节内音符序号从 1 起。XML 逐音记录小节内起点、时值、音名及变音、休止、延音线、连奏线、`grace` 与 `ornaments`，按 `divisions` 折算为有理数四分拍。

仅在同一声部的行数和小节数相等时列出逐行候选，逐对记录格数、小节时长及每格平均四分拍数。按该声部内的众数列出比例不同的原行，并列众数全部保留。其余声部的 `alignment` 为空，`summary.json` 的 `unaligned` 列双方原数。候选只对应行与小节的位置，原符号、装饰和音高的逐音解释待核。这些材料来自同源正乐乐谱，独立演奏与下节散调录音另计。

218 从两份原件读出 91 对谱、454 个声部，12,002 行对 11,941 小节。82 对谱的全部声部行数和小节数相等，逐部相等 435 个，另 19 个保留差异。181,612 个 `note` 中含 16,717 个 `grace` 和 3,326 个休止，`ornaments` 为零。`관악영산회상 가락덜이` 的 daegeum、piri、haegeum、ajaeng 各有 10 行对 10 小节。`수제천`、`여민락`、`관악영산회상 상령산` 的首部依次为 23 行对 22 小节、224 行对 160 小节、14 行对 19 小节。测试回读原始文本与 XML，并检查声部错序、漏行和改变装饰音标记的反例。

## 韩国散调片段

[Gugak Acoustic Descriptor Corpus 1.1.0](https://doi.org/10.5281/zenodo.23156135) 的特征数据按 CC BY 4.0 使用，韩国国立国乐院源录音依 KOGL Type 1 使用。[导入器](../../gadc.py)读取两份 CSV。压缩包 `GADC_Zenodo_v1.1.0.zip` 的 MD5 为 `424b8132808cdd44bc95e2eaecdf2f3b`，SHA-256 为 `55165b9a9c96972ef5b5a10c2d265252a09a409da815fc32ad38caf97f3c95a7`。`GADC_Zenodo_v1.1.0/data/` 内 `GADC_segment_metadata_v1.1.0.csv` 和 `GADC_acoustic_descriptors_v1.1.0.csv` 各自的 SHA-256 为 `d795a3d11e787af50fa17ee6408c68603d3d3c9d0a23698e026cce8bce1c9f71` 和 `e60cd4664ff61b2a0722bc61bef34e09f21ca1a302aac7b0f942ca274f872875`。

```sh
python Services/Corpus/gadc.py "$studies/GADC_Zenodo_v1.1.0.zip" "$work/sanjo.json"
```

两表各有 8,928 个唯一的 `relative_path_segment`。保留去掉表头后一基记录号。按 `genre_level2` 取 `Sanjo`，核对细分类、片长、起音数除以声学表片长所得的密度，以另一条录音的特征作为错配反例。每段等权统计特征，并保留原速度有效标记和待复核标记。采样率 22,050 Hz，元数据时长保留到毫秒。原说明以 15 秒为目标片长，最后余段至少 8 秒时保留。`SEGFILE000049` 对应 `Gayageum-Sanjo-Gutgeori21-Eonmori__s1-001-060__seg01.wav`，长 10 秒。片段序号不用于换算原录音起点。

`c9190be` 核对散调 232 段，推断来源 221 轨，元数据合计 2,886.475 秒。两表时长最大绝对差 0.000485261 秒，起音密度逐段重算最大差为 0。速度有效标记均为 1，待复核标记均为 0。逐段等权平均的频谱质心为 2,217.021951 Hz，起音密度为 3.045374 次/秒，速度为 120.039907 拍/分，均方根幅度为 0.068439。

按原分类统计，Piri 62、Haegeum 44、Gayageum 34、Geomungo 34、Daegeum 30、Ajaeng 28。推断长短按整串计数，`Jungmori` 114、`Jungmori;Jungjungmori` 58、`Jajinmori` 25、`Gutgeori;Jungmori;Jungjungmori` 24、`Gutgeori;Eonmori` 6、`Eonmori;Jajinmori` 5。演奏者、流派、定弦、弄弦、装饰和乐句对应在本次导出中留空。[散调谱段对照](../../../../Syntax/EastAsia/Sources.md#长短周期与散调-sanjo)另有文献依据。

## 《钦定曲谱》卷级定位

[qupu_index.py](../../qupu_index.py) 核验同一原件，索引写到 `"$work/qupu.json"`。第 2 至 14 行目录另录。第 244 行起卷首，随后按卷一至末卷的固定标题行划分半开区间。逐卷统计非空行、标注行、南曲引子题名及其他待校题名。每行保留最近题名位置，变体另指向此前的正题，句、韵及其他方括注按字符列号定位。行中与工尺同形的文字只作候选。正文页码、缺页数和未校读音留空。第 2054 行《卜算子》为定位对照。逐卷文本行覆盖与纸本目录校勘分别核算。

正文首行为一基行号，卷末止于第 6,738 行。南曲引子列按既有 130 行题名定位，其余短行由程序列作待校题名。变体与有括注行可和题名重合。`missingPages` 各卷均为 `null`。

| 卷 | 首行 | 非空行 | 南曲引子 | 待校题名 | 变体 | 有括注行 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 卷首 | 244 | 42 | 0 | 3 | 0 | 2 |
| 一 | 334 | 196 | 0 | 31 | 0 | 184 |
| 二 | 732 | 235 | 0 | 42 | 0 | 219 |
| 三 | 1208 | 249 | 0 | 20 | 0 | 232 |
| 四 | 1712 | 165 | 0 | 31 | 0 | 154 |
| 五 | 2048 | 332 | 16 | 98 | 13 | 263 |
| 六 | 2718 | 278 | 17 | 83 | 11 | 202 |
| 七 | 3280 | 271 | 12 | 79 | 16 | 192 |
| 八 | 3828 | 367 | 25 | 95 | 8 | 290 |
| 九 | 4568 | 164 | 11 | 44 | 4 | 127 |
| 十 | 4902 | 196 | 7 | 68 | 10 | 146 |
| 十一 | 5300 | 192 | 10 | 58 | 3 | 153 |
| 十二 | 5690 | 393 | 24 | 121 | 14 | 292 |
| 卷末 | 6482 | 127 | 8 | 40 | 4 | 86 |

## 《御定曲谱》逐行句韵与题签

电子本第 1 行题「钦定曲谱 - (清)王奕清」，第 244 行以下卷题作「御定曲谱」。[行级索引](../../qupu_lines.py)按上表卷界处理第 244 至 6,738 行，复用已固定的 `qupu.git` 与原引子样本，在本地输出行文与定位。测试会重新从同一 Git 对象核对行号、列号、卷界及旧样本。

```sh
python Services/Corpus/qupu_lines.py "$repos" "$work/qupu-lines.json"
python Services/Corpus/test_qupu_lines.py --root "$repos" -v
```

共 3,207 个非空原行。行号和字符列号从 1 起，终列包含在内，行摘要按去掉换行符后的原行 UTF-8 字节计算。13,768 对方括注中，首字为「韵」的 8,801 对、为「句」的 2,773 对。`segments` 按这两种标记截取行内片段，保留原标记位置与句后余文起点。95 行有「又名」「一名」或「即」开头的括注，保留原文待核。私用区字符共 52 种、160 处，分布在 143 行，逐处保留码位、字符列号，未填读音、音高或印刷页码。

北曲四卷按含「其音」的 12 处独立宫调题签定位，含第 1,716 行「越调【涉调其音淘写】」。南曲仅用独占一行、前缀至多六字的「引子」「过曲」「尾声总论」作题签。卷末第 6,486 行只有「引子」，宫调留空。每卷重新定位。第 3,972 行注文末接「南吕宫过曲」，第 6,518 行《颗颗珠》正文末接「过曲」。两处单列行尾位置，后续条目暂不归入此前的独行题签。第 3,974 行「梁州序【一名梁州第七】」保留异名候选。第 4,468、4,474、4,478、4,630 行的「此系引子」「此亦引子」属于括注，另行记录。

去括注后仍有文字且原文含「【句」或「【韵」的 1,176 行，逐项关联同卷上一非空原行。上行去注后不超过 16 字且非句韵行的有 1,144 项，保留为题名候选。另有 7 项上行较长、20 项上行也是句韵行、5 项上行去注后为空。原 130 条引子样本按行号对接，例如第 6,516 行《颗颗珠》是旧样本的题名，其正文在旧开区间外的第 6,518 行。第 6,520 行《烧夜香》与第 6,522 行另成候选。所有行的校定题名字段均留空。

## 文渊阁本的页标、目录和句读

[逐卷对读](../../qupu_pages.py)复用上节 `qupu.git`。另备 Kanripo《御定曲譜》[正文与目录](https://github.com/kanripo/KR4j0089/tree/cce89c9a1c789e2ff6f07b0f3a850731013fe12d)和[图像目录](https://github.com/kanripo/KR4j0089/tree/32db2d05411a8ea061711fd6326f4251ba413685/imglist)两个固定版本对应的 ZIP。以下用 `wyg.zip` 和 `images.zip` 作文件名。转写本与页影再分发许可待核，原件及逐字输出保留在外部目录。需要 Python 3.12 和 ICU 74.2 的 `uconv`。

```sh
python Services/Corpus/qupu_pages.py "$repos" "$sources/wyg.zip" "$sources/images.zip" "$work/qupu-pages"
python Services/Corpus/test_qupu_pages.py --root "$repos" --text "$sources/wyg.zip" --images "$sources/images.zip" -v
```

程序核对 ZIP 文件摘要和注释中的提交号。正文归档取按成员路径排序的 28 个 `.txt` 和 `Readme.org`，图像目录仅取本书 `imglist` 下的 28 个 `.txt`。成员摘要按序拼接 UTF-8 文件名、一个零字节及原始内容后计算。

| 版本 | ZIP SHA-256 | 选定成员 SHA-256 |
| --- | --- | --- |
| `master` | `70bf96285166e9a4231fe77203c7ad9a7d4b6693fc75aaacb5ae475a1cdc06b7` | `bf318a8622fa3a4e2d6480f10a3a3353144adb2a32f123cfc7532858f6e36161` |
| `_data` | `4122623630405c819b8dd78800b6b0c77ac427fde356d336d40c320856c4b25e` | `a195dfb81cf253368ecfdf20961c62a89159db2526dca7251cf48aa2001eb275` |

`index.json` 对照总目、凡例、卷首和卷一至末卷的分卷目录与正文，共 29 项。逐文件按原行列登记 1,028 个页标。其中 1,027 个常规页标对应图像文件名。`023-2a` 和 `023-3a` 分别指向 `0599a.png`、`0599c.png`，中间《憶秦娥》题签后有异形页标 `WYG_WYG1496-0599b`，图像目录未收这一条。按图像编号与后缀 a 至 d 排序，从 `0395a` 到 `0656d` 共 21 个编号未列。未查阅页影，原书缺页数留空。

`volume-00.json` 至 `volume-13.json` 依次为卷首、卷一至十二和卷末。每卷保留旧本目录行、文渊阁本目录片段、正文原字及其页标。原始行、列从 1 起。压缩文本的偏移从 0 起，区间左闭右开。旧本逐行去空白，文渊阁本从首个页标起去掉页标、`¶` 和空白。14 卷正文共有 4,040 个不同字符，按码位排序逐字用 `Traditional-Simplified` 转换。原字和转换字逐对拼接的 UTF-8 文本 SHA-256 为 `cd6ef38e44f8f779f5a26a1f466708a9590b5871d2b1733c94404b3b1448f428`。最后仅在匹配时将圆括号换成 `【】`。

`SequenceMatcher` 按卷比较，关闭 `autojunk`。旧本 150,126 字，文渊阁本 150,857 字，转换后有 148,502 对匹配位置。`toWyg`、`toLegacy` 按字符互指，未匹配处留空。`changes` 逐段保留增删改两端的原字及出处。3,207 行均有匹配，2,230 行的每个字符都有对应位置，位置可以不连续。旧 130 条样本有 123 行全部字符匹配。1,176 条句韵行每行至少四分之三的字符有对应位置。私用区字符在同行左右两字都匹配且目标之间恰隔一字时，列出中间原字作备选，共 121 处。34 个编码分别只有一种备选，校定读音仍留空。

文渊阁本单层圆括注首字为「韻」的有 8,812 处，「句」有 2,776 处。正文文件 025 的偏移 628 处在「琵琶記」后多一个右括号。两本各自保留全部标记，只按已匹配的标记首字建立关联。卷首、一至四、七、九至十一的句韵类别序列相同。下表列其余五卷的标记数。

| 卷 | 文渊阁本 | 旧本 |
| --- | ---: | ---: |
| 五 | 1,167 | 1,165 |
| 六 | 1,067 | 1,066 |
| 八 | 1,198 | 1,197 |
| 十二 | 1,462 | 1,463 |
| 末 | 719 | 708 |

卷五目录 `010-2b` 第 64 行和正文 `011-16b` 第 436–441 行的《皁羅袍》对应旧本第 2,318、2,320 行。这里陈大声散曲起句为「翠被今宵寒重」。[《牡丹亭》两传本](../../../../Syntax/EastAsia/Sources.md#工尺谱-gongche)的「工工」「合四」所配唱词为「原来」。同曲牌的两段唱词不同，旧本音高保持空值。昆曲与粤曲教学表中的「乙」另有上方七级、下方七级两种音区读法。

## 《钦定曲谱》南曲引子

采用 [dooshu/shu 的 cn/1205.txt](https://github.com/dooshu/shu/blob/27c53a52e3fff7b1c9dfcef5bd8b7629b358494d/cn/1205.txt)，原始文件 469,974 字节。古籍原作已进入公版，电子整理本的再分发许可未核实，仓库仅附分区统计。

在十个开区间里按从 1 开始的行号提取题名，含卷末。题名限 1–6 字，可有前后方头括号注，排除含 `【韵` 和 `【句` 的行。`qupu.csv` 保留分区标题、原行号、题名和变体标记。遇到“又”“又一体”沿用同区上条题名。总计 130 个条目，其中 6 个变体。这个数字按条目计，不能当成不同曲牌的总数。
