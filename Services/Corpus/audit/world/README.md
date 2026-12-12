# 三份语料可以回答什么问题

[汇总与每个快照的提交号、路径、SHA-256](summary.json) · [南曲分区计数](qupu-sections.csv) · [导入器](../../world.py)

在仓库根目录用 Python 3.12 和 Git 执行。首次运行 `--fetch` 从 GitHub 取缺少的固定提交，只建裸库。已有相同名字的 `weimar.git`、`saraga.git`、`qupu.git` 时，把两处 `Services/Corpus/data/repos` 换成所在目录即可离线复查。

```sh
python Services/Corpus/world.py Services/Corpus/data/repos --fetch
python Services/Corpus/test_world.py --root Services/Corpus/data/repos -v
```

明细默认写到 Git 忽略的 `Services/Corpus/data/world/`。用 `--output` 改明细目录，`--report` 改汇总目录。第二条命令从原始字节重算并与仓库的 CSV 和 JSON 对照。请依各来源授权使用明细。

## Weimar Jazz Database

采用 [ML_Jazz 中的 WJD 镜像](https://github.com/ldriever/ML_Jazz/tree/9b725e6d936c49c19034a5afa900d250b76a8956/code/datasets)，WJD v2.1、数据库 2.2。数据库为 [ODbL](https://opendatacommons.org/licenses/odbl/1-0/)，内容为 [DbCL](https://opendatacommons.org/licenses/dbcl/1-0/)。使用或再发布派生数据库前请核对署名与相同方式共享条件。[Jazzomat 项目](https://jazzomat.hfm-weimar.de/)

校验 42,512,384 字节的 SQLite 对象后在内存中反序列化，禁用可信模式并只读查询。四张 CSV 通过 `melid` 对齐，分别给出 456 条独奏、200,809 个旋律事件、132,329 个拍点和 27,102 个 CHORD 段落，四张表均覆盖 456 条独奏。30,548 个拍点有非空和弦标记，其中 401 个写作 NC。没有对空标签向后填充。

《Giant Steps》的 `melid=222`，第 8–13 小节按拍点读出 `F-7 Bb7 Ebj7 | A-7 D7 Gj7 | Db-7 Gb7 Cbj7`。每组两小节，目标音级 E♭、G、C♭ 沿大三度上行。`Syntax.Jazz.giantSteps` 展开大三度下行循环。[ModernJazz.lean](../../../../Syntax/Styles/ModernJazz.lean) 按两个方向复用同一 `bridge`。CI 从重算的 `summary.json` 取 `weimar.giantSteps`，将九组小节号、拍位和和弦标签逐项与 `WJD.source` 核对。`melid222` 在解码后检验上行通过、下行与小节偏移失败。

### 对齐方法

`python Services/Corpus/align.py Services/Corpus/data/repos Services/Corpus/data/world/aligned.jsonl` 用新文件保存逐事件明细。每首按 `eventid` 排序后从零编号。`CHORD.start/end` 取两端均含的序号区间。程序逐首核对首段从零开始、全部 26,646 个接缝相邻、末段至最后一个事件。拍点按 `onset, beatid` 另排，原库浮点秒的十进制表示转成有理数后计算结束时刻。

`beat` 保留起奏时或之前最近一拍的原标签，`lastNonempty` 是独立的延用假设，直到下一个非空标记出现。`NC` 参与更新。`crossed` 仅取严格位于起奏和结束之间的非空标记，含相同标签重标。每条都保留原始位置和音符身份。起奏前没有标签或段落为空计入 `unmatched`，两路原标签去首尾空白后不同计入 `conflict`，其余计入 `agree`。跨界另计。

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

## Saraga

[MTG/Saraga](https://github.com/MTG/saraga/tree/bd103295689ad11a5ed19038b7469e91b5c3c124/dataset) 按 [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/) 使用。只取元数据。按 POSIX 路径排序 `dataset` 下全部 JSON，对每个文件拼接 UTF-8 路径、一个零字节、原始 Git 字节的 SHA-256 二进制摘要，再对整个串做 SHA-256。文件换行转换会改变结果。

`saraga.json` 保留路径、传统、唯一 `mbid` 和两组标签数组。南印度取 `raaga/taala`，251 条中 184 条标有拉格。北印度取 `raags/taals`，108 条中 93 条标有拉格，57 条有多个塔拉标签。82 条空拉格记录都保留。这里统计元数据覆盖率，无法从标签判断录音中每个乐句是否符合某个走向。

## 《钦定曲谱》卷级定位

`python Services/Corpus/qupu_index.py Services/Corpus/data/repos Services/Corpus/data/world/qupu-index.json` 核验同一原件。第 2 至 14 行目录另录。第 244 行起卷首，随后按卷一至末卷的固定标题行划分半开区间。逐卷统计非空行、标注行、南曲引子题名及其他待校题名。每行保留最近题名位置，变体另指向此前的正题，句、韵及其他方括注按字符列号定位。行中与工尺同形的文字只作候选。正文页码、缺页数和未校读音留空。第 2054 行《卜算子》为定位对照。逐卷文本行覆盖与纸本目录校勘分别核算。

## 《钦定曲谱》南曲引子

采用 [dooshu/shu 的 cn/1205.txt](https://github.com/dooshu/shu/blob/27c53a52e3fff7b1c9dfcef5bd8b7629b358494d/cn/1205.txt)，原始文件 469,974 字节。古籍原作已进入公版，电子整理本的再分发许可未核实，仓库仅附分区统计。

在十个开区间里按从 1 开始的行号提取题名，含卷末。题名限 1–6 字，可有前后方头括号注，排除含 `【韵` 和 `【句` 的行。`qupu.csv` 保留分区标题、原行号、题名和变体标记。遇到“又”“又一体”沿用同区上条题名。总计 130 个条目，其中 6 个变体。这个数字按条目计，不能当成不同曲牌的总数。
