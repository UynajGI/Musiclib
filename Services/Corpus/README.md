# 音乐语料与原谱核对

[爵士、印度与曲牌的快照、许可、导入和统计](audit/world/README.md) · [汇总结果](audit/world/summary.json)

## 吉他实奏伴奏

取 [GuitarSet 1.1.0](https://doi.org/10.5281/zenodo.3371780) 的 `annotation.zip`，按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 使用，SHA-256 为 `8daa02e6417ccca1685feb44b135e95928ad7037e5032ecb326b5791856fda99`。运行 `python Services/Corpus/guitarset.py annotation.zip "$work/guitar.jsonl"`。每份 `*_comp.jams` 输出一行。`note_midi` 的 `data_source` 从低 E 弦到高 E 弦编号 0–5，逐音保留弦号、该弦原序号、起止秒数、连续 MIDI 值和最近的整数半音。文件名含 `_Jazz1-`、`_Jazz2-`、`_Jazz3-` 的另汇总。

第一套 `chord` 表给谱面和弦。第二套为依据各弦音符转写、经过人工核对的演奏标签。后者沿用谱面根音和分段。程序逐段核对这两个条件，从和弦种类、括号内的增补和 `*` 省略项重建成员，斜线后音级另与低音比较。`D#:maj` 和 `D#:sus2(7)/1` 的根音及段界相同。按根音起算，前一组为 0、4、7，后一组为 0、2、7、11。反例改动根音或起点。这个对照检验同根配音的改写，未提供独立更换和声根音的转写。

180 份伴奏含 45,615 个起奏，爵士部分 6,510 个。两套和弦各 2,160 段，37,179 个起奏属于谱面和弦。按持续区间与和弦段的非空交集，有 48,351 条音符与段落关联，含 2,736 条跨界延续。逐段汇集所有发声音级后，565 段至少缺一个谱面成员，1,793 段有额外音，两项可重叠。逐段音集另与演奏标签比较。`slices` 在每个起音、结束和段界切开半开区间，逐片以同时发声的最低音与演奏低音标签比较，再按谱面和弦区分原位、转位和非成员。静默另计。统计的音高来自标注文件，保留逐弦识别误差。WJD 与 GuitarSet 的曲目和事件号分开记录。

`252831c` 的起奏和持续音分母经独立计算复核。下表只在每个换音边界取一次低音，区间未按持续时长加权。

| 项目 | 全部 | 爵士 |
| --- | ---: | ---: |
| 伴奏文件 | 180 | 36 |
| 和弦段 | 2,160 | 432 |
| 两套标签成员不同 | 1,218 | 320 |
| 段内全部音级与演奏标签相同 | 614 | 120 |
| 段内缺谱面成员 | 565 | 135 |
| 段内有额外音 | 1,793 | 381 |
| 起奏 | 45,615 | 6,510 |
| 起奏属于谱面和弦 | 37,179 | 4,549 |
| 起奏属于演奏和弦 | 41,634 | 5,727 |
| 跨界延续 | 2,736 | 644 |
| 静默区间 | 7,112 | 1,372 |
| 发声区间 | 85,812 | 11,989 |
| 最低音与演奏低音标签相同 | 53,524 | 6,482 |
| 按谱面和弦计原位 | 52,237 | 6,187 |
| 第一转位 | 6,258 | 1,017 |
| 第二转位 | 15,314 | 2,006 |
| 第三转位 | 783 | 185 |
| 低音在谱面和弦外 | 11,220 | 2,594 |

## 乐章与赋格

`python Services/Corpus/works.py "$root" "$work/structures"` 从两个本地仓库读取，按 [SHA-256](works.py) 锁定原件。输出含原音符，仅供本地核对。`sections` 用从零起的记录下标指向 `events`，每个事件反查所有包含它的段落。`line` 指原件一基行号。段落起止以书写顺序的四分拍半开区间表示。

- `ABC/` 取 [DCMLab/ABC](https://github.com/DCMLab/ABC/tree/b6b7d38500bacb30c81db7e09d8790df1a2edd46) 的 Op.18 No.1 第一乐章，CC BY-NC-SA 4.0。对照 `notes`、`harmonies` 与 `measures` 三张 TSV 的 `mc` 和 `quarterbeats`。114 小节反复记号保留，313 小节只遍历一遍。第一小提琴按节奏与相对半音差识别开头六个记谱事件，含延音段，183 小节高八度再现。合并首音延音后，第 179 小节还可按六次起音逐一核对高八度移调、起点与时值。55、216 小节的平行接缝分别位于属调与主调。带问号的是据调区拟定的段落，`cadence` 留空的地方保留原状。副部候选按下文的织体和主题回归定位，结束部划分和终止类别待核。
- `bach-wtc-fugues/` 取 [WTC I 第 1 赋格](https://github.com/humdrum-tools/bach-wtc-fugues/tree/5095752e0503c63663f28f4b8d21a5b6ea081a08) 的 `kern/wtc1f01.krn`。Huron 1994 保留再分发权。[解析器](kern.py)逐轨累加有理时间，核对分裂与合并，保留延音段。以第三轨前十次起音为模板，要求相对起点完全一致，半音差逐项记录，最多容许两处各差两个半音。20 个入口中，17 个与模板的相对起音和半音差完全一致。每个入口另按原始字母、半音、合并延音的音长核对上行纯五度，以及仅将属音改作纯四度的两种答题规则。记录与两种方案的首个差异。尾音延至最后一段，列出异轨严格重叠的所有入口对。以首次答题期间第三轨的起音为对题候选，逐入口比较其余三轨的相对时刻、相对首音的半音差及音长，列出首次不符的音。未覆盖处记未解释，固定对题与守调功能待核。

四重奏的 `secondary` 保留 `phraseend` 标记、原行号、和声、调区与四部全休止。20 个乐句末尾位于第 8、20、29、55、64、68、72、84、92、114、186、191、216、225、233、245、253、262、302、313 小节，最后一次标记在第 937 拍。按 `duration_qb` 合并全体发声区间，取 939 拍内的补集，得到 14 处全休止。第 56、217 小节均标 `@none`，第一小提琴各有四次同音起奏，时长依次为半拍、一拍、一拍、半拍。这两小节在段落分析中取作过渡后填充。要求实际全休止的中间休止判据在此处失败。

副部候选起点取第 57、218 小节首拍，即全曲第 168、651 拍。各有六个半拍音，后一处与前一处逐音相差上行五个半音，填充的四音也同样移调。若保留填充移调并将再现副部恢复到原音高，首次差异发生在第 651 拍。原谱此时的局部调区为 ii，须区分第 216 小节过渡末的主调、填充音型、主题移调和副部实际调区。要求再现副部从主调开始的方案在该处有例外。

每个全谱边界中发声的跨轨音对分别核对两套规则。八、十、十二度按自然音级距互补时，原与互补均须非交叉且落入一、三、五、六度类。按 [Fugue.Legal](../../Syntax/Counterpoint/Fugue.lean) 的半音规则则分别取 12、16、19 半音，原与互补中有不协和类时，要求非整数拍、一声部保持、另一声部在相邻全谱切片间同向级进。休止或分轨使前后音不唯一时单列。两种方法的检查分母逐对相等，首处失败均保留原行与拍位。平行进行等附加条件需另查。

`887d1d0` 复算四重奏共 4,722 个音符行、405 个和声行、15 处动机记录，原 `cadence` 列均为空。赋格中 852 个字段展开为 853 个原子事件。首次答题从第 13/2 拍开始，十个音均上行纯五度，合并延音后的十个时值也都相同。按只调整属音的守调规则，第五个音首次不符。7 个入口与此前入口重叠，异轨严格重叠共 9 对。60 份伴随声部窗口中，只有作参照的第三轨自身完全符合对题模板。

按所有段落的共同边界细分，重叠处保留全部标签。相邻且标签相同的原事件归入一个非空叶段。程序沿时间和原行顺序展开每个叶段，检查原事件序列及重复次数。[覆盖定理](../../Syntax/Phrase/Coverage.lean)对任意二叉分段证明去标签与双向定位。四重奏中第 167 小节主调回归与第 179 小节主题再现相差 36 拍，`competingReturn` 保留各自边界与判断不同的事件。两谱按三拍与四拍网格对照每个起点参与的谱行数、非整数拍起点和共同十二拍周期上的起点，排除休止与续音。速度曲线缺测。

## 听者、刺激和作品留出

运行 `python Services/Corpus/expectation.py "$corpus" "$work/expectation" --listeners "$repo"`，其中 `repo` 指向 [musical-expectation-data 固定版本](https://github.com/mtpearce/musical-expectation-data/tree/fec00dc0d3263029e2a72c7d70d0ad3231c25afd)。[脚本](expectation.py)在解析前核验两个文件各自的 SHA-256。逐听者记录仅在内存使用，许可未核，只导出分组汇总。无本地试次时省去 `--listeners`，仍重算作品预测和时间窗口。

[Pearce 等（2010）](https://doi.org/10.1016/j.neuroimage.2009.12.019)与 [Omigie 等（2012）](https://doi.org/10.1016/j.neuropsychologia.2012.02.034)分别保留听者号、旋律号、音符号、起点、时值、`probe`、评分、文件行序和缺失项。第二份数据区分同名的两个 `pitch` 列。原 `subject` 中有跨组重号，故按 `id` 划分 24 位听者，并分列 A 组 1,019 条、C 组 1,030 条。文件行序与实际呈现顺序分列。调性稳定度只在原表有值处读取。原始分数按研究分别统计，在各自样本上重复同一预测规则。五折按听者号或旋律号的字典序循环分配。训练集均值为基线，另用训练中同一旋律或同一听者均值，缺项回退至基线。每个留出组先求均方误差，再等权平均开方。区间用组均方误差的均值加减 1.96 倍标准误，截断负下界后开方。相关系数按有效试次描述，未做独立试次假设检验。

Pearce 有效 1,024 条，缺失 16 条，平均 4.05957 分。按听者留出，常数与同旋律预测 RMSE 分别为 1.838848、1.781368。按刺激留出，常数与同听者预测分别为 1.846003、1.611465。Omigie 有效 2,049 条，个体均分标准差 1.105753。听者留出常数与同旋律预测分别为 1.751260 [1.324853, 2.092507] 和 1.702259 [1.240857, 2.062921]，刺激留出的同听者预测为 1.390069 [1.220463, 1.541121]。两组量表方向与实际呈现顺序待核。

Omigie 原表以 `melody, note` 定位，共 86 个探测位置。8 首有 2 处，18 首有 3 处，4 首有 4 处。71 处各 24 次评分，15 处各 23 次。A、C 两组各 12 位听者，分别有 73、84 处得到全组评分。逐位置核对两个音高字段、起点、时值、概率、信息量与熵。`−log₂ p` 与原表信息量最大绝对差为 0.00048618 比特。按概率、信息量、熵的顺序，逐试次与评分的 Pearson 相关系数为 −0.263079、0.315210、0.091533，按位置与平均评分的相关系数为 −0.629757、0.754108、0.219593。原表为非连续探测点。下文巴赫模型的逐音预测另列。

`trainA_testC` 和 `trainC_testA` 分别用一组听者训练，以另一组的评分检查相同的 86 个位置。预测取训练组的整体均分或同一位置均分，两种误差均按测试组的听者等权计算。程序检查训练与测试的听者互斥、位置集合相同。`32ca03b` 以 A 组训练，在 C 组 1,030 条评分上的常数与同位置 RMSE 依次为 1.651213 [1.376507, 1.886329]、1.498761 [1.253147, 1.709443]。以 C 组训练，在 A 组 1,019 条评分上的对应结果为 1.824342 [1.099692, 2.333908]、1.881752 [1.054142, 2.443514]。同位置预测在 C 组降低平均误差，在 A 组增加平均误差。

巴赫的 350 份不同源谱各取最小编号。同一源谱所有编号的 BWV 点号前字段参与分组。任一字段相同，或女高音去休止后的相邻半音差模 12 序列相同，均连边。每个连通分量按字典序最小 BWV 字段的 SHA-256 整数模 5 留出余数 0。程序检查两组无共同字段或旋律，另核 R024/R108、R064/R067、R152/R348 三对在旧分组中跨组的旋律。女高音音级预测比较加一平滑零阶、前一音级和后者与拍位的等权混合。休止重置上下文。逐音保存目标概率、惊奇度、熵及熵变化，听者反应留空。

`9af4f47` 将全体源谱分为 292 个连通分量。训练 286 份、14,351 音，留出 64 份、3,288 音。留出组每音平均惊奇度依次为 3.410351、2.665006、2.896007 比特。此处前一音级模型的平均损失最小。

每首从零开始的完整四分拍半开窗统计起音数、左端点发声音数及其无序对数。完整窗口 19,142 个，排除 1 个尾窗。18,792 对同曲相邻窗的起音数相关系数为 0.406935。起音均值 4.228189，按窗数作分母的方差 3.149894，零起音窗占 0.098318，相同均值下泊松模型为 0.014579。固定比较 0 到 11 次及至少 12 次的频率。至少 12 次的窗实有 0 个，按泊松模型期望 27.786184 个。5,558 个起于小节首的窗口平均起音数为 4.732818，其他 13,584 个为 4.021717。齐次泊松过程要求等长窗口的分布相同、不交窗口独立、计数均值与方差相等。上述观察有相邻正相关和过多空窗。按声部套用独立泊松叠加定理还要求各声部的过程相互独立。

## 探测音评分

[check_probes.py](check_probes.py) 核对下文相同的 wheel 摘要，再从 `music21/analysis/discrete.py` 中 `KrumhanslSchmuckler.getWeights` 的大调和小调分支按语法树读取各十二个数。脚本输出源码行号、百分之一单位的评分、所选截距和斜率，以及大调训练、小调留出和常数基线的平方误差和。数据是按音级汇总的剖面。分组、参数候选和误差定义见[资料与模型](../../Math/Expectation/Sources.md)。

```sh
lake build Math.Expectation.Probes
lake env python Services/Corpus/check_probes.py Services/Corpus/data/music21-10.5.2-py3-none-any.whl
```

脚本从 `discrete.py` 第 764–767 行取得两组评分，逐项核对 `KK.majorScores`、`KK.minorScores`，在大调上选择平方误差和最小的参数，再把两组评分、参数和误差送给 Lean 重算。五组候选中选中截距 140、斜率 100。训练与留出平方误差和分别为 9279 和 25741，常数 348 在留出组的平方误差和为 166373。按原评分单位计算，留出均方根误差分别约为 0.463 与 1.177 分。改动留出误差一个单位，核验须失败。

## 巴赫众赞歌的四声部片段

`Syntax.BachSATB` 中的 `R011.reduction` 取 BWV 41.6 第 15 小节内的片段，按全曲起点为零、四分音符为一拍计时，区间为 [57,60)。女高和男高声部反向交换，女低保持 G4，低音 C4–B3–A3 级进。拿下一次 G4 的事件索引替换当前音会使同步检查失败。`R278.foreground` 覆盖 BWV 436 的 [20,24) 六帧，取片段内 0、2、3 拍验出高声部级进与低音 E–B–E。[四部归约](../../Syntax/Analysis/Continuity.lean)另在六帧原谱核对女低音重复起奏与男高经过音。[全曲检查](../../Syntax/Analysis/FullScore.lean)比较全体事件边界、外声部起奏及两条外声部同时协和起奏的三组索引。

```sh
lake build Syntax.Analysis.FullScore
lake env python Services/Corpus/check_bach.py Services/Corpus/data/music21-10.5.2-py3-none-any.whl
```

该脚本从下文的 wheel 重建片段，内核逐一比较音高、时值、声部顺序、每个声部在原谱中的起始事件号。原谱每行事件从 0 编号，片段局部索引加上 `origin` 得到原索引。

## 把巴赫众赞歌读成可追溯的全曲乐谱

BWV 269（R001）的第 0 小节是弱起。女高音的第一个 G4 属于这个不满拍的小节，下一小节从全曲第一个四分音符结束处开始。要从分析结果找回这样的细节，`import_chorales.py` 为每个编号同时写两份文件：一份记各声部依次唱什么、一共唱多久，另一份记每个事件在原谱哪一小节、第几个音。

谱本取自 music21 10.5.2 的发行包（wheel），按 Riemenschneider 的 R001–R371 编号和原谱书写顺序读人声。371 个编号对应 350 份不同源文件。输出谱面用 `ScoreData` v1。导入只需 Python 3.11 或更新版本的标准库。wheel 和生成数据可放在本目录 Git 忽略的 `data/` 中。[发行文件](https://pypi.org/project/music21/10.5.2/#files) · [music21 语料和版权](https://music21.org/music21docs/about/referenceCorpus.html) · [ScoreData v1](../IO/ScoreData.lean)

检查 `chorale` 和 `palestrina` 两套对位规则时，每个编号都取出所有人声配对，共 2,230 对。报告另列每个源文件只计一次的结果、各条规则的分母及原谱例子。[审计结果与复现命令](audit/README.md) · [逐编号统计](audit/by-number.csv)

## 单曲 Lean 导出与原谱和声

按[审计说明](audit/README.md)运行 `Audit.lean`，加第三个输出参数以保留 4460 种有向配对。`details.py` 的 `--out` 为新建目录。省略 `--number 3` 时导出全部 371 份 Lean 乐谱。

```sh
work=$(mktemp -d)
corpus="$work/chorales"
raw="$work/audit.jsonl"
fux="$work/fux.jsonl"
detail="$work/detail"
python -m pip download --no-deps --only-binary=:all: music21==10.5.2 --dest "$work"
wheel="$work/music21-10.5.2-py3-none-any.whl"
python Services/Corpus/import_chorales.py --wheel "$wheel" --out "$corpus"
lake build ScoreIO Syntax.Species
lake env lean --run Services/Corpus/Audit.lean "$corpus/scores" "$raw" "$fux"
python Services/Corpus/details.py --corpus "$corpus" --raw "$raw" --fux "$fux" --out "$detail" --number 3
lake env lean --run "$detail/R003.lean" "$corpus/scores/R003.json"
```

生成源码中的 `R003` 是 `Core.Score`，保留每个声部的音高拼写、休止与分数时值。生成的 `main` 将谱重新编码，与参数给定的原 JSON 比较。`--number` 只选择要导出的 Lean 乐谱，以下三个文件始终覆盖 R001–R371。

| 文件 | 内容 |
| --- | --- |
| `hard-events.jsonl` | `palestrina` 的 59 条硬命中、全体人声原谱位置、记谱低音、实际最低音、和弦与正格终止候选。 |
| `soft-events.jsonl` | `chorale` 的 1,621 条与 `palestrina` 的 35,440 条软命中，按同一方法记录原谱位置与和声，另列规则组 `profile`、规则 `rule` 及权重 `weight`。 |
| `summary.json` | 定旋律适用条件和五类练习统计。顶层 `unknownChords` 与 `candidates` 统计硬命中。`softEvents` 为软命中总数，`soft` 按规则组列出命中数、罚分、未知和弦数与正格终止候选数。 |

和弦和终止候选的判据、重复计数及人工标注范围见[审计说明](audit/README.md)。

## 获取和导入

在仓库根运行以下命令。已有同版 wheel 时可直接填写它的路径。为 `--out` 选一个尚不存在的目录；成功后整批文件才会出现在那里。除了 `manifest.json`（全曲索引），每个编号都有 `scores/RNNN.json` 和 `locations/RNNN.json`，从 R001 到 R371。

```sh
python -m pip download --no-deps --only-binary=:all: music21==10.5.2 --dest Services/Corpus/data
python Services/Corpus/import_chorales.py --wheel Services/Corpus/data/music21-10.5.2-py3-none-any.whl --out Services/Corpus/data/chorales
```

同一套曲名目录里可能有重号。程序先核对 wheel 的 SHA-256 `dba8696eafab709a244b6f18c64399edcccf4e96ddd1e0e4de7eff0a291c2dec`，再读取 `music21/corpus/chorales.py` 的 `ChoraleListRKBWV`。R026、R091、R259、R261、R263 都取最后出现的一行，与 `byRiemenschneider` 一致。R126 的目录值为 `18.5-l`，文件名却是 `bwv18.5-lz.mxl`。R333 直接读 `bwv69.6.xml`，其余 MXL 归档按各自 `META-INF/container.xml` 的 `full-path` 找根文档。

## 从 Core 事件回到原谱

要找某个音，先在 `manifest.json` 的 `entries` 按 R 编号查曲子。`number`、`bwv`、`title`、`kalmus` 是编号和目录信息，`catalogLine` 指向原表的行。`source.member` 给出 wheel 内的文件，`source.rootfile` 给出 MXL 内的主谱（普通 XML 为 `null`），`source.sha256` 核对主谱字节。沿 `score` 或 `locations` 的相对路径，就能打开那首曲子的乐谱或定位表。

| 定位字段 | 含义 |
| --- | --- |
| `measures[j]` | 第 `j` 个原谱小节片段，含原样字符串 `number`、全曲起点 `start`、实际时长 `duration`、拍号 `meter`（分子、分母）。`j` 可区分 R011、R211 中相邻且同号的小节。 |
| `voices[v]` | `v` 与 `ScoreData.voices[v]` 对应。`index` 为人声序号，`partIndex` 为源总谱中的序号，`partId` 和 `name` 为源 XML 声部标识与名称。`excludedParts` 记录独立器乐谱行。 |
| `voices[v].events[e]` | 与 `ScoreData.voices[v][e]` 对应。`start` 为全曲起点；`segments` 按书写顺序列出构成该事件的全部原谱段。 |
| `segments[k]` | `measureIndex` 索引 `measures`；`offset` 为从该 XML 小节片段起点起算的精确四分音符数，`duration` 为段长。`kind` 取 `note`、`rest` 或 `forward`。原谱 `<note>`（含休止）有 `noteIndex`，其 `ties` 保留原 `<tie>` 类型列表。 |
| `voices[v].graces` | 无标定时值的装饰音，含原谱小节索引、小节内偏移、音符序号、拼写音高和 `<grace>` 属性。 |
| `voices[v].tieIssues` | 无法与相邻同音连接的原始延音标记，按小节、偏移、音符序号保留。 |

例如 R001 的第一个音位于原谱 `0` 号小节，偏移 `[0,1]`，下一小节 `1` 从全曲 `[1,1]` 起。查任意时刻 `t` 时，选 `start ≤ t < start + duration` 的小节，再用 `t - start` 得到小节内偏移。报出原谱小节号和这个偏移，遇到弱起也能定位。`start`、`offset`、`duration` 都以四分音符为单位，写成最简 `[分子, 分母]`。数组下标与 `noteIndex` 从 0 起，后者连本声部本小节里的装饰音和休止也一起数。

## 影响统计的谱面处理

- **人声选择。** 保留以 Soprano、Alto、Tenor、Bass 为首词的谱行及原次序。R150 保留 Soprano 1、Soprano 2、Alto、Tenor、Bass。R011 保留四个兼标器乐齐奏的人声谱行，原谱下标为 5、6、7、8。含独立器乐谱行的 17 首为 R011、043、046、051、116、270、298、323、329、330、331、333、344、347、348、362、368。
- **小节与拍位。** 按各人声 `<duration>/<divisions>` 的精确值推进。保留弱起、`7a` 等分割小节、重复的小节号以及 R130 的十个四分音符长的 `7` 号小节（标为 4/4）。每个人声的小节号、起点、时长和拍号均须与其他人声对齐。反复记号、跳段和反复结尾按原谱页面顺序各读一次。歌词、乐句弧线、速度、表情与排版未投影到 Core。
- **休止与装饰音。** 1,066 个显式休止各自保留。32 个 `<forward>` 产生等时值的 Core 休止，并在映射中标明来源。R209 两个、R271 一个 `<grace>` 具有音高、位置和斜线标记，均无 `<duration>`，在 `graces` 中单列；发声时间线只含定时事件。
- **延音。** 同一人声中相邻且拼写音高相同的 start/stop 合为一个 Core 事件，跨小节及 stop+start 续接均保留每一原谱段。全批合并 876 次。R252 男高音 `18` 号小节的降 B 延音起点和 `20` 号小节的降 B 终点之间穿有其他音，保留两个独立事件及原始标记，`tieIssues` 各列一条。

## 验证

```sh
python Services/Corpus/test_import_chorales.py --wheel Services/Corpus/data/music21-10.5.2-py3-none-any.whl -v
lake build ScoreIO
lake env lean --run Services/Corpus/VerifyScores.lean Services/Corpus/data/chorales/scores
```

固定输入共有 1,485 个人声、5,910 个小节片段（按曲计）和 87,080 个 Core 事件。Python 测试用 `--wheel` 指定源包（测试发现模式也可设 `MUSIC21_WHEEL`），重新生成整批数据，再对照 XML 逐项查声部名和下标、记谱拼写、休止、延音、装饰音、小节号和拍号，还查每个事件的时值之和、绝对起点与局部偏移。最后 Lean 逐一解码 R001–R371 并重新编码，要求每份 JSON 都等于相应 Core 乐谱的规范编码。
