# 巴赫 371 首众赞歌的全曲导入

`import_chorales.py` 从 music21 10.5.2 的发行 wheel 读取 Riemenschneider 编号 R001–R371，按原谱书写顺序导出人声 `ScoreData` v1 和逐音定位表。每个编号各有一份输出；这些编号对应 350 个不同的源文件。转换仅依赖 Python 3.11 或更新版的标准库。原始 wheel 和生成的全曲数据可放在本目录忽略的 `data/` 中。[music21 发行文件](https://pypi.org/project/music21/10.5.2/#files) · [music21 语料和版权说明](https://music21.org/music21docs/about/referenceCorpus.html) · [ScoreData v1](../IO/ScoreData.lean)

全量对位审计覆盖 371 个编号的 2,230 个声部配对，分别统计 `chorale` 与 `palestrina`。报告列出每条规则的分母、350 个源文件的去重结果，以及能定位到原谱小节和音符的例证。[审计结果与复现命令](audit/README.md) · [逐编号统计](audit/by-number.csv)

## 获取和导入

在仓库根运行。已有同版 wheel 时直接使用它的路径。`--out` 指向新目录，导入成功后一次性发布。输出包含 `manifest.json`、`scores/R001.json` 至 `scores/R371.json` 及对应的 `locations/RNNN.json`。

```sh
python -m pip download --no-deps --only-binary=:all: music21==10.5.2 --dest Services/Corpus/data
python Services/Corpus/import_chorales.py --wheel Services/Corpus/data/music21-10.5.2-py3-none-any.whl --out Services/Corpus/data/chorales
```

导入器先校验 wheel 的 SHA-256 `dba8696eafab709a244b6f18c64399edcccf4e96ddd1e0e4de7eff0a291c2dec`，然后读取 `music21/corpus/chorales.py` 的 `ChoraleListRKBWV` 表，采用与 `byRiemenschneider` 相同的末行覆盖规则。重号为 R026、R091、R259、R261、R263。R126 的目录值是 `18.5-l`，对应文件为 `bwv18.5-lz.mxl`。R333 直接读取 `bwv69.6.xml`，MXL 则根据自身 `META-INF/container.xml` 中的 `full-path` 读取根文档。

## 从 Core 事件回到原谱

`manifest.json` 的 `entries` 按 R 编号升序排列。每行给出 `number`、原表的 `bwv`、`title`、`kalmus`、源代码行号 `catalogLine`、wheel 内的 `source.member`、MXL 内的 `source.rootfile`（普通 XML 为 `null`）、根文档字节的 `source.sha256` 以及相对输出目录的 `score` 和 `locations` 路径。

| 定位字段 | 含义 |
| --- | --- |
| `measures[j]` | 第 `j` 个原谱小节片段，含原样字符串 `number`、全曲起点 `start`、实际时长 `duration`、拍号 `meter`（分子、分母）。`j` 可区分 R011、R211 中相邻且同号的小节。 |
| `voices[v]` | `v` 与 `ScoreData.voices[v]` 对应。`index` 为人声序号，`partIndex` 为源总谱中的序号，`partId` 和 `name` 为源 XML 声部标识与名称。`excludedParts` 记录独立器乐谱行。 |
| `voices[v].events[e]` | 与 `ScoreData.voices[v][e]` 对应。`start` 为全曲起点；`segments` 按书写顺序列出构成该事件的全部原谱段。 |
| `segments[k]` | `measureIndex` 索引 `measures`；`offset` 为从该 XML 小节片段起点起算的精确四分音符数，`duration` 为段长。`kind` 取 `note`、`rest` 或 `forward`。原谱 `<note>`（含休止）有 `noteIndex`，其 `ties` 保留原 `<tie>` 类型列表。 |
| `voices[v].graces` | 无标定时值的装饰音，含原谱小节索引、小节内偏移、音符序号、拼写音高和 `<grace>` 属性。 |
| `voices[v].tieIssues` | 无法与相邻同音连接的原始延音标记，按小节、偏移、音符序号保留。 |

所有数组下标与 `noteIndex` 均从 0 起算，`noteIndex` 计入该声部该小节的所有 `<note>` 元素（含装饰音与休止）。所有 `start`、`offset`、`duration` 都采用最简 `[分子, 分母]`，单位是一枚四分音符。任意全曲时刻 `t` 落在满足 `start ≤ t < start + duration` 的小节内，小节偏移等于 `t - start`。例如 R001 的第一个音写在 `0` 号弱起小节，偏移为 `[0,1]`；`1` 号小节从全曲 `[1,1]` 起。报告定位时应同时给出原小节号与这个四分音符偏移。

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

带 `--wheel` 的 Python 测试重新生成整批输出，对照 XML 逐个核对声部名称和索引、拼写音高、休止、延音标记、装饰音、小节号、拍号、绝对起点与局部偏移，以及每个 Core 事件的时值总和。也可在测试发现环境配置 `MUSIC21_WHEEL`。固定输入得到 1,485 个人声、5,910 个小节片段（按曲计）和 87,080 个 Core 事件。Lean 验证器逐一解码 R001–R371 并重新编码，要求每份 JSON 都与 Core 对象的规范编码相等。
