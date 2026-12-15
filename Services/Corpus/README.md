# Corpus：语料导入、索引与分析入口

Corpus 脚本读取本地文件或固定版本数据源，将音乐材料转为 JSON、JSONL、CSV 或 SQLite 索引，供 Lean 定义与统计检查使用。它们不构成统一语料格式：不同脚本对来源、许可、版本摘要、过滤和统计单位各有约定。下载或取得原件后，应按脚本检查版本与摘要。

## 巴赫众赞歌导入

`import_chorales.py` 从 music21 10.5.2 wheel 的曲目表导入 R001–R371。固定 wheel 文件名为 `music21-10.5.2-py3-none-any.whl`，源码校验 SHA-256 为 `dba8696eafab709a244b6f18c64399edcccf4e96ddd1e0e4de7eff0a291c2dec`。只使用 Python 标准库。

```sh
python -m pip download --no-deps --only-binary=:all: music21==10.5.2 --dest _scratch
python Services/Corpus/import_chorales.py \
  --wheel _scratch/music21-10.5.2-py3-none-any.whl \
  --out _scratch/chorales
```

输出目录必须不存在；程序先在临时目录生成完整导入，再整体发布。`manifest.json` 包含 R 编号、BWV、曲名、wheel 内原件路径及原谱摘要；`scores/RNNN.json` 是 ScoreData v1 人声谱；`locations/RNNN.json` 将声部事件映射回小节、偏移、XML note 序号、延音段和 grace note。分数时值以四分音符为单位，使用最简 `[分子,分母]`。器乐谱行列于 `excludedParts`，不进入声部事件。

导入器读取 partwise MusicXML，保留原谱人声顺序，合并相邻同拼写的 tie 段，记录不带时值的 grace note；不把歌词、反复执行、排版等映射到 Score。多个独立演奏、版本差异和原始演奏声学不由该投影表达。

验证入口：

```sh
python Services/Corpus/test_import_chorales.py \
  --wheel _scratch/music21-10.5.2-py3-none-any.whl -v
lake build ScoreIO
lake env lean --run Services/Corpus/VerifyScores.lean _scratch/chorales/scores
```

Python 测试逐项对照 wheel 内 XML 与 371 份导出；Lean `VerifyScores.lean` 对导出 JSON 解码/重编码。测试若不提供 `--wheel` 或 `MUSIC21_WHEEL` 会跳过全库检查。本轮没有执行这些命令。

## 对位审计与定位

执行 `Audit.lean` 生成逐曲逐声部对的 JSONL；`details.py` 读取导入数据、原始审计与 species 结果，生成单曲 Lean 文件、明细和汇总。输出目录需是新目录。

```sh
lake build ScoreIO Syntax.Species
lake env lean --run Services/Corpus/Audit.lean _scratch/chorales/scores \
  _scratch/audit.jsonl _scratch/fux.jsonl
python Services/Corpus/details.py --corpus _scratch/chorales \
  --raw _scratch/audit.jsonl --fux _scratch/fux.jsonl \
  --out _scratch/detail --number 3
python Services/Corpus/audit_report.py _scratch/chorales _scratch/audit.jsonl \
  --locate R003 3 2 24
```

`details.py` 会写 `summary.json`、`hard-events.jsonl`、`soft-events.jsonl`，以及所选曲目的 Lean 源码；省略 `--number` 时写出全 371 首 Lean 源码。`audit_report.py --out DIR` 重算 `by-number.csv`、`by-voice-pair.csv` 和 `rules.csv`；`--locate RNNN CF CP TIME` 在规则命中边界读取原谱定位。

`test_audit.py` 的全量验证需传 `--corpus`、`--raw`，要检查 species/detail 产物再传 `--detail`。它逐条重算已发布统计，并定位原谱事件。文件内历史统计表是仓库数据；没有执行当前命令时不能将其作为本轮运行结果。

## 其他分析入口

| 脚本 | 用途与输入输出 | 源码边界 |
|---|---|---|
| `guitarset.py` | GuitarSet JAMS 注释转 JSONL | 依据注释中的逐弦音符、和弦段与文件名分组；不推断演奏者意图 |
| `works.py` | 固定谱本仓库的作品、段落与事件结构导出 | 使用脚本定义的仓库和摘要；按原始文本/谱面标识定位 |
| `kern.py` | Humdrum `**kern` 事件与时间解析 | 以事件、轨道和有理时值为单位；文本记谱不等价于完整乐谱语义 |
| `expectation.py`、`cross_study.py` | 听者、刺激和 MIDI 数据的汇总及跨研究留出 | 原始响应只用于脚本规定的聚合；样本分组和评分方向影响结果 |
| `gttm.py`、`roman.py`、`reduction.py`、`cadences.py` | 结构、罗马数字、归约和终止相关投影 | 各自依赖指定数据或 Lean 模块，按入口参数与测试使用 |
| `world.py` | WJD、Saraga、曲牌固定 Git 对象投影 | `--fetch` 才取回缺失 commit；核验 blob 摘要后读取；产物为 CSV/JSON |
| `qupu_index.py`、`qupu_pages.py`、`qupu_lines.py` | 曲谱目录与页面/行索引 | 以脚本规定的原文结构为限，需回到源页核对读法 |
| `jeongganbo.py`、`guqin.py`、`east_asia.py`、`modal_paths.py`、`saraga.py` | 东亚谱式、古琴、模态与印度音乐数据投影 | 外部文件版本和各自 schema 以对应脚本为准 |
| `align.py`、`boundaries.py`、`details.py` | 时间对齐、事件边界数据库与明细报告 | 输出关联保留原始标识，相关性不表示同一数据源或因果关系 |

## 世界音乐快照

世界语料快照、许可、commit、摘要、查询投影和固定样例验证单列于[审计说明](audit/world/README.md)。运行全量重放需要三个本地裸仓库，或显式使用 `world.py --fetch` 从 GitHub 取得脚本锁定的 commit；不会克隆工作树。

其他语料来源及统计报告见 [audit/README.md](audit/README.md)。
