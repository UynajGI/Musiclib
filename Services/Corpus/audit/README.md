# Corpus 审计：对位命中、原谱定位与抽样复核

本目录保存巴赫众赞歌审计生成的 CSV、JSONL 和边界抽样结果。数据由 `Audit.lean`、`details.py`、`audit_report.py` 和 `boundaries.py` 生成；规则定义在 `Syntax`。统计口径按 R 编号或 source member 选择，不能混用分母。

## 生成与定位

```sh
lake build ScoreIO Syntax.Species
lake env lean --run Services/Corpus/Audit.lean CORPUS/scores RAW.jsonl FUX.jsonl
python Services/Corpus/audit_report.py CORPUS RAW.jsonl --out recount
python Services/Corpus/audit_report.py CORPUS RAW.jsonl --locate R003 3 2 24
python Services/Corpus/details.py --corpus CORPUS --raw RAW.jsonl --fux FUX.jsonl --out DETAIL --number 3
```

`Audit.lean` 产出逐曲、逐方向声部对的规则命中。`audit_report.py --out` 写 `by-number.csv`、`by-voice-pair.csv`、`rules.csv`；`--locate` 接受 R 编号、两个声部下标和以四分音符为单位的全曲时刻，要求该时刻位于声部事件边界。定位 JSON 同时给出规则命中、原谱小节/偏移、Core 事件和 XML `noteIndex`。

`details.py` 产出 `summary.json`、`hard-events.jsonl`、`soft-events.jsonl`，并可按 `--number 1..371` 只写指定 Lean 乐谱；省略该参数则生成全部 R 文件。软事件按 `profile`、`rule`、`weight` 保留声部事件、和声与终止候选；硬事件来自 `palestrina`。

## 数据结构与分母

Score 与 locations 来自 `Corpus/import_chorales.py`。事件时值、时间和片段均为最简有理数；`measureIndex`、事件下标和 XML `noteIndex` 从 0 起。对位审计按两声部的事件起点并集切片；`soundingTransitions`、`soundingSlices`、`upperTransitions` 分别是规则实际使用的分母。`rules.csv` 同时写 `population=catalog`（371 个 R 编号）和 `population=source`（按 source member 去重）。

命中记录不表示完整音乐学分析。`details.py` 的和声识别只匹配源码列出的有限和弦集合；终止字段是筛选候选，人工句法、调性和功能需独立标注。

## 原谱边界抽样

`boundaries.py` 将事件边界写入 SQLite，再按编号或 source member 合并同一拍的候选。典型入口：

```sh
python Services/Corpus/boundaries.py DETAIL/frames.db --build CORPUS DETAIL
python Services/Corpus/boundaries.py DETAIL/frames.db --query number 3 24
python Services/Corpus/boundaries.py DETAIL/frames.db --query hit hard 0
```

人工标签使用脚本规定的字段（调性、低音进行、旋律去向、句尾、终止类别和理由）。程序保留未审、未知和分歧，不将它们并入混淆矩阵。`test_audit.py` 的全量模式需要 `--corpus`、`--raw`，检查 detail 时再传 `--detail`：

```sh
python Services/Corpus/test_audit.py --corpus CORPUS --raw RAW.jsonl --detail DETAIL -v
```

历史 CSV/JSON 记录对应其提交和输入摘要。当前 worktree 未运行 Lean 或全量审计，本文不把历史数字表述为本轮通过结果。
