# World Corpus：固定 Git 快照审计

`Services/Corpus/world.py` 读取三个固定 commit 的裸 Git 仓库，先核对 blob 摘要，再将投影写到指定目录。默认不创建工作树，不修改已有引用。

| 数据 | commit | 读取对象 | 摘要 |
|---|---|---|---|
| Weimar Jazz Database | `9b725e6d936c49c19034a5afa900d250b76a8956` | `code/datasets/wjazzd.db` | `af6a0d9debf042c3581565bd75baad591d32e166cd2ec7298519883de614bf12` |
| Saraga | `bd103295689ad11a5ed19038b7469e91b5c3c124` | `dataset/**/*.json` 聚合 | `d07dbc3eab36226383145e2d10df146740367160937aef573b755f2fcc303d08` |
| 曲牌 | `27c53a52e3fff7b1c9dfcef5bd8b7629b358494d` | `cn/1205.txt` | `a90b29e256a7912f31f89968cc4ee029318d3716bac2c3e92d957b39d2816c44` |

## 获取、导出与测试

```sh
python Services/Corpus/world.py _scratch/repos --fetch \
  --output _scratch/world --report _scratch/report
python Services/Corpus/test_world.py --root _scratch/repos -v
```

`--fetch` 仅在缺少裸库或 commit 时执行浅层 `git fetch`；已有仓库可直接传入并省略该选项。输出包括 WJD 四张 CSV、`saraga.json`、曲牌 `qupu.csv`，以及 `qupu-sections.csv`、`summary.json`。`summary.json` 记录来源 commit、路径和摘要。程序将 WJD SQLite 放入内存，设置 `trusted_schema=OFF` 与 `query_only=ON`；Saraga 要求每条 JSON 有唯一 `mbid` 和规定的拉格/塔拉列表；曲牌按固定行区间和题名/变体规则提取。

`test_world.py` 无 `--root` 时只运行小型解析和摘要测试；有 `--root` 才重放固定快照并逐文件比较仓库报告。它不是当前输入下载器，也不验证外部许可。

## 产物解释

- WJD：`wjd-solo.csv`、`wjd-melody.csv`、`wjd-beats.csv`、`wjd-sections.csv`，字段来源于源码 SQL 查询；空和弦不被填充。
- Saraga：每条记录保存相对路径、传统、MBID、拉格数组和塔拉数组；这是元数据投影，不包含完整音频或逐句分析。
- 曲牌：`qupu.csv` 保存分区标题、原行号、题名、变体标记；`qupu-sections.csv` 按源码 `RANGES` 给出每区条目数。

其它 `Corpus` 脚本（`align.py`、`qupu_index.py`、`saraga.py`、`modal_paths.py` 等）使用各自的外部数据和摘要，不能由本页的三个快照推导其结果。使用前先读脚本参数和对应测试。历史 `summary.json` 属于仓库记录；当前 worktree 未执行全量快照审计。
