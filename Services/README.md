# Services 工具索引

`Services/` 提供 Lean 音乐理论库的交换、验证、搜索、渲染、媒体分析、语料投影和论文命题回放工具。命令默认从仓库根目录执行。服务文档中的验证命令是源码提供的检查入口；本轮未在本机运行 Lean、Lake、elan 或 LSP，因此不把命令写成已通过。

| 服务 | 实际入口 | 主要输入与产物 | 依赖和边界 |
|---|---|---|---|
| IO | `Services/IO/score_io.py` | ScoreData v1 JSON；MusicXML、MIDI、LilyPond 文件 | Python `mido==1.3.3`；Lean/Lake；每种格式只支持文档列出的子集 |
| Validation | `Services/Validation/Main.lean` | 规则名、两个声部下标、ScoreData JSON | Lean；输出一行 JSON，硬违规返回 2，输入错误抛出异常 |
| Synthesis | `synthesize.py`、`templates.py`、`finite_search.py` | 定旋律或有限模板问题 | Python `z3-solver==5.5.0.0`；Lean 对生成候选和证书复核 |
| Audio | `Render.lean`、`render.py` 及测量脚本 | 渲染请求、实验数据、SOFA/BRIR | NumPy、SciPy、h5py、Poppler 等按脚本需要；WAV 是合成结果 |
| Media | `film.py`、`play.cjs` | 固定视频原件 | GStreamer、NumPy、Node、Playwright、Firefox；原件摘要必须匹配 |
| Corpus | 导入、解析、审计脚本 | wheel、Git 快照、实验表、谱面和定位数据 | 每个数据源有固定版本、摘要和独立限制 |
| Formalization | `workflow.py`、`replay.py`、`reviews.py`、`pdf_draft.py` | source/target/candidate/review JSON 与 PDF | Lean 工具链；PDF 草稿依赖 `pdftotext` |

详细说明：[IO](IO/README.md) · [Validation](Validation/README.md) · [Synthesis](Synthesis/README.md) · [Audio](Audio/README.md) · [Media](Media/README.md) · [Corpus](Corpus/README.md) · [Formalization](Formalization/README.md)。

## 证据规则

脚本的参数解析、字段校验、退出码和写出结构以源码为准。测试文件表示项目准备验证的性质；CI 或历史记录不能替代当前运行证据。外部媒体、论文、wheel 与 Git 快照必须连同来源版本和 SHA-256 使用。
