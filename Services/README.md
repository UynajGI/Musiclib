# Services — 外围工程服务

`PLAN.md` 的分层要求：这里的一切都可以随时替换，**不得**被 `Core` / `Math` / `Syntax`
导入，也不得成为任何数学证明的前提。数学内核只认 Lean 对象，服务层负责与外部世界
（文件格式、求解器、语料、UI）打交道。

| 目录 | 职责 | 计划实现 |
|---|---|---|
| `Validation/` | 规则校验器：对 `CertifiedScore` 做纯内核可验证的检查 | 待定 |
| `Synthesis/` | 对接 SMT/Z3，把解回填为携带证明的 `CertifiedScore` | 待定 |
| `Corpus/` | 巴赫 371 首众赞歌的 MusicXML 导入与违规统计 | 待定 |
| [IO](IO/README.md) | Lean 乐谱与 MusicXML、MIDI、LilyPond 的受限格式交换 | Stage 0 已实现 |

谱面交换入口为 `IO/score_io.py`，其余三个目录记录后续工作。
