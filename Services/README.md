# Services — 外围工程服务

`PLAN.md` 的分层要求：这里的一切都可以随时替换，**不得**被 `Core` / `Math` / `Syntax`
导入，也不得成为任何数学证明的前提。数学内核只认 Lean 对象，服务层负责与外部世界
（文件格式、求解器、语料、UI）打交道。

| 目录 | 职责 | 计划实现 |
|---|---|---|
| `Validation/` | 规则校验器：对 `CertifiedScore` 做纯内核可验证的检查 | 待定 |
| `Synthesis/` | 对接 SMT/Z3，把解回填为携带证明的 `CertifiedScore` | 待定 |
| `Corpus/` | 巴赫 371 首众赞歌的 MusicXML 导入与违规统计 | 待定 |
| `IO/`         | MusicXML / MIDI / LilyPond 编解码与 DSL | 待定 |

当前四个目录只有说明文件，没有代码。
