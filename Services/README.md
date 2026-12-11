# Services · 外围工程服务

`Services` 调用数学内核的 `Core`、`Math` 和 `Syntax`。`import Musiclib` 导入数学库，谱面、求解器和语料工具有各自的入口。下列命令均从仓库根运行。[六阶段路线图](../PLAN.md)

| 阶段 | 服务 | 输入、输出与核验 |
| --- | --- | --- |
| 0 | [IO](IO/README.md) | Lean 的 `ScoreData.encode`、`decode` 连接多声部 `Score` 与 JSON。`score_io.py` 可往返 MusicXML 子集，导出 MIDI 并回读键号与起止 tick，输出 LilyPond 刻谱文件并回读其绝对音名、显式时值子集。`check_render.py` 验证两份谱例的 PDF 与 MIDI 合成音频。 |
| 4 | [Validation](Validation/README.md) | 独立 Lean CLI 从 ScoreData 选取两个声部，按规则集报告接受状态、违规位置和软罚分。`accepted_iff` 和 `certify_iff` 将结果与 `ValidCounterpoint` 联系起来。 |
| 4 | [Synthesis](Synthesis/README.md) | `synthesize.py` 用 Z3 搜索第一类对位候选，生成可单独核验的 `CertifiedScore`、音域定理与 ScoreData。回归覆盖可行解、无解、输入错误与 Lean 拒绝的候选。 |
| 5 | [Corpus](Corpus/README.md) | 从固定 music21 10.5.2 wheel 生成 R001–R371 乐谱及原谱定位，Lean 往返解码后逐对审计。回归重算三份已提交的 CSV，复核六处反例。原谱、生成的 JSON 与逐条审计记录放入临时目录。 |
| 5 | [Formalization](Formalization/README.md) | 固定论文出处与 `PaperClaim` 后，`workflow.py check` 重放候选并审计公理。输出分别记录内核结果和人工语义审阅，随附四音集合实例的人工记录为 `pending`。 |

## 复验

构建服务使用的 Lean 模块后，可运行校验、合成与论文回归。

```sh
lake build ScoreIO ScoreValidation
lake env lean --error=hasSorry Services/Validation/Examples.lean
lake env lean --error=hasSorry Services/Synthesis/FirstSpecies.lean
python -m pip install -r Services/Synthesis/requirements.txt
lake env python -m unittest discover -s Services/Synthesis -p test_synthesize.py -v
python -m unittest discover -s Services/Formalization -p test_workflow.py -v
```

全量语料回归先用固定 wheel 测试、导入并核验 371 份乐谱，再从 Lean 的逐条命中重算结果。两套规则在 R003 同一处平行五度上的独立 CLI 返回值和 JSON 也由 CI 核验。[导入测试](Corpus/README.md#验证) · [审计重放](Corpus/audit/README.md#复现与核对) · [R003 校验命令](Validation/README.md#r003-的两个规则集) · [完整 CI 步骤](../.github/workflows/ci.yml)
