# 拿一张谱来试

巴赫 BWV 269 开头四个声部同唱一拍。想看看这拍在谱上怎样写，可以先用 IO 导入弱起，刻成 PDF。想检查两个声部的音程，可以从 Corpus 取全曲，选出声部交给 Validation。以下五个服务都能单独运行。命令从仓库根目录执行。[研究计划](../PLAN.md)

| 入口 | 输入什么，能得到什么 |
| --- | --- |
| [IO · 读谱和刻谱](IO/README.md) | `ScoreData.encode` 和 `decode` 在 Lean 乐谱与 JSON 之间往返。MusicXML 保留支持子集的声部、拼写和时值；MIDI 回读只给键号与起止 tick；LilyPond 可刻谱，也能读回绝对音名、显式时值的子集。`check_render.py` 检查两份谱例的 PDF 和合成音频。 |
| [Validation · 查两声部的进行](Validation/README.md) | 指定 ScoreData 中的两个声部和规则名，得到能否通过、违规时刻与软罚分。`accepted_iff` 和 `certify_iff` 说明报告与 Lean 命题 `ValidCounterpoint` 的关系。 |
| [Synthesis · 配写声部](Synthesis/README.md) | `synthesize.py` 为第一类对位练习配写一个音域内的声部，Lean 检查硬规则与音域。`finite_search.py` 可以同时用多族乐段、节奏模板，输出给定有限域的最优谱和确切罚分，或一份覆盖全域的无解证明。两种证书都可单独交给 Lean。 |
| [Corpus · 从命中位置找回原谱](Corpus/README.md) | 固定 music21 10.5.2 的 wheel 包，导入 R001–R371，保留逐音定位。Lean 读回每份谱并检查所有人声配对，Python 重算三张统计表并复核六处原谱。原谱、全曲 JSON 和逐条记录放在本地数据目录或临时目录。 |
| [Formalization · 核对论文命题](Formalization/README.md) | 固定论文出处、Lean 目标 `PaperClaim` 和候选证明后，`workflow.py check` 重放证明并列出公理。人工对照论文的结论另行保存。四音集合例的人工记录仍为 `pending`。 |

## 复验

先编译服务模块。`FiniteSynthesis` 包含多模板搜索所需的候选表和示例。下面的测试同时运行第一类搜索和多模板搜索，覆盖求到解、无解、输入出错、Lean 拒绝错误候选，以及返回域内最优和不可行证书的情形。

```sh
lake build ScoreIO ScoreValidation FiniteSynthesis
lake env lean --error=hasSorry Services/Validation/Examples.lean
lake env lean --error=hasSorry Services/Synthesis/FirstSpecies.lean
python -m pip install -r Services/Synthesis/requirements.txt
lake env python -m unittest discover -s Services/Synthesis -p 'test_*.py' -v
python -m unittest discover -s Services/Formalization -p test_workflow.py -v
```

要亲自看求解结果，可运行这份多模板例子。`search.smt2` 是交给求解器的问题，`Optimal.lean` 是可复查的答案。

```sh
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
```

全量语料测试另需固定 wheel。先导入并回读 371 份谱，再从 Lean 的逐条记录重算计数。CI 还在 R003 的同一处平行五度上，用两个规则名分别核对校验器的退出码和 JSON。[导入测试](Corpus/README.md#验证) · [审计重放](Corpus/audit/README.md#复现与核对) · [R003 校验命令](Validation/README.md#r003-的两个规则集) · [完整 CI 命令](../.github/workflows/ci.yml)
