# Synthesis：搜索候选与生成 Lean 证书

本目录有三类程序：`synthesize.py` 生成第一类对位，`templates.py` 生成具名整谱模板，`finite_search.py` 在 Lean 定义的有限候选域中求最小软罚分或证明无解。Python 负责枚举/调用 Z3，生成的 Lean 文件再由内核检查。Z3 的“可行”或“最优”本身不是 Lean 证明；证书步骤必须另行执行。

依赖：`Services/Synthesis/requirements.txt` 固定 `z3-solver==5.5.0.0`。命令还需要仓库工具链和已构建的对应 Lean 模块。以下命令均为源码提供的入口，未在当前 worktree 运行。

## 第一类对位

```sh
python -m pip install -r Services/Synthesis/requirements.txt
lake build ScoreIO
python Services/Synthesis/synthesize.py C4 D4 C4 --low 65 --high 72 --certificate Result.lean > score.json
lake env lean --error=hasSorry Result.lean
```

位置参数是 1–8 个定旋律事件，格式为 `A-G`、可选 `#`/`b` 和八度 `-1` 至 `9`；也可写 `rest`。默认对位音域为 MIDI 60–84，`--low/--high` 是闭区间且必须在 0–127。`--candidate` 跳过 Z3，直接核验给定对位；`--certificate` 写出 Lean 证书。

程序把每个事件编码为一个四分音符，候选声部和定旋律长度相同。搜索检查首尾纯音程、第一类协和音程和同向平行纯音程。声部中有休止时，搜索域会因 `choices` 为空而无解；Lean 证书还要求每个对位事件为发声音符。

成功时标准输出是 ScoreData v1 JSON，并由 `check_lean` 从同一 Lean 源码导出。`Result.lean` 包含 `cantus`、`counterpoint`、`certified`、`withinRange`、`scoreData` 和 `recoverScore`。退出码：0 为生成并通过 Lean 检查；1 为 Z3 `unsat`；2 由 argparse 输入错误产生；3 为 Z3 未知、Lean 核验失败、导入/文件/超时等运行错误。

## 具名模板

`templates.py` 的模板命令由其 argparse 定义；源码和测试覆盖 `fugue`、`jazz`、`tihai`。典型流程：

```sh
lake build ScoreTemplates
lake env python Services/Synthesis/templates.py fugue --certificate FugueResult.lean
lake env python Services/Synthesis/templates.py jazz --tonic 5 --certificate JazzResult.lean
lake env python Services/Synthesis/templates.py tihai --period 16 --gap 1 --certificate TihaiResult.lean
lake env lean --error=hasSorry JazzResult.lean
```

每次运行把可复核的 ScoreData 写到标准输出，`--certificate` 写出 Lean 证书。模板的具体参数、候选域和规则以 `templates.py`、`Templates.lean` 及测试为准；程序只承诺在给定域中寻找可行解，不承诺全局音乐学结论。无解与证书失败应以实际退出码和诊断为准。

## 有限域最优搜索

`finite_search.py` 先用 Lean 的 `table taskProblem` 导出候选规则表，转为 SMT-LIB2，调用 Z3 Optimize，再生成由 Lean 重算的证书。

```sh
lake build FiniteSynthesis
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
lake env python Services/Synthesis/finite_search.py \
  --module Services.Synthesis.FiniteExample \
  --problem Musiclib.Synthesis.FiniteExample.impossible \
  --certificate Infeasible.lean
lake env lean --error=hasSorry Infeasible.lean
```

`--module` 和 `--problem` 必须是合法 Lean 限定名，默认值在脚本中定义。`--smt` 写出 SMT-LIB2（并附 `(check-sat)`），`--certificate` 写出 Lean 证书。可行时输出 `status=optimal`、候选行索引、表中候选字段和 ScoreData `score`；证书包含 `optimal` 与 `exactCost`。无解时输出 `status=unsat`，证书包含对 `taskProblem.domain` 的逐候选不可行证明。

规则表中的硬条件必须可判定，软规则使用非负有理权重。Z3 求得的行和分数会由 `taskProblem.verify`、`decide +kernel` 与 `Optimal` 在 Lean 中重算。修改模板、权重或规则后应重新生成 SMT 与证书；旧证书不代表新问题。

## 测试与限制

仓库提供：

```sh
python -m unittest discover -s Services/Synthesis -p 'test_synthesize.py' -v
python -m unittest discover -s Services/Synthesis -p 'test_finite_search.py' -v
python -m unittest discover -s Services/Synthesis -p 'test_templates.py' -v
```

测试覆盖模板渲染、输入边界、可行/无解、篡改候选和 Lean 证书路径。当前文档不声称这些命令已在本轮通过。搜索只证明脚本实际编码的有限域条件；它不会自动证明更大音域、未枚举规则或不存在性超出该域的结论。
