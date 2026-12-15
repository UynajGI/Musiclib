# 声部搜索、整谱模板与最优性证书

[第一类对位](synthesize.py) · [整谱模板](templates.py) · [有限域搜索](finite_search.py) · [独立检查与测试](#独立检查与测试)

在 Lean 中复查整谱证书时，构建 `ScoreTemplates`，导入 [`Services.Synthesis.Templates`](Templates.lean)。检查有限候选表时，构建 `FiniteSynthesis`，导入 [`Services.Synthesis.FiniteTable`](FiniteTable.lean)，完整实例见 [FiniteExample](FiniteExample.lean)。

先确定题目要证明的结论。给定[定旋律](../../Core/README.md)后，第一类对位搜索可以交付一条满足硬规则和音域的旋律；给定整谱模板后，可以逐项检查旋律和其他声部的关系。若要声称“罚分最低”，还须把允许的模板、槽位选项和权重一起写入[有限域问题](../../Syntax/FiniteSynthesis.lean)。三类命令的输出如下。

| 题目 | 约束 | 结果 |
| --- | --- | --- |
| [第一类对位](#搜索和导出) | 定旋律、音域和硬规则 | 一个可行解与音域证明 |
| [赋格、爵士、Tihai](#赋格爵士与-tihai-的整谱证书) | 具名模板及其整谱条件 | 对给定题目的可行性证书 |
| [多模板比较](#多模板加权最优作曲) | 有限候选、硬规则与非负软权重 | 域内最低罚分或整个给定域无解 |

题目给出 C4、D4、C4 三个等长的音，要求另一部在 F4 到 C5 之间，每小节也唱一个音。这是第一类对位。`synthesize.py` 让 Z3 找一条符合硬规则的旋律，然后把题目和答案都写成 Lean 的 `Core.Voice`。Lean 用 `by decide +kernel` 逐条检查，生成 `Musiclib.Syntax.CertifiedScore (speciesRules .first)`，并另证每个音都在要求的音域内。证书可按[独立检查](#独立检查与测试)重放。[第一类规则](../../Syntax/Species.lean) · [证书示例](FirstSpecies.lean)

## 搜索和导出

在仓库根运行以下命令。需要 Python 3.12 或更新版本及仓库指定的 Lean 工具链。`lake env` 让 Python 启动的 Lean 找得到项目模块。这里的 MIDI 键号 65–72 对应题目里的 F4–C5。

```sh
python -m pip install -r Services/Synthesis/requirements.txt
lake build +Syntax.Species ScoreIO
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --low 65 --high 72 --certificate Result.lean > score.json
lake env lean --error=hasSorry Result.lean
```

打开 `Result.lean` 可看到两个具体声部、第一类证书 `certified` 和音域证明 `withinRange`。`score := certified.toScore` 取出整张谱，`scoreData := ScoreData.encode score` 把它转成 JSON 用的格式。`recoverScore` 证明读回来就是原谱。Lean 从这同一份 `scoreData` 写出标准输出，`score.json` 中先放定旋律，再放对位声部。[ScoreData](../IO/ScoreData.lean) · [刻谱与发声](../IO/README.md)

要看逐条命中，把 `score.json` 交给[校验器](../Validation/README.md#输入与返回值)，选 `first 0 1`。同一套[风格规则](../../Syntax/README.md)下，硬规则全部通过即可取得证书。跳进超过五度的软罚分仍会出现在报告中。要比较两条候选的罚分，须固定题目和规则；单次搜索没有要求 Z3 最小化这个数。

## 搜索范围

| 参数 | 支持范围 |
|---|---|
| 声部与时值 | 定旋律含 1–8 个事件，一小节一音，时值统一为一个四分音符。搜索同样长度的对位声部。 |
| 记谱音高 | `C` 至 `B`，一个可选的 `#` 或 `b`，八度 `-1` 至 `9`，实际 MIDI 键须在 0–127。保留等音拼写，例如 `C#4` 与 `Db4` 的字母不同。 |
| 音域 | `--low`、`--high` 是对位声部的 MIDI 整数键，闭区间，默认为 60–84。两声部可在任一相对音区。 |
| 和声与进行 | 首音为纯同度／八度类或纯五度类，末音为纯同度／八度类。各小节用第一类允许的协和音程，禁止同向平行的同类纯音程。规则中的大于五度跳进计软惩罚，搜索只求可行解。 |
| 休止 | `rest` 可编码为 `Core.Event.rest`。第一类要求两声部各小节发声，含休止的定旋律在该搜索域无解。手工提交含休止的候选也会在 Lean 核验时失败。 |

Z3 逐小节选可用音名，检查和声音程与相邻小节两声部的移动方向。写入 Lean 的只有解析后的字母构造子和整数，内核从这两个具体声部重新计算证明。退出码 `0` 表示核验通过，`1` 表示 Z3 在给定范围内找不到解，`2` 表示输入格式有误或参数越界，`3` 表示求解未定、核验失败或程序运行出错。这个第一类搜索的无解结果来自求解器，没有对应的 Lean 不存在性证明。

## 赋格、爵士与 Tihai 的整谱证书

先按上文安装 Z3，再构建 `ScoreTemplates`。下面三次运行都会把内核复查的 `ScoreData` 写到标准输出，`--certificate` 另存一份可以重放的 Lean 文件。

```sh
lake build ScoreTemplates
lake env python Services/Synthesis/templates.py fugue --certificate FugueResult.lean
lake env python Services/Synthesis/templates.py jazz --tonic 5 --certificate JazzResult.lean
lake env python Services/Synthesis/templates.py tihai --period 16 --gap 1 --certificate TihaiResult.lean
lake env lean --error=hasSorry -DautoImplicit=false JazzResult.lean
```

[Templates.lean](Templates.lean) 中的 `Templates.CertifiedScore` 接受任意 `Score → Prop` 规则，携带 `submitted` 整谱和规则在这张谱上成立的证明。`recoverScore` 把导出的数据与 `submitted` 对上。原有双声部第一类证书接口保留。

| 模板 | 求解范围与核验条件 |
|---|---|
| `fugue` | 固定 C4 E4 G4 各一拍，第二声部休止三拍后进答题。默认守调，用 `--real` 改成守音。内核按 `Fugue.strict` 重建答题、固定对题、进入时刻与各音时值，核对对题音域 48–72 和协和关系。证书另检查对题的三个键号互异且每音严格低于同拍答题音。|
| `jazz` | 指定主音 0–11，三拍分别为 ii⁷、V⁷、Imaj⁷。两声部严格从低到高，音域 48–76，逐拍检查 `Jazz.shell` 的三音、七音、避免音和跨度，每步移动至多两个半音。|
| `tihai` | 周期 1–96，间隔 0–96，同一乐句连续出现三次，每音一拍，允许的键为 60、62、64、67。要求末音起于紧接着的 Sam。16 拍间隔 1 得到 5 音乐句，间隔 0 时无解。搜索和证书都要求每句内部相邻音高不同。允许非相邻重复，零间隔时也允许前一句末音等于下一句首音。|

这三种模板只求可行解。无解返回 `1`，只反映搜索条件。测试会改动时值、答题进入、对题音程、导音、三次重复和周期，核验相应的否命题，并把缺音的候选交给内核实际拒绝。

## 多模板加权最优作曲

如果题目允许几种不同的节奏或乐段数，可把每种写成一个具名模板族，一起交给 `FiniteSynthesis.Problem`。一族里分几个乐段，每段有几个槽位，每槽能选哪些音符或休止、各有多长，都由题目指定。`Rule.hard` 给出可判定的 Lean 条件，`Rule.soft` 给出非负有理权重和计算违规次数的函数。规则能看见定旋律、拼好的对位声部和分段位置。现有的对位规则可用 `legacyRules` 逐条转入。

```sh
lake build FiniteSynthesis
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
lake env python Services/Synthesis/finite_search.py --problem Musiclib.Synthesis.FiniteExample.impossible --certificate Infeasible.lean
lake env lean --error=hasSorry Infeasible.lean
```

在[示例问题](FiniteExample.lean)中，三族模板分别产生 1、3、1 个候选。每族内将各槽的选择数相乘，再将各族数量相加。候选保留分段信息：同样的 C5、B♭4、C5 连成一段时违反“两段”条件，分成 C5 和 B♭4、C5 两段时通过。两个 C5 各计 1/4，合计 $1/2$。若中音换成 F4，另加 3/2；换成 C6 则超出音域。把中间一拍拆成两个半拍的模板又违反第一类节奏。

[FiniteTable.lean](FiniteTable.lean) 为每个候选列出音域、各条硬规则的真假、各条软规则的权重与次数。程序用 SMT-LIB2 把这张表交给 Z3 Optimize。读结果时先看 `status`：`optimal` 给出选中行，`unsat` 只给出状态。此例选中 `family = "two phrases"`，`phrases = [1,2]` 表示两段的事件数，`cost = [1,2]` 表示分数的分子与分母。将其中的 `score` 字段单独取出，才可按 [ScoreData v1](../IO/README.md#从自己的-lean-乐谱导出) 读写。

Lean 从原题核对选中行的音域、硬规则和分数，检查整个给定域，证明没有得分更低的可行谱。第二个问题 `impossible` 在“两段”之外又要求“三段”，所有候选都不可行。此时 `Infeasible.lean` 对同一域逐一排除候选。扩充模板、修改权重或改变分段条件后，都应按新问题重新搜索和核对证书。

只要有原问题和编译好的 Lean 模块，就能重查这两种证书。成功时，在 `Musiclib.Generated.FiniteCertificate` 中可找到 `candidate`、`score`，以及 `optimal`（域内最优）和 `exactCost`（准确罚分）。如果原题包含某个旧规则集，提供包含关系的证明，`certifiedScore` 就能给同一张谱构造 `CertifiedScore`。无解文件用 `infeasible` 指出给定域里没有可行候选。

数学定义允许 `RealRule.soft` 用实数权重、`RealRule.hard` 用任意命题。实际导出使用可判定的硬规则和有理权重。`Rule.toReal` 把这样的规则放回实数模型，`Problem.optimal_embedding` 证明可行候选、分数的对应和最优解都保留下来。

要搜索自己的模板，在 Lean 模块中定义一个 `Musiclib.Syntax.FiniteSynthesis.Problem` 常量并构建它，再传 `--module MyProject.Problem --problem MyProject.myProblem`。已有规则集和新写的规则可以放在一起，每份候选都会经过整张规则表。[多模板示例](FiniteExample.lean) · [有限域与最优性](../../Syntax/FiniteSynthesis.lean)

## 独立检查与测试

有自己的第二声部时，把音名放在 `--candidate` 后即可跳过搜索。

第一条命令的 G4–F4–C5 能通过。第二条配的是 G4–A4–C5，开头两小节形成同向平行五度，Lean 拒绝并返回 `3`。第三条把音域缩到只能平行走八度，Z3 报告无解。

最后三条依次检查第一类、有限域最优、赋格与爵士及 Tihai 模板。先按上文构建 `ScoreIO`、`FiniteSynthesis` 和 `ScoreTemplates`。

```sh
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --candidate G4 F4 C5
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --candidate G4 A4 C5
lake env python Services/Synthesis/synthesize.py C4 D4 --low 72 --high 74
lake env python -m unittest discover -s Services/Synthesis -p test_synthesize.py -v
lake env python -m unittest discover -s Services/Synthesis -p test_finite_search.py -v
lake env python -m unittest discover -s Services/Synthesis -p test_templates.py -v
```
