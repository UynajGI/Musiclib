# 第一类两声部对位作曲

给定定旋律和对位声部的音域，Z3 搜索每小节一个音的候选。Lean 把输入与候选具体化为两个 `Core.Voice`，用 `by decide +kernel` 构造 `Musiclib.Syntax.CertifiedScore (speciesRules .first)`，并单独证明对位声部的每个音都在请求音域内。规则直接取自 `Syntax.Species`。证书可以单独交给 Lean 复验，复验无需 Python 或 Z3。[第一类规则](../../Syntax/Species.lean) · [独立证书示例](FirstSpecies.lean)

## 搜索和导出

在仓库根目录使用 Python 3.12 或更新版本以及仓库指定的 Lean 工具链。`lake env` 为 Python 调用的 Lean 进程提供项目模块路径。以下命令为 `C4 D4 C4` 搜索音域 F4–C5（MIDI 65–72）内的对位声部。

```sh
python -m pip install -r Services/Synthesis/requirements.txt
lake build +Syntax.Species ScoreIO
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --low 65 --high 72 --certificate Result.lean > score.json
lake env lean --error=hasSorry Result.lean
```

`Result.lean` 保存两个具体声部、第一类证书 `certified` 和音域定理 `withinRange`。`score := certified.toScore` 取出 `Core.Score`，`scoreData := ScoreData.encode score` 编码为交换格式，定理 `recoverScore` 证明解码可取回原谱。标准输出由 Lean 从该 `scoreData` 生成，按定旋律、对位声部排序，可以交给谱面导出工具。[ScoreData 定义](../IO/ScoreData.lean) · [导出 MusicXML、MIDI 和 LilyPond](../IO/README.md)

## 搜索范围

| 参数 | 支持范围 |
|---|---|
| 声部与时值 | 定旋律含 1–8 个事件，一小节一音，时值统一为一个四分音符。搜索同样长度的对位声部。 |
| 记谱音高 | `C` 至 `B`，一个可选的 `#` 或 `b`，八度 `-1` 至 `9`，实际 MIDI 键须在 0–127。保留等音拼写，例如 `C#4` 与 `Db4` 的字母不同。 |
| 音域 | `--low`、`--high` 是对位声部的 MIDI 整数键，闭区间，默认为 60–84。两声部可在任一相对音区。 |
| 和声与进行 | 首音为纯同度／八度类或纯五度类，末音为纯同度／八度类。各小节用第一类允许的协和音程，禁止同向平行的同类纯音程。规则中的大于五度跳进计软惩罚，搜索只求可行解。 |
| 休止 | `rest` 可编码为 `Core.Event.rest`。第一类要求两声部各小节发声，含休止的定旋律在该搜索域无解。手工提交含休止的候选也会在 Lean 核验时失败。 |

Z3 根据各小节可用的拼写音高、和声音程类别和相邻小节的运动方向选解。成功证书的证明项由 Lean 内核从具体声部重新计算。音名经解析后只以固定字母构造子和整数写入 Lean。退出码 `0` 表示核验通过，`1` 表示 Z3 报告搜索域内无解，`2` 表示输入格式或参数越界，`3` 表示求解未定、核验或运行失败。无解是求解器报告，没有 Lean 不存在性证明。

## 多模板加权最优作曲

`FiniteSynthesis.Problem` 同时接受多个具名模板族。每族保留乐段、各段的槽位，以及每槽可选的书写音高、休止与精确时值。`Rule.hard` 接收任意带判定过程的 Lean 命题，`Rule.soft` 接收非负有理权重及计算违规次数的函数。两类规则均可访问定旋律、聚合声部和乐段边界。`legacyRules` 将既有规则集逐条转换。

```sh
lake build FiniteSynthesis
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
lake env python Services/Synthesis/finite_search.py --problem Musiclib.Synthesis.FiniteExample.impossible --certificate Infeasible.lean
lake env lean --error=hasSorry Infeasible.lean
```

Lean 枚举完整有限域，导出每候选的音域、逐条硬判定和每条软规则的精确权重与次数。SMT-LIB2 以该表约束候选下标和罚分，Z3 Optimize 最小化罚分。独立 Lean 证明从原问题重算音域、硬约束、分数与全域最优；无解时内核也验证全域不可行。输出 JSON 含规则记录、分段长度、精确分数和 ScoreData v1 谱面。示例在三个模板族的五个候选中得到两个乐段，最优罚分为 $1/2$。域的规模等于各族槽位选择数的乘积之和，适用于可完整枚举的域。

证书文件只依赖原问题和已构建的 Lean 模块。成功时，`Musiclib.Generated.FiniteCertificate` 命名空间提供具体的 `candidate` 和 `score`、具名定理 `optimal` 与 `exactCost`。给出原问题包含某旧规则集的证明后，`certifiedScore` 构造同一份谱面的 `CertifiedScore`。无解文件提供 `infeasible`，适用于整个给定域。两类文件均可单独用 Lean 重放。

`RealRule.soft` 的数学语义接受任意实数权重，`RealRule.hard` 接受任意命题。`Rule.toReal` 将可导出的有理规则映入该语义，`Problem.optimal_embedding` 证明可行性与分数嵌入后保留同一组最优解。

自定义问题时，在 Lean 模块中定义一个 `Musiclib.Syntax.FiniteSynthesis.Problem` 常量，构建该模块后将 `--module MyProject.Problem --problem MyProject.myProblem` 传给同一程序。可以复用任一现有 profile 并追加自定义规则。每次检查都调用完整规则列表。[示例问题](FiniteExample.lean) · [有限域与最优性](../../Syntax/FiniteSynthesis.lean)

## 独立检查与测试

`--candidate` 直接把给定声部送交同一证书生成器。下列第一条命令通过。第二条的前两小节为同向平行五度，Lean 拒绝该候选，进程返回 `3`。第三条的音域只容许八度平行进行，Z3 返回无解。

```sh
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --candidate G4 F4 C5
lake env python Services/Synthesis/synthesize.py C4 D4 C4 --candidate G4 A4 C5
lake env python Services/Synthesis/synthesize.py C4 D4 --low 72 --high 74
lake env python -m unittest discover -s Services/Synthesis -p test_synthesize.py -v
```
