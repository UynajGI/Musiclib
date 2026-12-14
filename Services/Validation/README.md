# 两声部对位校验与报告解读

输入 [ScoreData v1](../IO/README.md#从自己的-lean-乐谱导出)、两个声部下标和规则名。按[输入与返回值](#输入与返回值)运行，或用 [R003](#r003-的两个规则集) 比较两套规则。该谱例中的男低音与男高音从 B2–F♯3 同向上行到 E3–B3，形成平行五度。

校验器按两个声部换音与休止的时刻划分共同区间。`Musiclib.Validation.inspect rules cf cp` 在这些位置检查规则，并保留两个声部各自的事件下标。`Report.accepted` 表示整对声部通过所有硬规则，`Report.softPenalty` 是每次软命中的权重之和。

`accepted_iff` 证明通过等价于 `ValidCounterpoint rules cf cp`，`certify_iff` 证明此时 `certify` 恰能返回带这份证明的 `CertifiedScore rules`。[声部与规则](../../Syntax/RuleSet.lean) · [报告与证书](Check.lean)

| 规则名 | 哪些情况影响结果 |
| --- | --- |
| `first`、`second`、`third`、`fourth`、`fifth` | 五类练习都要求事件时值为正、两部总长相等、给定声部各音等长，并检查首尾音程与平行纯音程。每类另有自己的节奏和不协和音条件。上方声部跳进超过纯五度计软罚分。 |
| `chorale` | 事件时值为正且两部总长相等才通过。每次平行纯音程加 3 分，每次交叉或上声部大跳各加 1 分。 |
| `palestrina` | 同样要求正时值和等长，另外禁止平行纯音程。不协和音处理每次命中加 2 分，上声部大跳每次加 1 分。 |

命令行接受这七个名字。自己定义的 `CounterpointRuleSet` 可以直接传给 Lean 的 `inspect` 或 `certify`。[规则原文](../../Syntax/Species.lean) · [五类练习的正反例](Examples.lean)

## 输入与返回值

在仓库根运行 `lake build ScoreIO ScoreValidation`，然后使用 `lake env lean --run Services/Validation/Main.lean PROFILE CF_INDEX CP_INDEX SCORE.json`。输入谱是 ScoreData v1 的规范 JSON。下标从 0 起，两者须指向不同声部。第一个是定旋律 `cf`（配写的依据），第二个是对位声部 `cp`。[CLI](Main.lean) · [谱面格式](../IO/ScoreData.lean)

输入有效时，标准输出是一份 JSON。通过硬规则时退出码为 `0`，出现硬违规时为 `2`。格式错误、下标越界与未知规则名按输入错误处理。

| 字段 | 读法 |
| --- | --- |
| `accepted`、`penalty` | 前者表示是否通过硬规则，后者为软罚分总和 |
| `findings` 中的 `rule`、`hard`、`weight` | 规则名、硬软标记及权重。硬命中的权重为 `null` |
| `time` | 以四分音符为单位的 `[分子, 分母]` |
| `cfIndex`、`cpIndex` | 可选的定旋律和对位声部原事件下标 |

## R003 的两个规则集

先用固定的 music21 wheel 导入谱本。从仓库根分别检查男低音（下标 3）和男高音（下标 2）。[获取和导入](../Corpus/README.md#获取和导入)

```sh
score=Services/Corpus/data/chorales/scores/R003.json
lake env lean --run Services/Validation/Main.lean chorale 3 2 "$score"
lake env lean --run Services/Validation/Main.lean palestrina 3 2 "$score"
```

在两份输出里找 `rule = "parallel-perfect"`、`time = [24,1]`、`cfIndex = 30`、`cpIndex = 30` 的那一条。这里是全曲开始后第 24 个四分音符的位置，即原谱第 6 小节偏移 3。该处的 `chorale` 权重为 3，整对声部通过，退出码 `0`。`palestrina` 在这里有一条硬违规，退出码 `2`。CI 还逐份核对 `accepted`、总软罚分以及这条记录的硬软标记和权重。[回到原谱](../Corpus/audit/README.md#可回到原谱的反例) · [CI](../../.github/workflows/ci.yml)
