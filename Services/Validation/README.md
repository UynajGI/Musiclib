# 两声部对位校验与报告解读

构建 `ScoreValidation` 后，使用以下接口检查一对声部并查询判定与证明的对应关系：

```lean
import Services.Validation.Check
open Musiclib.Validation

#check inspect
#check accepted_iff
#check certify
#check certify_iff
```

[命令行入口](Main.lean) 依次接收规则名、定旋律下标、对位声部下标和 `ScoreData` 文件。下标从零开始，必须指向两个不同的声部。字段说明见[输入与返回值](#输入与返回值)。

同一处平行五度为什么在一份报告里通过，在另一份里未通过？[R003](#r003-的两个规则集) 的男低音与男高音从 B2–F♯3 同向上行到 E3–B3，两套[对位规则](../../Syntax/README.md)都找到这次进行。`chorale` 加 3 分，`palestrina` 直接判为硬违规。复查时固定[谱面](../../Core/README.md)和声部顺序，只改变规则名。

`Musiclib.Validation.inspect rules cf cp` 按两个声部的事件边界划分共同区间。若一部长音持续到另一部换音之后，相邻区间中长音的事件号保持不变。`Report.accepted` 只看有无硬违规；`Report.softPenalty` 逐次累加软命中的权重。通过时罚分可以大于零，未通过时仍可读出软罚分。

`accepted_iff` 证明通过等价于 `ValidCounterpoint rules cf cp`，`certify_iff` 证明此时 `certify` 恰能返回带这份证明的 `CertifiedScore rules`。[声部与规则](../../Syntax/RuleSet.lean) · [报告与证书](Check.lean)

| 规则名 | 哪些情况影响结果 |
| --- | --- |
| `first`、`second`、`third`、`fourth`、`fifth` | 五类练习都要求事件时值为正、两部总长相等、给定声部各音等长，并检查首尾音程与平行纯音程。每类另有自己的节奏和不协和音条件。上方声部跳进超过纯五度计软罚分。 |
| `chorale` | 事件时值为正且两部总长相等才通过。每次平行纯音程加 3 分，每次交叉或上声部大跳各加 1 分。 |
| `palestrina` | 同样要求正时值和等长，另外禁止平行纯音程。不协和音处理每次命中加 2 分，上声部大跳每次加 1 分。 |

命令行接受这七个名字。表中的“上声部”按参数 `cp` 指定：`upper-leap-over-fifth` 检查该部相邻发声音高之差的绝对值是否超过 7 个半音；`voice-crossing` 检查同一时刻 `cf` 是否高于 `cp`。互换下标会改变检查对象。自定义的 `CounterpointRuleSet` 可直接传给 Lean 的 `inspect` 或 `certify`。[规则原文](../../Syntax/Species.lean) · [五类练习的正反例](Examples.lean)

## 输入与返回值

在仓库根运行 `lake build ScoreIO ScoreValidation`，然后使用 `lake env lean --run Services/Validation/Main.lean PROFILE CF_INDEX CP_INDEX SCORE.json`。输入谱是 ScoreData v1 的规范 JSON。下标从 0 起，两者须指向不同声部。第一个是定旋律 `cf`（配写的依据），第二个是对位声部 `cp`。[CLI](Main.lean) · [谱面格式](../IO/ScoreData.lean)

从[第一类对位搜索](../Synthesis/README.md#搜索和导出)得到 `score.json` 后，可直接运行 `lake env lean --run Services/Validation/Main.lean first 0 1 score.json`。也可用 [ScoreData v1](../IO/README.md#从自己的-lean-乐谱导出) 规范编码的其他谱。校验器只检查所选声部和规则；搜索题目另外指定的音域由证书中的 `withinRange` 核对。

输入有效时，标准输出是一份 JSON。通过硬规则时退出码为 `0`，出现硬违规时为 `2`。批处理时保留这两种输出，分别读取 `accepted` 和 `findings`。格式错误、下标越界与未知规则名按输入错误处理。

| 字段 | 读法 |
| --- | --- |
| `accepted`、`penalty` | 前者表示是否通过硬规则，后者为软罚分总和 |
| `findings` 中的 `rule`、`hard`、`weight` | 规则名、硬软标记及权重。硬命中的权重为 `null` |
| `time` | 以四分音符为单位的 `[分子, 分母]` |
| `cfIndex`、`cpIndex` | 各自在所选声部内从 0 起算的原事件下标，缺省为 `null`。例如命令行选 `3 2`，报告的 `30 30` 指 `voices[3][30]` 与 `voices[2][30]` |

## R003 的两个规则集

先用固定的 music21 wheel 导入谱本。从仓库根分别检查男低音（下标 3）和男高音（下标 2）。[获取和导入](../Corpus/README.md#获取和导入)

```sh
score=Services/Corpus/data/chorales/scores/R003.json
lake env lean --run Services/Validation/Main.lean chorale 3 2 "$score"
lake env lean --run Services/Validation/Main.lean palestrina 3 2 "$score"
```

在两份输出里找 `rule = "parallel-perfect"`、`time = [24,1]`、`cfIndex = 30`、`cpIndex = 30` 的那一条。这里是全曲开始后第 24 个四分音符的位置，即原谱第 6 小节偏移 3。该处的 `chorale` 权重为 3，整对声部通过，退出码 `0`。`palestrina` 在这里有一条硬违规，退出码 `2`。CI 还逐份核对 `accepted`、总软罚分以及这条记录的硬软标记和权重。[回到原谱](../Corpus/audit/README.md#可回到原谱的反例) · [CI](../../.github/workflows/ci.yml)
