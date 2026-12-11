# Validation · 双声部对位校验器

`Musiclib.Validation.inspect rules cf cp` 按事件起止时刻对齐两个人声，保留原事件下标，在共同的有理时间轴上给出规则命中。`Report.accepted` 表示没有硬违规，`Report.softPenalty` 是所有软命中的权重之和。`accepted_iff` 证明接受等价于 `ValidCounterpoint rules cf cp`，`certify_iff` 证明 `certify` 恰在此时返回携带该证明的 `CertifiedScore rules`。[规则类型](../../Syntax/RuleSet.lean) · [校验与证书](Check.lean)

| 命令行规则集 | 检查内容 |
| --- | --- |
| `first`、`second`、`third`、`fourth`、`fifth` | 五类练习共用正时值、两部等长、定旋律等时、首尾与平行纯音程等硬约束。节奏及不协和音处理随类别变化，超过纯五度的上声部跳进计软罚分。 |
| `chorale` | 正时值与两部等长为硬约束。平行纯音程、声部交叉、上声部大跳每次分别加 3、1、1 分。 |
| `palestrina` | 正时值与两部等长、平行纯音程为硬约束。不协和音处理和上声部大跳每次分别加 2、1 分。 |

自定义 `CounterpointRuleSet` 可以直接传给 Lean 的 `inspect` 或 `certify`。命令行接收表中七个名字。各剖面的判定范围由其列出的谓词确定。[各规则的定义](../../Syntax/Species.lean) · [五类练习和正反例](Examples.lean)

## 输入与返回值

先运行 `lake build ScoreIO ScoreValidation`。命令格式为 `lake env lean --run Services/Validation/Main.lean PROFILE CF_INDEX CP_INDEX SCORE.json`。两个下标必须互异，均从 0 计。第一个声部充当定旋律 `cf`，第二个充当对位声部 `cp`。输入文件采用 ScoreData v1 的规范 JSON。[CLI](Main.lean) · [ScoreData](../IO/ScoreData.lean)

有效输入的标准输出是一份 JSON，含 `accepted`、`penalty` 和 `findings`。每条 finding 给出 `rule`、`hard`、`weight`、四分音符单位的 `time = [分子, 分母]` 及可选的 `cfIndex`、`cpIndex`。硬命中的 `weight` 为 `null`。接受返回 `0`，有硬命中返回 `2`。解析失败、越界下标和未知规则集会报输入错误。

## R003 的两个规则集

按语料说明从固定 wheel 导入后，从仓库根运行以下命令。R003 的男低音下标是 3，男高音下标是 2。[固定语料的获取与导入](../Corpus/README.md#获取和导入)

```sh
score=Services/Corpus/data/chorales/scores/R003.json
lake env lean --run Services/Validation/Main.lean chorale 3 2 "$score"
lake env lean --run Services/Validation/Main.lean palestrina 3 2 "$score"
```

在全曲时刻 `t = 24`（从零起算，以四分音符为单位，原谱第 6 小节偏移 3），B2–F♯3 同向进入 E3–B3。两份报告均有 `rule = "parallel-perfect"`、`time = [24,1]`、`cfIndex = 30`、`cpIndex = 30` 的记录。`chorale` 为此加 3 分，整对声部通过硬检查，退出码 `0`。`palestrina` 将此记为硬违规，退出码 `2`。CI 检查两份报告的 `accepted`、总软罚分及这条记录的硬软标记和权重。[原谱定位与审计表](../Corpus/audit/README.md#可回到原谱的反例) · [CI](../../.github/workflows/ci.yml)
