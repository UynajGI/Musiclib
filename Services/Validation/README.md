# Validation：两声部规则检查

`Services/Validation/Main.lean` 读取 ScoreData v1 JSON，选择两个不同声部，将 `CounterpointRuleSet` 的检查结果写成一行 JSON。纯函数接口位于 `Check.lean`：`inspect` 生成 `Report`，`Report.accepted` 只检查硬命中，`Report.softPenalty` 汇总软规则权重；`accepted_iff` 和 `certify_iff` 把报告与 `ValidCounterpoint`、`CertifiedScore` 对应起来。

## 命令

在仓库根构建服务模块后运行：

```sh
lake build ScoreIO ScoreValidation
lake env lean --run Services/Validation/Main.lean PROFILE CF_INDEX CP_INDEX SCORE.json
```

`PROFILE` 可取 `first`、`second`、`third`、`fourth`、`fifth`、`palestrina`、`chorale`。`CF_INDEX` 是定旋律声部下标，`CP_INDEX` 是对位声部下标，均从 0 起且必须不同。输入文件是 ScoreData v1 的规范 JSON；程序先反序列化，再要求 `toJson data == json`，因此额外字段、非规范编码和未知字段会被拒绝。

例如：

```sh
lake env lean --run Services/Validation/Main.lean first 0 1 score.json
```

## 输出和退出码

标准输出是压缩 JSON 对象：

```json
{"accepted":true,"penalty":0,"findings":[]}
```

`accepted` 表示没有硬命中；`penalty` 是所有软命中的权重和；`findings` 每项含：

- `rule`：规则标识；
- `hard`：是否为硬规则命中；
- `weight`：软命中的自然数权重，硬命中为 `null`；
- `time`：四分音符单位的 `[分子,分母]`；
- `cfIndex`、`cpIndex`：所选声部中的原事件下标，缺省为 `null`。

无硬违规返回 0，有硬违规返回 2。未知规则名、非自然数下标、相同声部、文件读取失败或格式错误通过 `IO.userError`/解码异常退出。源码没有为这些输入错误规定统一的数值退出码。

## 规则边界

五类 `speciesRules`、`palestrina` 和 `chorale` 的实际条件由 `Syntax` 中的规则集定义。Validation 只检查所选两声部和所选规则；搜索题目的音域、模板或有限域条件需要另读 Synthesis 证书。软罚分大于零仍可能 `accepted=true`。

## 交付证据

项目提供 `Examples.lean`、`Check.lean` 及 CI 中的 Lean 检查入口。未在当前 worktree 执行 `lake`/`lean`，因此本页不报告已通过的运行结果。可用仓库已有 ScoreData 文件和测试输入复查输出字段及退出码。
