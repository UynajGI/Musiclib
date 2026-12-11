# Validation — 规则校验器

目标（`PLAN.md` Stage 4）：给定 `CounterpointRuleSet` 与一份 `Score`，在纯 Lean 内核里
判定 `ValidCounterpoint`，不依赖外部求解器，也不产生 `sorry`。

约定：

* 输入是 `Core.Time.Score` 与 `Syntax.RuleSet.CounterpointRuleSet`；
* 输出是可判定的 `Bool` 或 `Decidable` 实例，硬约束与软约束分开报告；
* 不做审美判断，只报告违规位置与计数。

当前只有本说明文件。
