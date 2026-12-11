# Synthesis — 可证作曲

目标（`PLAN.md` Stage 4）：把搜索交给外部 SMT/Z3，把结果回填成 Lean 侧的
`CertifiedScore (rules : RuleSet)`，使“作品”携带自己的正确性证明。

约定：

* 求解器只负责找候选赋值，不产生可信结论；
* 回填的每个约束都要在 Lean 中重新检查，失败则丢弃；
* 与 `Services/Validation` 共用同一套 `CounterpointRuleSet` 语义。

当前只有本说明文件。
