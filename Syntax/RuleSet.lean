/-!
# 参数化对位规则集

`PLAN.md` Stage 4：

* `structure CounterpointRuleSet` 描述一整套硬 / 软约束；
* `ValidCounterpoint (rules : CounterpointRuleSet) (cf cp : Voice) : Prop`；
* 软约束的惩罚函数 `Score(cp) = Σ wᵢ · Violationᵢ(cp)`。

校验器与求解器在 `Services/Validation`、`Services/Synthesis`，本模块只放语义。
当前为骨架文件。
-/

namespace Musiclib.Syntax

end Musiclib.Syntax
