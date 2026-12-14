# Musiclib 阶段 53 计划（第五版）

本阶段逐项处理[全库理论手册](THEORY.md#待证命题)中列出的 15 组待证方向。每项在完成前先核对当前声明、定义域和原陈述；若目标为假，给出可机器核验的反例和修正后的精确命题。只有可编译、无 `sorry`、`admit` 或新增公理的结果才记为完成。涉及紧群或新范畴结构等超出现有数学库表示范围的目标，先建立足以陈述结论的类型和假设；不能由有限模型冒充一般定理。

| 阶段项 | 主题 | 现有入口 | 完成记录 |
| --- | --- | --- | --- |
| 53.1 | 任意回跳的展开终止与原事件定位 | [Repeats](Core/Repeats.lean) | 未开始 |
| 53.2 | 循环音阶嵌入的整数提升与谱对应 | [Scale](Math/Tuning/Scale.lean) | 未开始 |
| 53.3 | 良构性、共同音程词与 Myhill 判据 | [Myhill](Math/Tuning/Myhill.lean) · [Comparison](Math/Tuning/Comparison.lean) | 未开始 |
| 53.4 | 紧群函数的三阶相关重构 | [Triple](Math/SetTheory/Triple.lean) | 未开始 |
| 53.5 | 有限交换群的频谱铺砌判据 | [Fourier](Math/SetTheory/Fourier.lean) | 未开始 |
| 53.6 | 地址预层与时间窗解释的积比较 | [Diagram](Math/Topos/Diagram.lean) · [Forms](Math/Topos/Forms.lean) | 未开始 |
| 53.7 | 只在坐标同构下相容的局部下降 | [Descent](Math/Topos/Descent.lean) | 未开始 |
| 53.8 | 无保留音的删除与替换匹配判据 | [Edit](Syntax/Phrase/Edit.lean) · [Correspondence](Syntax/Phrase/Correspondence.lean) | 未开始 |
| 53.9 | 相邻花唱组之间的声调方向 | [Lyrics](Syntax/Phrase/Lyrics.lean) | 未开始 |
| 53.10 | 第三类 nota cambiata 五音许可 | [SpeciesEvidence](Syntax/Counterpoint/SpeciesEvidence.lean) | 未开始 |
| 53.11 | 工尺借读与古琴合法指法的联合存在性 | [Practice](Syntax/EastAsia/Practice.lean) | 未开始 |
| 53.12 | 卡纳提克上下行禁边与母表选择 | [Carnatic](Math/Global/Carnatic.lean) | 未开始 |
| 53.13 | 合并领答击点下的唯一延迟判据 | [Ensembles](Syntax/Traditions/Ensembles.lean) · [VoiceCycles](Syntax/Traditions/VoiceCycles.lean) | 未开始 |
| 53.14 | 连续三音指法评分与状态转移等价 | [Fingerings](Syntax/Instruments/Fingerings.lean) · [Paths](Syntax/Instruments/Paths.lean) | 未开始 |
| 53.15 | 小数半音移调及音域对应 | [Transposition](Syntax/Instruments/Transposition.lean) | 未开始 |

## 每项验收条件

每项须同时满足以下条件：

1. 将原问题改写为 Lean 可表达的定义、定理或反例，注明量词、输入域、等价关系及必要假设。
2. 复用现有数学对象；有接口缺口时，先补一个有音乐解释且能独立复用的定义。
3. 对原断言完成双向证明，或给出反例并精确刻画成立范围。仅证明一个方向时明确拆成子目标，不把整项标为完成。
4. 在远端 218 或 GitHub Actions 编译，并由 CI 审计全部传递公理。标准传递公理限 `propext`、`Classical.choice`、`Quot.sound`。
5. 更新对应模块来源说明、本表进度与[全库理论手册](THEORY.md)，保留原计划、来源和未解决部分。

## 推进次序

- **A 记谱与离散数学：53.1–53.5。** 先处理有限状态语义、循环整数提升和有限交换群结果，再判断三阶相关的紧群推广需要补充哪些调和分析定义。
- **B 局部结构与句法规则：53.6–53.10。** 定义比较函子及等变粘合；随后处理编辑匹配、跨音节观察和第三类对位例外。
- **C 乐谱规则与演奏接口：53.11–53.15。** 联合两类演奏约束、给方向禁边加约束，形式化合并观察的可辨识条件，再核指法代价和小数半音坐标。

每组可拆成多个独立声明，但同一接口由单一维护者负责。实施时按小批次集成，验证在异步环境执行；不在本机运行 Lean、Lake、LSP 或其间接测试。研究判断不受“15 组”计数约束：若原命题错误或缺少一致的模型，登记经证实的修正结果，继续下一个条目。

## 范围界线

本阶段只覆盖 53.1 至 53.15。原始命题见[记谱与数学结构](THEORY.md#记谱与数学结构)和[乐句、配写与演奏](THEORY.md#乐句配写与演奏)。[模型条件](THEORY.md#模型条件)中的十类扩展、原典校勘、听者实验、原谱采集和独立人工审阅均不在本阶段范围内。阶段 12–22 原有七项非理论停止事项继续保持原状态。
