# 阶段 54：调性和声、复调、层级分析与各地传统

阶段 54 的 14 项任务已全部验收。起点为[阶段 53](PLAN5.md)验收后的 `4c80af8`，14 个证明模块均由 [Syntax](Syntax.lean) 导入。下表记录各项问题、结果和证明文件。按声明查阅见[阶段 54 的证明结果](THEORY.md#阶段-54-的证明结果)，按假设查阅见[模型条件](THEORY.md#模型条件)。

## 验收记录

以下两个提交均在远程构建环境 218 通过 `lake build Musiclib`、正式模块公理审计、[阶段 54 蓝图](Blueprint/src/p6.tex) 渲染和声明引用检查。统计是对应提交的整库结果：

| 提交 | 已验收编号 | 构建任务 | 正式模块 | 审计声明 | 蓝图引用 |
| --- | --- | ---: | ---: | ---: | ---: |
| `5698fc7` | 54.1–54.7、54.9、54.10、54.13 | 4443 | 398 | 30392 | 3253 |
| `e9de2ce` | 54.1–54.14（全部 14 项） | 4447 | 402 | 30791 | 3329 |

最终验收覆盖了任意长度的四部谱面读回（54.8）、吟诵音与归约前后旋律共同移调时归约关系的双向保持（54.13），以及严格模式下每个调区（含首区）都须有正格终止的证明（54.14）。`17a7738` 登记了 `e9de2ce` 的验收结果。

[公理审计](scripts/audit_axioms.lean)检查所有正式模块的公开和私有声明，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[蓝图引用检查](scripts/check_blueprint.lean)读取渲染生成的 `Blueprint/lean_decls`，在 `import Musiclib` 的环境中核对名称及 `sorryAx` 依赖。整库模块列表的生成方法见 [CI 工作流](.github/workflows/ci.yml)。

## 54.1–54.7：首批命题

### 调性和声与复调

| 编号 | 完成内容 | 证明入口 |
| --- | --- | --- |
| 54.1 | 大调功能语法加入原位导音减三和弦 `vii°` 的属功能读法，保留实际拼写；`parses_iff` 刻画有限和弦列，关闭新许可时恢复旧语言，并保留错误拼写或音程的反例。 | [LeadingToneGrammar.lean](Syntax/Harmony/LeadingToneGrammar.lean) |
| 54.2 | 分别刻画两主题先后呈示和同时呈示的双重赋格，检查主题入口、声部独立、答题、时序和结合段；先后呈示退化为原判据，同时呈示给出严格区分例。 | [JointExposition.lean](Syntax/Polyphony/JointExposition.lean) |
| 54.3 | 将第三类五音 `cambiata` 的许可放入整段不协和检查；每个受检音只使用原位相邻音和相应节拍，`old_iff_uncovered` 说明仍需旧规则处理的位置。 | [CambiataPassage.lean](Syntax/Counterpoint/CambiataPassage.lean) |

### 申克分析与调性音乐生成理论

| 编号 | 完成内容 | 证明入口 |
| --- | --- | --- |
| 54.4 | 将固定五帧的中断结构推广到含插入事件的原谱，核对两次起始、属支撑、下行收束和有序位置，并保留原事件回读。 | [InterruptedLine.lean](Syntax/Analysis/InterruptedLine.lean) |
| 54.5 | 对同一分组与拍号的合格读法按任意有限优先次序逐层比较线索；证明与字典序最优等价、非空和并列保持。 | [PreferenceOrder.lean](Syntax/Analysis/PreferenceOrder.lean) |

### 各地音乐传统的生成规则

| 编号 | 完成内容 | 证明入口 |
| --- | --- | --- |
| 54.6 | 在各自音高格上生成并识别带时值的分段旋法行进，保留中心、方向、枢纽音和收束；分别核对 Čahārgāh 与 Rast 的具名分支。 | [ModalPaths.lean](Syntax/Traditions/ModalPaths.lean) |
| 54.7 | 按周期位置加入落音许可；在给定终止条件下刻画 pathet 候选、lima 与 nem 的可区分条件，以及同步细分后的保留性质。 | [PathetCadence.lean](Syntax/Traditions/PathetCadence.lean) |

## 54.8–54.14：第二批命题

| 编号 | 完成内容 | 证明入口 |
| --- | --- | --- |
| 54.8 | 将功能树的三和弦接到实际四部配音，保留拼写、低音、音区、重叠声部身份和相邻解决；证明功能可读但配音失败的实例。 | [LeadingToneVoicing.lean](Syntax/Harmony/LeadingToneVoicing.lean) |
| 54.9 | 区分第五类弱位装饰与跨拍挂留，按原事件、准备起点、持续和解决时值检查；整段许可在原许可上严格收紧。 | [FifthSpeciesDuration.lean](Syntax/Counterpoint/FifthSpeciesDuration.lean) |
| 54.10 | 区分结构中断与谱面休止，在原声部时间线上核对中断前后的连续性和休止位置；相同删音可对应不同发声情况。 | [InterruptionRests.lean](Syntax/Analysis/InterruptionRests.lean) |
| 54.11 | 将分组分支数、节拍相位和特殊中心许可放入同一候选域；刻画先筛选再比较与先比较再筛选相符的充要条件，并处理无解和并列。 | [ConstrainedPreference.lean](Syntax/Analysis/ConstrainedPreference.lean) |
| 54.12 | 对具名旋法的变音和即兴路径检查移调、删去装饰后的骨干、中心和收束；证明指定骨干保持条件，并给出超出许可的反例。 | [ModalSkeleton.lean](Syntax/Traditions/ModalSkeleton.lean) |
| 54.13 | 对按音节分组的口传旋律明确辅助音插入和删去规则，证明骨干、分组、时值、歌词和终止条件的保持范围；共同移调双向保持归约关系。 | [OralOrnaments.lean](Syntax/Traditions/OralOrnaments.lean) |
| 54.14 | 区分调内离调和调区转换，在实际配音路径上检查调区边界、连续性和终止确认；严格模式要求每个调区（含首区）有正格终止。 | [TonalPaths.lean](Syntax/Harmony/TonalPaths.lean) |

## 阶段 54 的范围

各项验收以带量词的定理为依据。自拟谱例用于区分规则、展示并列读法和定位失败条件。原著规则、沿用的定义和本阶段新增的假设可从下列材料核对。

| 领域 | 原有定义与来源 | 本阶段的模型条件 |
| --- | --- | --- |
| 和声 | [功能区与三和弦](Syntax/Functional.lean) · [语言判据](Syntax/Language.lean) · [来源](Syntax/Harmony/Sources.md) | 大调原位导音减三和弦的属功能由许可参数控制。读回四部事件、检查相邻解决与确认调区终止分别有各自的前提。 |
| 对位与复调 | [双重赋格](Syntax/Polyphony/DoubleFugue.lean) · [五音型](Syntax/Counterpoint/Cambiata.lean) · [来源](Syntax/Polyphony/Sources.md) | 给定主题入口、答题和结合位置。第三类的例外只覆盖五音型的第二音，第五类的挂留要求同一原事件持续。 |
| 层级分析 | [中断与音区](Syntax/Analysis/Register.lean) · [层级](Syntax/Analysis/Hierarchy.lean) · [时间跨度偏好](Syntax/Analysis/SpanPreference.lean) · [GTTM 原文](PLAN4-GTTM.md) | 中断取三度线模型；分组、拍号、中心许可及偏好次序均由输入给定。TSRPR 6、7 的两种优先次序用于比较选择结果。 |
| 旋法与周期 | [旋法](Syntax/Traditions/Modal.lean) · [Čahārgāh](Syntax/Traditions/Persian.lean) · [Rast](Syntax/Traditions/Turkish.lean) · [爪哇周期](Syntax/Traditions/JavaCycle.lean) · [来源](Syntax/Traditions/Sources.md#巴厘与爪哇441) | 行进按音高格和分段许可检查，周期落音按给定位置表检查，口传装饰按音节及其总时值检查。 |

其他和弦转位、未分段总谱的层级推断、其他版本的落音表和装饰规则可作为独立研究问题。[阶段 12–22](PLAN3.md#验收范围与记录)停止的人工与实证事项沿用原记录。

## 相关入口

- [理论结果与边界](THEORY.md#阶段-54-的证明结果)
- [蓝图构建与声明检查](Blueprint/README.md#本地构建)
- [公理审计脚本](scripts/README.md#检查定理用了哪些公理)
- [阶段 53 计划](PLAN5.md)
