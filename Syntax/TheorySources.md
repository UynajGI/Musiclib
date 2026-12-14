# 从整谱判定到有限候选的概率选择

从[句法手册](README.md#搜索与跨理论比较)进入本页时，先确认抽样对象。若同一乐谱有两种互斥推导，该谱的概率是两种推导的概率之和；另一份谱即使拥有概率最高的单条推导，合计后也可能排在后面。对应的分布与观察映射见[认知与概率](../Math/README.md#认知与概率)。

同一题目可以询问三个问题。指定的推导是否有效？某种材料在几首作品中出现？合规的候选中哪些罚分最低？下文分别以树、作品和带分段的候选为计数单位。

## 和声推导与整谱

[Grammar.lean](Grammar.lean) 为 [Functional.lean](Functional.lean) 已选取的 Rohrmeier [调性和声句法](https://doi.org/10.1080/17459737.2011.573676) 规则 4–10 提供自底向上的判定。`recognize_iff` 的两个方向分别保证通过检查的分析树都有相应推导，以及每份推导都能通过。和弦限大调正三和弦的密集原位排列，左右分支和中心位置由分析者给出。IV–V–I 能由这套规则推出，直接 IV–I 缺一条产生式。在 [Chromatic.lean](Harmony/Chromatic.lean) 的另一套终止规则中可以单独讨论变格终止。

`triadScore` 把等时值的和弦按高、中、低声部分开。`triadScore_injective` 证明三条声部合起来能唯一确定逐拍的三和弦。`checkScore_iff` 要求正时值、推导成立、次序与谱面完全一致。

[EnsembleChecks.lean](EnsembleChecks.lean) 处理四部和声题。以 `Examples.authentic` 为例，女高音 B4 上行到 C5，低音 G2 到 C3。在 `Examples.wrongSeventh` 中，女低音由 F4 到 E4 改为 F4 到 G4，男高音由 D4 到 C4 改为 D4 到 E4。两个外声部仍给出相同的完全正格终止读法，四部规则会发现属七和弦的七音错误上行。`inner_parts_matter` 同时检查两张谱。`seventh_diagnosis` 逐项检查第二份的和弦配置、功能连接、声部进行与终止，找出唯一违反七音解决要求的 F4 到 G4。若候选恰好只有这两份，`cadence_probability` 证明无论给两者怎样的实数代价，任意正温度下第一份的概率都是 1，第二份都是 0。题目还固定一个声部，核对拍号列表的总长和逐段和声时值。`written_span` 连接移调乐器的谱面时长与实音时长。该题型的和声窗要求各声部在整个窗口保持同一发音事件。带经过音的谱应另划窗口或使用[自由对位规则](Polyphony/Free.lean)。

## 音乐材料的重复与语料计数

一个动机在同一首作品中重现多次，会增加出现次数。按含该动机的作品计数时，这首作品只贡献一次。

Hiller 与 Isaacson 的计算机作曲实验和 David Cope 的音乐风格研究提出了两类可分开检验的问题。哪些候选满足规则？哪些音型在同一风格的多首曲子中反复出现？参见 [早期算法作曲实验史](https://doi.org/10.1162/COMJ_a_00068) 和 Cope 的 *Experiments in Musical Intelligence*（A-R Editions，1996，[书评及书目信息](https://doi.org/10.1017/S1355771897210101)）。这里的窗口、权重和代价由本库定义。

[StyleProfile.lean](StyleProfile.lean) 采用逐声部的有向记谱音程和时值序列。例子中的 C–D 在第一首重复两次，第二首的 G–A 保持相同音程和节奏，第三首 E–F 的半音数不同。按曲计数得到 2/3。把 C 和 D 分到两个声部，窗口就无法跨部命中。`share` 对空语料返回 `none`。对二值特征，候选与语料中各曲意见相反的比例就是这一项的代价。`Profile` 可将音高、节拍、和声、织体等不同的整谱判据分成必需条件与带权偏好。

## 有限候选的概率与最优性

先剔除违反硬规则的候选，再在其余候选上按代价赋权。若没有可行项，总权重为零。若同一份谱有多个分段，按谱汇总的结果另见[同谱解释](Bridges/Sources.md)。

[Math.Cognition.Ensemble](../Math/Cognition/Ensemble.lean) 采用有限 Gibbs 分布。每个候选给出能量 $E(x)$、可行性和正温度 $T$。可行项的权重为 $\exp(-E(x)/T)$，其余权重为零。`partition_pos` 证明总权重为正当且仅当存在可行项。`cooling` 比较两个可行项的对数概率比。`free_energy_minimum` 从已有的[交叉熵不等式](../Math/Cognition/InfoTheory.lean) 推出自由能极小原理。熵以比特为单位，乘上 $\ln 2$ 后采用自然对数，故目标为 $\mathbb{E}[E]-T(\ln 2)H$。数学背景可参见 [Jaynes，Information Theory and Statistical Mechanics，1957](https://doi.org/10.1103/PhysRev.106.620)。

[Conditional.lean](Conditional.lean) 把 [FiniteSynthesis](FiniteSynthesis.lean) 的有限候选和有理代价嵌入实数模型。`mode_iff_optimal` 证明在正温度下，最概然候选恰好是满足硬约束且总罚分最低的候选。具有相同族名与分段的相同候选只计一次。不同分段有可能对应同一张乐谱，这一定理比较的是候选的概率。

## 音高以外的序列

[TotalSerialism.lean](../Math/Transformational/TotalSerialism.lean) 延伸已有的十二音行。作品史背景见 [Milton Babbitt and ‘Total’ Serialism](https://doi.org/10.1017/9781108592116.008)。本库取四个长度相同的序列作数学练习。音高行采用原形、倒影、逆行与逆行倒影，时值、力度与音色可分别按任意置换重排。`Series.once` 证明每一项恰好出现一次，`Plan.duration_invariant` 证明打乱时值不改变总时长。`Plan.voice` 向 `Core.Voice` 投影音高与时值，力度和音色留在 `Plan.event`。`study` 采用自拟时值和力度序列，音色用十二个可区分的编号表示。
