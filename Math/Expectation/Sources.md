# 音乐期待、旋律分段与随机音乐

## 暗示与实现

Eugene Narmour，*The Analysis and Cognition of Basic Melodic Structures: The Implication-Realization Model*，University of Chicago Press，1990。`Implication.lean` 采用 E. Glenn Schellenberg、Mayumi Adachi、Kelly T. Purdy 与 Margaret C. McKinnon 在 [Expectancy in Melody: Tests of Children and Adults](https://doi.org/10.1037/0096-3445.131.4.511)（2002，表 1、表 2 及相邻正文）给出的五项量化方法。

`assess` 假定前两音构成开放音程，第三音是候选实现。两段音程均按有向半音数计。至多五个半音预期同向且大小相似，至少七个半音预期改向且缩小。三全音的这两项返回 `none`。同向时大小差的容许值为三，改向时为二。转向同音反复计作改向，音区回归另要求严格反向，按距首音零、一、二个半音分别记三、二、一分。邻近性随第二段音程增加而减分，闭合度累计改向和缩小两项。

`return_excludes_shrinking` 解释五项预测间的一种冲突。一次回归只要获得正分，音程缩小就达不到闭合所需的阈值。`cde_continues` 与 `cdc_reverses` 可逐项对照表 1。`caf_closes` 与 `cab_continues_leap` 可对照表 2。五项保留为独立特征，听者如何整合特征仍需实验估计。

## 旋律分段

Emilios Cambouropoulos，[The Local Boundary Detection Model (LBDM) and its Application in the Study of Expressive Timing](https://www.ofai.at/papers/oefai-tr-2001-11.pdf)，2001，第 2.1 节、图 1。`Segmentation.lean` 按半音数、起音间隔、前音结束至后音开始的休止时值分别计算强度，三项的上限依次为十二个半音、四拍、四拍。这里一拍取四分音符。连续休止累加，附在随后发声的音上，末尾休止不参与计算。

相邻间隔的变化率为 `|x − y| / (x + y)`，二者均为零时取零。区间强度为本区间长度乘以左右变化率之和。每条曲线除以自身最大值，全零曲线保持为零。沿用图 1 的实验权重 1/4、1/2、1/4。实现选取严格局部极大值，端点复制自身作为缺失的邻居，因此端点与等高平台不切分。`isolated_peak` 证明平稳背景上单个增大的间隔产生强度峰值。`flatten_phrases` 证明按次序拼合分段可还原带前置休止的发声音列。`wholeToneLine` 的两个算例仅改变中间休止，分段分别为四音一组和两音一组。

## 语料估计与风格统计

Marcus T. Pearce 与 Geraint A. Wiggins，[Expectation in Melody: The Influence of Context and Learning](https://doi.org/10.1525/mp.2006.23.5.377)，*Music Perception* 23(5)，2006，377–405。`Corpus.lean` 使用文中讨论的 n 元组频数与可变阶上下文。`pitchClasses` 把单声部转为十二平均律音级序列，忽略休止、音区和等音拼写。也可以直接提供其他离散字母表的观测序列。

`collect` 从左到右滑动，记录给定上下文之后的每一次实际观测。同一首内重叠的上下文均参与计数，每首开始时清空历史。`estimate` 输出有理数条件频率。上下文缺少后继时为 `none`，有后继却未观测到所问事件时为 `some 0`。`train` 将各阶非空频数表接入 `InfoTheory.ContextModel`，采用已有的最长后缀回退。零阶用全体事件的频率，空语料用传入的先验。实现选取未平滑估计，文献模型中的其他平滑、混合及多视角机制留待单独建模。

`variation` 计算两组非空观测频率间的总变差距离。`style_support_gap` 给出第二组遗漏第一组某个事件时交叉熵和 KL 散度的值。两个音级序列 G–C–G–C–A、G–A–G–C–C 的主音频率均为 2/5，在 G 后的主音频率分别为 1 和 1/2。风格比较由选定的事件编码、语料和上下文决定。
