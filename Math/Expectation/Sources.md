# 音乐期待、旋律分段与随机音乐

## 暗示与实现

Eugene Narmour，*The Analysis and Cognition of Basic Melodic Structures: The Implication-Realization Model*，University of Chicago Press，1990。`Implication.lean` 采用 E. Glenn Schellenberg、Mayumi Adachi、Kelly T. Purdy 与 Margaret C. McKinnon 在 [Expectancy in Melody: Tests of Children and Adults](https://doi.org/10.1037/0096-3445.131.4.511)（2002，表 1、表 2 及相邻正文）给出的五项量化方法。

`assess` 假定前两音构成开放音程，第三音是候选实现。两段音程均按有向半音数计。至多五个半音预期同向且大小相似，至少七个半音预期改向且缩小。三全音的这两项返回 `none`。同向时大小差的容许值为三，改向时为二。转向同音反复计作改向，音区回归另要求严格反向，按距首音零、一、二个半音分别记三、二、一分。邻近性随第二段音程增加而减分，闭合度累计改向和缩小两项。

`return_excludes_shrinking` 解释五项预测间的一种冲突。一次回归只要获得正分，音程缩小就达不到闭合所需的阈值。`cde_continues` 与 `cdc_reverses` 可逐项对照表 1。`caf_closes` 与 `cab_continues_leap` 可对照表 2。五项保留为独立特征，听者如何整合特征仍需实验估计。

## 旋律分段

Emilios Cambouropoulos，[The Local Boundary Detection Model (LBDM) and its Application in the Study of Expressive Timing](https://www.ofai.at/papers/oefai-tr-2001-11.pdf)，2001，第 2.1 节、图 1。`Segmentation.lean` 按半音数、起音间隔、前音结束至后音开始的休止时值分别计算强度，三项的上限依次为十二个半音、四拍、四拍。这里一拍取四分音符。连续休止累加，附在随后发声的音上，末尾休止不参与计算。

相邻间隔的变化率为 `|x − y| / (x + y)`，二者均为零时取零。区间强度为本区间长度乘以左右变化率之和。每条曲线除以自身最大值，全零曲线保持为零。沿用图 1 的实验权重 1/4、1/2、1/4。实现选取严格局部极大值，端点复制自身作为缺失的邻居，因此端点与等高平台不切分。`isolated_peak` 证明平稳背景上单个增大的间隔产生强度峰值。`flatten_phrases` 证明按次序拼合分段可还原带前置休止的发声音列。`wholeToneLine` 的两个算例仅改变中间休止，分段分别为四音一组和两音一组。
