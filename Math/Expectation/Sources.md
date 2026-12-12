# 音乐期待、旋律分段与随机音乐

## 暗示与实现

Eugene Narmour，*The Analysis and Cognition of Basic Melodic Structures: The Implication-Realization Model*，University of Chicago Press，1990。`Implication.lean` 采用 E. Glenn Schellenberg、Mayumi Adachi、Kelly T. Purdy 与 Margaret C. McKinnon 在 [Expectancy in Melody: Tests of Children and Adults](https://doi.org/10.1037/0096-3445.131.4.511)（2002，表 1、表 2 及相邻正文）给出的五项量化方法。

`assess` 假定前两音构成开放音程，第三音是候选实现。两段音程均按有向半音数计。至多五个半音预期同向且大小相似，至少七个半音预期改向且缩小。三全音的这两项返回 `none`。同向时大小差的容许值为三，改向时为二。转向同音反复计作改向，音区回归另要求严格反向，按距首音零、一、二个半音分别记三、二、一分。邻近性随第二段音程增加而减分，闭合度累计改向和缩小两项。

`return_excludes_shrinking` 解释五项预测间的一种冲突。一次回归只要获得正分，音程缩小就达不到闭合所需的阈值。`cde_continues` 与 `cdc_reverses` 可逐项对照表 1。`caf_closes` 与 `cab_continues_leap` 可对照表 2。五项保留为独立特征，听者如何整合特征仍需实验估计。
