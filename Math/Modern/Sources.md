# 现代风格与媒介音乐的形式模型

本目录区分来源中的作曲技法或信号处理概念，以及本库额外选定的离散数学模型。章节所用音列、阈值、概率和信号均为可核验的教学构造，不作为原作或实验记录的转写。

## 38.2 序列、分组与相位

Milton Babbitt, [“Some Aspects of Twelve-Tone Composition (1955)”](https://doi.org/10.1515/9781400841226.38), 收录于 *The Collected Essays of Milton Babbitt*, Princeton University Press, 2011, pp. 38–47。用于十二音行的序列语境；`Math/Transformational/Serialism.lean` 的 P/I/R/RI 则明确选用固定零倒影轴和有限列反转，不声称穷尽十二音理论中全部移调、倒影与组合操作。

Steve Reich, [“Music as a Gradual Process (1968)”](https://doi.org/10.1093/acprof:oso/9780195151152.003.0004), 收录于 *Writings on Music 1965–2000*, Oxford University Press, 2004, pp. 34–36；以及 Russell Hartenberger, [“Clapping Music”](https://doi.org/10.1017/cbo9781316584965.014), 收录于 *Performance Practice in the Music of Steve Reich*, Cambridge University Press, 2016, pp. 153–167。它们提供渐进过程、相位偏移与《Clapping Music》的音乐语境。`Rows.lean` 的 `period`、`first_sync`、`interlock` 是有限循环群上首返与同步的精确算术模型；`interlock` 用 12 位移 2 与 8 位移 1 构造首个共同回归为 24 轮的例子。`blocks`、`same_block` 将保持既定等价类关系的置换刻画为子群；`two_blocks` 给出保留两组相邻索引的反转及跨组交换反例。它们不分析具体录音中的速度漂移或演奏误差。

## 38.3 量化、分音与采样

John Chowning, [“The Synthesis of Complex Audio Spectra by Means of Frequency Modulation”](https://doi.org/10.17743/jaes.1973.21.7.526), *Journal of the Audio Engineering Society* 21(7), 1973, pp. 526–534。文章讨论频率调制合成及其控制频谱的应用。`Math.Acoustics.Spectralism.fm` 采用有限阶对称边带集合；`Spectral.lean` 的 `sidebands` 证明满足正采样率和带宽上界时，该有限候选集中的复指数采样唯一。

Miller Puckette, [*The Theory and Technique of Electronic Music*](https://doi.org/10.1142/6277), World Scientific, 2007。用于采样与数字信号处理背景。`alias_iff` 直接刻画本库复指数采样的频差等价类，`in_band` 限制在宽度为采样率的左闭右开频带，`fm_sampling` 以 440 Hz 载频、110 Hz 调制和一阶边带展示：8,000 Hz 下可辨识，220 Hz 下 330 Hz 与 550 Hz 混叠。`Spectral.lean` 的 `quarter_grid` 与 `pitch_strict_iff` 是以 200 音分等分的最近格点模型，含半格向上取整；参考频率、格点数和偏差条件由命题显式给定，不将量化近似说成知觉普遍规律。

## 38.4 有限随机过程与声群

Iannis Xenakis, [*Formalized Music: Thought and Mathematics in Composition*](https://monoskop.org/images/7/74/Xenakis_Iannis_Formalized_Music_Thought_and_Mathematics_in_Composition.pdf), revised edition, Pendragon Press, 1992, Chapter 1, “Free Stochastic Music”。`Math/Expectation/Xenakis.lean` 的 `duet`、`adjacent_windows`、`timbre_cells` 和 `sustained_note_adds_no_attack` 以起音而非持续声部计数；既有 `Math/Expectation/Sources.md` 登记 *Achorripsis* 的 196 格、每格平均事件数 0.6 的文献例及其模型限制。

Günter Last and Mathew Penrose, [*Lectures on the Poisson Process*](https://doi.org/10.1017/9781316104477), Cambridge University Press, 2017。`Xenakis.lean` 的 `Clock` 采用齐次泊松窗计数，`attacks`、`sounding`、`conditional_counts` 与 `marked_pairs` 在相应独立、同分布和可积条件下给出均值、二阶阶乘矩及声群配对关系。

James R. Norris, [*Markov Chains*](https://doi.org/10.1017/CBO9780511810633), Cambridge University Press, 1997。用作有限状态转移过程的一般背景。`Chance.lean` 的 `Form` 是有限状态、非负、行和不超过一的次随机矩阵；行和缺额解释为终止概率。`reach`、`reachable` 按起点、终点和步数刻画正概率路径，`rule_iff` 另要求每条许可边都有正权；`termination` 和 `total_probability` 证明所有初态的存活概率趋零当且仅当可达缺额行，并把有限时段累计终止概率与存活概率互补联系起来。`refrain_coda` 给两状态终止例，`unbounded` 给概率趋零却无统一有限步上界的单状态反例。`two_clouds` 在二阶可积条件下比较独立且方差相等的两群与完全重复同一计数的总方差。路径权重、声群独立性和状态转移均属于本库的离散概率模型。

## 38.5 磁带与离散信号算子

Miller Puckette, [*The Theory and Technique of Electronic Music*](https://doi.org/10.1142/6277), World Scientific, 2007；另参 Julius O. Smith III, [*Physical Audio Signal Processing*](https://www.dsprelated.com/freebooks/pasp/)。两者提供电子音乐及数字信号处理背景。`Tape.lean` 将信号定义为整数时间到实数的函数，`splice_assoc` 给固定拼接段的结合律，`rewind` 给固定反转轴的二次复原；`fir`、`shift_fir`、`stretch_fir`、`causal_fir` 分别描述有限抽头卷积的时移相容、抽头同步伸缩和因果性。`commute_iff` 精确给出一般时移与按正整数倍插零伸缩交换的条件，`two_takes` 用单位脉冲核对间隔三的双次回放并展示不交换。正延迟递归 `echo` 的 `causal`、`linear` 和 `stable` 对应有限过去依赖、线性叠加和绝对值小于一时的几何稳定界；`singular` 与 `signal_nonlinear` 分别给零延迟反馈无解和信号依赖增益破坏叠加的例子。所有结论限于所定义的离散算子，不涵盖连续磁带动力学、带噪设备或一般非线性反馈。
