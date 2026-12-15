# Modern 模块与模型来源

本页按 `Musiclib.Modern.*` 模块整理序列、谱量化、随机过程和磁带算子的声明及其音乐/信号处理依据。数学模块索引见[Math 模块总览](../README.md#集合音程与变换网络)及[和弦几何、声学与演奏](../README.md#和弦几何声学与演奏)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Modern/Rows` | `blocks`、`reblock`、`blockAction`、`same_block`、`marginal_iff`、`pairing`：重排序列分块并核对统计量 | `Transformational.TotalSerialism`、`Tuning.FiveLimit` | `Math.Modern.Rows` |
| `Modern/Spectral` | `quantize`、`merge`、`pitch_strict_iff`、`partial_order`：有限谱、分音量化和序关系 | `Acoustics.Spectralism` | `Math.Modern.Spectral` |
| `Modern/Chance` | `Form`、`correlated`、`independent`、`two_clouds`、`duplicate_count`：有限随机过程与方差 | `Expectation.Xenakis` | `Math.Modern.Chance` |
| `Modern/Tape` | `splice`、`rewind`、`shift_fir`、`stretch_fir`、`causal_fir`、`commute_iff`：离散时间剪接与信号算子 | `Acoustics.Spectralism` | `Math.Modern.Tape` |

依赖列列出本库直接 imports。下面各节保留每组声明的论文、章节和取值条件。

比较重复先定观察单位：参数行按下标读，循环声部按相位读，离散信号按样本读。相同音高序列可以搭配不同的时值行；相同采样点也可能来自不同频率。对应定理见[变换与音列](../README.md#集合音程与变换网络)和[演奏与信号](../README.md#和弦几何声学与演奏)，具体编配见[风格与媒体](../../Syntax/README.md#风格与媒体)。

文献提供作曲技法和信号处理术语，分块、步长、量化网格、概率与信号例由本库选取。38.2 比较循环重排后的相位，38.3 按频率或音分检验误差，38.4 按正权路径检查终止，38.5 在离散采样时刻检查信号算子。[风格与媒体规则](../../Syntax/Styles/Sources.md)另按乐谱和播放记录核对。

## 38.2 序列、分组与相位

Milton Babbitt，[“Some Aspects of Twelve-Tone Composition (1955)”](https://doi.org/10.1515/9781400841226.38)，收录于 *The Collected Essays of Milton Babbitt*，Princeton University Press，2011，第 38–47 页。十二音行采用 [Serialism](../Transformational/Serialism.lean) 的 `rowAction` 和 `forms`。原形 P 保持原列，倒影 I 关于零轴取负，逆行 R 反转位置，逆行倒影 RI 同时进行这两种操作。[TotalSerialism](../Transformational/TotalSerialism.lean) 为各参数设置独立的位置置换。

[Rows](Rows.lean) 的 `blocks` 只要求保持位置是否同块的等价关系，允许整块交换。`reblock` 按置换的逆像读取列，`reblock_comp` 和 `blockAction` 给复合律与群作用，`reblock_forms` 把上述四种行变换应用到逆像位置。`same_block` 保持同块判据。`two_blocks` 将四个位置两两相邻分组，整体反转保块，交换中间两项破坏分块。`marginal_iff` 和 `pairing` 在单射假设下分别刻画边缘计数不变与逐项联合配对不变。

Steve Reich，[“Music as a Gradual Process (1968)”](https://doi.org/10.1093/acprof:oso/9780195151152.003.0004)，收录于 *Writings on Music 1965–2000*，Oxford University Press，2004，第 34–36 页。Russell Hartenberger，[“Clapping Music”](https://doi.org/10.1017/cbo9781316584965.014)，收录于 *Performance Practice in the Music of Steve Reich*，Cambridge University Press，2016，第 153–167 页。两篇文献提供渐进过程和相位偏移的音乐背景。`first` 给出每轮偏移 d 格的 n 格循环相位首返周期 n/gcd(n,d)。`sync` 和 `first_sync` 给共同回归的整除条件和最小正轮数。`interlock` 取 12 格移 2 和 8 格移 1，两个周期分别为 6、8，首次同步在第 24 轮。

## 38.3 量化、分音与采样

John Chowning，[“The Synthesis of Complex Audio Spectra by Means of Frequency Modulation”](https://doi.org/10.17743/jaes.1973.21.7.526)，*Journal of the Audio Engineering Society* 21(7)，1973，第 526–534 页。频率调制合成的候选频率沿用 [Spectralism](../Acoustics/Spectralism.lean) 的 `fm`，取有限阶对称边带频率的绝对值。`quantize` 以 200 音分作一全音，等分后取最近格点，半格取上。[Spectral](Spectral.lean) 的 `merge`、`pitch_strict_iff` 给同格合并和严格保序条件。`quarter_grid` 每全音分四格，0 与 24 音分同格，25 音分量化到 50。`partial_order` 要求基频大于相邻两分音的共同误差上界的两倍。

Miller Puckette，[*The Theory and Technique of Electronic Music*](https://doi.org/10.1142/6277)，World Scientific，2007。`alias_iff` 刻画复指数采样序列相等的充要条件，即两频率相差采样率的整数倍。`in_band` 限制到宽度恰为采样率的左闭右开区间，`sidebands` 给有限 FM 候选集的充分条件。`fm_sampling` 取载频 220 Hz、调制频率 110 Hz 和一阶边带，8000 Hz 采样时可辨。`fm_alias_across_band` 取采样率 220 Hz，110 Hz 在 `[0,220)` 内，330 Hz 在带外，两频率相差一个采样率，采样序列相同。

## 38.4 有限随机过程与声群

[随机音乐与声群来源](../Expectation/Sources.md#随机音乐与声群)列出 Iannis Xenakis 的 *Formalized Music* 修订版第 1 章 “Free Stochastic Music” 及 Last 与 Penrose 的 [*Lectures on the Poisson Process*](https://doi.org/10.1017/9781316104477)。[Xenakis](../Expectation/Xenakis.lean) 在半开时间窗内按起音点计数，窗前起音而延续至窗内的长音不产生新起音。[Chance](Chance.lean) 把方差结论推广到任意平方可积的实值随机变量。`correlated` 给全部有序对的协方差和，`independent` 在两两独立条件下给各层方差和。`two_clouds` 比较同方差的两独立声群与重复一层。`duplicate_count` 只取一份计数 X，假设其方差 v 为正，复制两次的总计数 X + X 方差为 4v，与独立两层的 2v 不同。

James R. Norris，[*Markov Chains*](https://doi.org/10.1017/CBO9780511810633)，Cambridge University Press，1997。库内 `Form` 用非负、行和不超过一的有限次随机矩阵表达曲段选择。行和缺额为当步终止概率。

从给定曲段出发，先区分许可转接与实际有正概率的转接。`reachable` 以正权路径刻画恰经指定步数到达指定终点的正概率，`rule_iff` 另要求每条许可边都有正权。`termination` 和 `total_probability` 说明所有初态均几乎必然终止当且仅当每个初态都能沿正权路径抵达缺额行。

`refrain_coda` 中主段自返概率为 1/2，进入尾声和当步终止的概率各为 1/4，尾声没有后继。从主段出发，恰在 0 次转移后终止的概率为 1/4，恰在 1 次转移后终止的概率为 (1/2) × (1/4) + 1/4 = 3/8。`refrain_terminates` 验证两个初态都可到达缺额行。`unbounded` 的单状态过程每次以概率 1/2 继续，几乎必然终止且终止步数无统一有限上界。

## 38.5 磁带与离散信号算子

Puckette 的 [*The Theory and Technique of Electronic Music*](https://doi.org/10.1142/6277) 和 Julius O. Smith III 的 [*Physical Audio Signal Processing*](https://www.dsprelated.com/freebooks/pasp/) 提供电子音乐与数字信号处理背景。[房间响应与混响](../Sound/Sources.md#房间响应与混响)列出 Allen 与 Berkley（1979）的脉冲响应卷积及库内离散延迟模型。

[Tape](Tape.lean) 在整数时轴上定义剪接、倒放、加窗颗粒、时移和插零伸缩。`splice_assoc` 要求中段时长非负，`rewind` 固定倒放轴。有限抽头卷积与时移交换，插零伸缩时各抽头延迟须同步伸缩，延迟全非负时满足因果性，分别见 `shift_fir`、`stretch_fir`、`causal_fir`。`commute_iff` 给出对任意信号沿用原延迟 d 的条件 md = d，m 为正整数伸缩倍数。`two_takes` 以间隔三格叠加两次回放。`old_delay_fails` 中单位脉冲延迟三格再伸缩两倍落在第六格，先伸缩再延迟三格则落在第三格，第六格信号为零。

### 反馈与输入相关的增益

正延迟反馈 `echo` 在非负整数时刻递归，`causal`、`linear`、`stable` 分别给因果性、线性及反馈系数绝对值小于一时的稳定界。`singular` 取零延迟单位反馈给出无解的标量方程。`signal_nonlinear` 以输入的绝对值作为增益，两份单位脉冲叠加后在原点的输出为 4，分别处理再叠加为 2。
