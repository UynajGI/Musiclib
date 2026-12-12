# 声学模型、量纲与来源

## 弦、气柱和模态

- [OpenStax，《University Physics》，弦上的波速](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.04%3A_Wave_Speed_on_a_Stretched_String)及[驻波和共振](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.07%3A_Standing_Waves_and_Resonance)。`StringModel` 在两端固定、均匀柔弦和小振幅近似下取波速 `c = √(T/μ)`、基频 `c/(2L)`，张力用 N、线密度用 kg/m、长度用 m、频率用 Hz。`shape` 给出单位振幅振型，位置区间为 `[0,L]`。
- [OpenStax，《College Physics》17.5，气柱驻波](https://phys.libretexts.org/Bookshelves/College_Physics/College_Physics_1e_(OpenStax)/17%3A_Physics_of_Hearing/17.05%3A_Sound_Interference_and_Resonance-_Standing_Waves_in_Air_Columns)。`Pipe` 采用等截面理想管，忽略端部修正。两端开口的基频为 `c/(2L)`，单端封闭的基频为 `c/(4L)`。后者只保留奇次谐波。两类模型的编号都从 0 开始。
- [Julius O. Smith III，《Physical Audio Signal Processing》，Modal Expansion](https://www.dsprelated.com/freebooks/pasp/Modal_Expansion.html)。`Mode` 采用自由衰减解 `A exp(−dt) cos(2πft + φ)`，`d` 的单位为 s⁻¹，`t` 按秒计，物理区间为 `t ≥ 0`。每个分音可设独立衰减率，`d = 0` 对应无阻尼。`modalSpectrum` 在指定时刻取振幅包络，沿用 `Spectrum` 的集合语义，相同的频率与振幅对只保留一次。相位保留在 `displacement` 中。

## 听觉滤波、掩蔽与响度

- `criticalWidth` 采用 [Zwicker 与 Terhardt（1980）](https://doi.org/10.1121/1.385079) 的临界带宽近似，系数见 [Völk（2015）式 (1)](https://pub.dega-akustik.de/DAGA_2015/data/articles/000054.pdf)。`erb` 采用 [Glasberg 与 Moore（1990）式 (3)](http://audres.org/stn/dlmsupp/DLM-refs/Glasberg1990HearRes47-103.pdf) 的等效矩形带宽，两式都将输入的 Hz 换为 kHz，输出 Hz。两种带宽可以分别传给 `bandPower`。
- [Moore（2008），Basic auditory processes involved in the analysis of speech sounds](https://pmc.ncbi.nlm.nih.gov/articles/PMC2606789/) 讨论掩蔽的功率谱模型。这里采用矩形通带近似，中心两侧的半带宽边界均包含在内。分音振幅按均方根值解释，忽略相位和交叉项，带内功率由振幅平方求和。`MaskingModel` 使用静听阈功率加带内掩蔽功率乘以指定系数，探测音须先超过静听阈。1 kHz 算例取静听阈 0、系数 1/2、掩蔽音振幅为探测音的 2 倍，比较 1050 Hz 与 1200 Hz。这组数值用于检验带内外分支。
- [Audio Engineering Interactive，From phon to sone](https://jhkramer.de/en/module/dezibel-phon)。`sone` 只解释响度级至少 40 phon 的区段，40 phon 为 1 sone，每增 10 phon 近似加倍。输入量是已知响度级，声压级到响度级的等响曲线需另给。

## 缺失基频

[《Auditory Neuroscience》第 3 章 Periodicity and Pitch Perception](https://auditoryneuroscience.org/htmlEd1/Chapter3.html) 讨论谐波的最大公约频率与知觉音高的关系。`VirtualPitch` 模块在频率为精确整数倍的理想条件下取所有分音的最大公约频率。`fundamental_of_spacing` 给出包含相邻谐波时的充分条件。`overtonePair_missing` 覆盖任意相邻的两个高次谐波，如 200 Hz、300 Hz 的共同基频为 100 Hz，50 Hz 也满足整数倍条件。该判定忽略振幅、听觉分辨率和失谐，书中还讨论了很高次谐波的实际知觉偏差。

## 音色特征

- [Peeters 等（2011），The Timbre Toolbox](https://doi.org/10.1121/1.3642604) 介绍频谱和时间描述量。[MathWorks，Spectral Descriptors](https://www.mathworks.com/help/audio/ug/spectral-descriptors.html) 列出频谱质心公式及幅度谱和功率谱两种选择。`centroid` 采用功率权重，将每个分音的均方根振幅平方除以总功率。`centroid_scale` 中的 `scale` 只调整频率。
- [Csound Journal，Csound Envelopes](https://csoundjournal.com/issue11/csoundEnvelopes.html) 及[线性分段包络示例](https://csoundjournal.com/ezine/summer1999/beginners/index.html)。`Envelope` 采用从 0 升至 1、衰减到持续电平、保持、释放到 0 的线性 ADSR 包络，假定衰减结束后才松键。时长以秒计。这里选择上升段峰值的 10% 到 90% 对应的时间差作为 `riseTime`，在线性起音下恰为起音段总时长的 80%。
- `describe` 和 `Timbre.distance` 是本模块选取的三维特征和距离。质心、起音上升时间先分别除以统一的正参考频率、正参考时长，再与指定频带的功率占比组成向量，取曼哈顿距离。距离为零刻画特征向量相等。`pureTone_gain_invariant` 给出同一纯音改变振幅时三项特征均不变的例子。
