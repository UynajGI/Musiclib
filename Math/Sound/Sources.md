# 声学模型、量纲与来源

## 弦、气柱和模态

- [OpenStax，《University Physics》，弦上的波速](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.04%3A_Wave_Speed_on_a_Stretched_String)及[驻波和共振](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_(OpenStax)/Book%3A_University_Physics_I_-_Mechanics_Sound_Oscillations_and_Waves_(OpenStax)/16%3A_Waves/16.07%3A_Standing_Waves_and_Resonance)。`StringModel` 在两端固定、均匀柔弦和小振幅近似下取波速 `c = √(T/μ)`、基频 `c/(2L)`，张力用 N、线密度用 kg/m、长度用 m、频率用 Hz。`shape` 给出单位振幅振型，位置区间为 `[0,L]`。
- [OpenStax，《College Physics》17.5，气柱驻波](https://phys.libretexts.org/Bookshelves/College_Physics/College_Physics_1e_(OpenStax)/17%3A_Physics_of_Hearing/17.05%3A_Sound_Interference_and_Resonance-_Standing_Waves_in_Air_Columns)。`Pipe` 采用等截面理想管，忽略端部修正。两端开口的基频为 `c/(2L)`，单端封闭的基频为 `c/(4L)`。后者只保留奇次谐波。两类模型的编号都从 0 开始。
- [Julius O. Smith III，《Physical Audio Signal Processing》，Modal Expansion](https://www.dsprelated.com/freebooks/pasp/Modal_Expansion.html)。`Mode` 采用自由衰减解 `A exp(−dt) cos(2πft + φ)`，`d` 的单位为 s⁻¹，`t` 按秒计，物理区间为 `t ≥ 0`。每个分音可设独立衰减率，`d = 0` 对应无阻尼。`modalSpectrum` 在指定时刻取振幅包络，沿用 `Spectrum` 的集合语义，相同的频率与振幅对只保留一次。相位保留在 `displacement` 中。
