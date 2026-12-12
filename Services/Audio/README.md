# 从有理参数听到分音和拍内速度变化

在仓库根目录执行以下命令。示例一秒钟，先听 220 Hz 和 440 Hz，后半段把第二分音拉伸到 880 Hz。两段分界先按 5∶2 摇摆移到 5/7 拍，再经 Rubato 调整。

```bash
lake build Math.Acoustics.Roughness Math.Performance.Tempo Math.Performance.Groove
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean | python Services/Audio/render.py example.wav
lake env python -m unittest discover -s Services/Audio
```

在 `Render.lean` 中改 `exampleNotes` 与 `main`，即可导出自己的谱例。`Timbre.spectrum` 把同一份参数解释成 Stage 6 的 `Spectrum`。`.explicit` 给出非空的正频率、正振幅对，`.stretch` 对第 k 个分音计算 `f₀ k^γ`，从 k=1 算起。γ=1 得到谐波。频率和振幅都一样的重复项只保留一份。

`request` 导出 JSON，有理数一律写作 `[分子,正分母]`。`rate` 为采样率，`secondsPerBeat` 是每拍秒数，`ratio` 在 1 到 3 之间，`rubato` 控制 `Tempo.wave`。每个音符用拍作单位写 `start`、`stop`，`tone` 写 `partials` 或 `base`、`gamma`、`amps`。也可用 `--input request.json` 指定输入文件。

渲染器对首尾分别计算 `Clock.warp` 的浮点近似，先 Swing 后 Rubato，乘每拍秒数和采样率，四舍六入、正好一半取偶到整数采样点，区间左闭右开。每个音符从零相位开始，按物理时间叠加正弦波，最后统一缩放到 16 位单声道。测试用实际 WAV 内的频率分量、静默区和帧数核对输出。数值近似与 PCM 量化由 Python 执行，没有做浮点误差的形式证明。

输入需满足采样率 8000 至 192000 Hz、每个频率严格低于采样率一半、整段不超过 1200 万帧。零时长、量化后消失的音符、空谱及超出浮点范围的参数会报错。
