# 从有理参数听到分音和拍内速度变化

在仓库根目录执行以下命令。示例一秒钟，先听 220 Hz 和 440 Hz，后半段把第二分音拉伸到 880 Hz。两段分界先按 5∶2 摇摆移到 5/7 拍，再经 Rubato 调整。

```bash
lake build Math.Acoustics.Roughness Math.Performance.Tempo Math.Performance.Groove
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean | python Services/Audio/render.py example.wav
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean --stretched | python Services/Audio/render.py stretched.wav
lake env python -m unittest discover -s Services/Audio
```

`--stretched` 渲染已有的 `sourceSpectrum` 和 `sourceCurve`。基频为 220 Hz，指数为 3/2，第二分音是 440√2 Hz，振幅为基音的一半。谱面从半拍奏到第 2 拍。二比一摇摆把起点移至 2/3 拍，`Tempo.periodic` 再将它提前 √3/(8π) 拍。测试读取 WAV 测量起音、总帧数和两个分音的振幅比。

`render(data, path, gain=0.5, paths=((480, 0.5), (1440, -0.25)))` 先按干声峰值确定归一化系数，再施加增益与按采样格延迟的压力路径。各路径绝对幅度之和至多为 1，避免输出截幅。`test_measured_room_and_gain` 用 48 kHz 的实际渲染 WAV，分别在第 36,000、48,000、72,000 帧取 9,600 帧窗，以 32,768 为数字满幅参照测均方值。核对半增益的窗能量比、首个非零采样延迟和逐采样叠加残差。路径参数为合成对照，声压级参考和实测房间响应另需标定。

在 `Render.lean` 中用 `Realization sounds warp` 为已有对象提供可计算表示。`sounds` 顺序列出每个音的有理起止拍和 `Spectrum`，`warp` 是实数时间函数。`sounds_eq` 证明传给渲染器的 `Note` 逐项对应输入，`warp_eq` 证明 `Clock.warp` 与输入曲线处处相等。`Realization.json` 使用这组经过核对的参数。`reject_missing_partial` 与 `reject_straight_clock` 分别排除漏写第二分音和误用等分拍的绑定。实数频谱和函数需要调用者提供可表示性证明。

`Timbre.spectrum` 把同一份参数解释成 Stage 6 的 `Spectrum`。`.explicit` 给出非空的正频率、正振幅对，`.stretch` 对第 k 个分音计算 `f₀ k^γ`，从 k=1 算起。γ=1 得到谐波。频率和振幅都一样的重复项只保留一份。

`request` 导出 JSON，有理数一律写作 `[分子,正分母]`。`rate` 为采样率，`secondsPerBeat` 是每拍秒数，`ratio` 在 1 到 3 之间，`rubato` 控制 `Tempo.wave`。每个音符用拍作单位写 `start`、`stop`，`tone` 写 `partials` 或 `base`、`gamma`、`amps`。也可用 `--input request.json` 指定输入文件。

渲染器对首尾分别计算 `Clock.warp` 的浮点近似，先 Swing 后 Rubato，乘每拍秒数和采样率，四舍六入、正好一半取偶到整数采样点，区间左闭右开。每个音符从零相位开始，按物理时间叠加正弦波，最后统一缩放到 16 位单声道。测试用实际 WAV 内的频率分量、静默区和帧数核对输出。数值近似与 PCM 量化由 Python 执行，没有做浮点误差的形式证明。

输入需满足采样率 8000 至 192000 Hz、每个频率严格低于采样率一半、整段不超过 1200 万帧。零时长、量化后消失的音符、空谱及超出浮点范围的参数会报错。
