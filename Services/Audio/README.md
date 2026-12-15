# Audio：参数化渲染与声学数据复算

Audio 目录包含两类工具：Lean 将乐谱/时间曲线编码为渲染请求，Python 生成 PCM WAV；其他 Python 脚本读取指定实验表、SOFA/BRIR 数据并导出核对 JSON。合成信号、数据集测量和浏览器实播是不同证据类型，输出不可互相替代。

## 渲染一段 WAV

`Render.lean` 输出 JSON 渲染请求到标准输出，`render.py` 从标准输入读取请求，位置参数是输出 WAV 路径。请求也可用 `--input` 文件提供。

```sh
lake build Math.Acoustics.Roughness Math.Performance.Tempo Math.Performance.Groove
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean \
  | python Services/Audio/render.py _scratch/example.wav
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean --stretched \
  | python Services/Audio/render.py _scratch/stretched.wav
```

输入对象字段必须严格为 `rate`、`secondsPerBeat`、`ratio`、`rubato`、`notes`。有理数表示为 `[整数,正分母]`。每个 note 严格包含 `start`、`stop`、`tone`；谱可为 `{partials:[[频率,振幅],...]}`，或 `{base,gamma,amps}`。采样率范围 8,000–192,000 Hz，swing ratio 为 1–3，起止拍为非负且终点大于起点，频率必须严格低于 Nyquist，振幅为正。输出是单声道、16 位、小端 PCM WAV，音符相位从零开始，全部样本最终归一化后应用默认 gain 1.0。最长 12,000,000 个音符采样点；可选 `render(..., gain=..., paths=...)` 加增益及延迟压力路径，路径绝对幅度之和不得超过 1。

Python 采样时间计算采用浮点数并取整到采样点；这部分是数值实现，Lean 参数绑定不构成对 PCM 浮点误差的形式证明。

## 实验与测量脚本

脚本参数以各入口的 `argparse` 为准；输入文件由调用者提供，程序不会自动取得多数数据集。主要入口如下：

| 入口 | 输入 | 输出/用途 |
|---|---|---|
| `streaming.py` | 固定版本实验 Excel 所在裸 Git 库路径、输出路径 | 听者实验汇总与留出预测 JSON |
| `masking.py` | 输出 JSON 路径 | 写出论文表格转录及计算结果 |
| `directivity.py` | 1b SOFA ZIP、Bands JSON、输出 JSON | 方向响应与可选房间组合报告；依赖 h5py |
| `tones.py` | 乐器特征 CSV、输出 JSON | 同音高力度数据比较 |
| `plucked.py` | 特征 CSV、1a SOFA ZIP、输出 JSON；可选证据/模板 | 拨弦乐器测量和奏法标注模板 |
| `brir.py` | BRIR ZIP、Bands JSON、输出 JSON | 房间脉冲响应及频带对照 |
| `render.py` | 渲染请求 JSON、WAV 输出路径 | 合成 WAV |

这些输入格式、版本摘要、统计分母和假设应以对应脚本及其测试为准。`brir.py` 明确使用 NumPy/SciPy 固定版本；`directivity.py` 和 `plucked.py` 处理 SOFA/HDF5，需 h5py；涉及 PDF 文本时需要 Poppler `pdftotext`。本目录没有统一的 `requirements.txt`，不可把所有可选依赖视为一次安装即可满足。

## 验证入口

```sh
lake env python -m unittest discover -s Services/Audio -p 'test_*.py' -v
python Services/Audio/test_masking.py
python Services/Audio/test_plucked.py --features FEATURES.csv --tones TONES.zip -v
```

`test_render.py` 检查生成 WAV 的采样、起音和信号量；`test_masking.py`、`test_plucked.py` 等数据测试需要各自外部原件参数。测试脚本存在只说明有可执行检查，不证明当前数据或依赖已通过。本轮未运行 Audio 测试。
