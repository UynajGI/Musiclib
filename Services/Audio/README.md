# 音频合成与实测数据复核

| 输入 | 操作与结果 |
| --- | --- |
| 频谱、拍位和时间函数 | [渲染示例](#渲染示例)生成 WAV，按[谱面与渲染参数](#谱面与渲染参数)核对起音。 |
| 听者记录与实验表 | 按[听者留出](#音流分组的听者留出)比较分组结果，按[掩蔽实验](#前向后向和联合掩蔽)核对时间条件。 |
| 乐器和房间测量 | 分别查[方向响应](#长笛与大提琴的方向响应)、[单音分音](#同音高力度与单音分音)、[拨弦测量](#吉他与竖琴的拨弦测量)和[双耳脉冲响应](#三个房间的双耳脉冲响应)。 |

要听出摇摆节奏与速度曲线怎样改变起音，可从[数学模型](../../Math/README.md)中的 [Swing](../../Math/Performance/Groove.lean) 和 [Rubato](../../Math/Performance/Tempo.lean) 开始。[Render.lean](Render.lean) 把指定频谱、拍位和时间函数写成渲染请求，[render.py](render.py) 再把请求换算成采样值。若手里的输入是 `ScoreData`，要按谱面播放乐器音色，可用 [IO 的 MIDI 与声库流程](../IO/README.md#实际生成-pdf-和音频)。

复核时分开记录三种结果：`Realization.correct` 核对请求与模型的对应，[渲染测试](test_render.py)读取 WAV 样本，听者和房间测量则从独立原件计算。下表列出各自的观测单位。

| 输入 | 读数 | 入口 |
| --- | --- | --- |
| 谱与时钟 | 起音、总帧数与分音振幅比 | [渲染示例](#渲染示例) · [参数绑定](#谱面与渲染参数) |
| 听者实验 | 漏报率、整合报告与掩蔽阈值 | [音流分组](#音流分组的听者留出) · [掩蔽](#前向后向和联合掩蔽) |
| 乐器单音 | 各方向的频带增益与力度差异 | [管弦乐器](#长笛与大提琴的方向响应) · [拨弦](#吉他与竖琴的拨弦测量) |
| 房间响应 | 左右耳的相对到达时刻和能量差 | [三个房间](#三个房间的双耳脉冲响应) |

## 渲染示例

在仓库根目录执行。`example.wav` 长一秒，第一段的分音是 220 Hz 和 440 Hz，第二段把第二分音拉伸到 880 Hz。两段的分界先按 5∶2 摇摆移至 5/7 拍，再经 Rubato 调整。

```bash
lake build Math.Acoustics.Roughness Math.Performance.Tempo Math.Performance.Groove
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean | python Services/Audio/render.py example.wav
lake env lean -DautoImplicit=false --error=hasSorry --run Services/Audio/Render.lean --stretched | python Services/Audio/render.py stretched.wav
lake env python -m unittest discover -s Services/Audio
```

`--stretched` 渲染已有的 `sourceSpectrum` 和 `sourceCurve`。基频为 220 Hz，指数为 3/2，第二分音是 440√2 Hz，振幅为基音的一半。谱面从半拍奏到第 2 拍。二比一摇摆把起点移至 2/3 拍，`Tempo.periodic` 再将它提前 √3/(8π) 拍。

按 `test_stretched_performance` 复查时，先查文件长度：每秒 48,000 帧，连同开头的静默共 96,000 帧。再查起点 `round(48000 × (2/3 − √3/(8π)))`：正弦波从零相位开始，起点本身仍是零，下一帧才出现非零采样。最后对末尾一秒加 Hann 窗，在 220 Hz 与 440√2 Hz 比较振幅，并用 440、880 Hz 作对照。这样可分别定位时间变换和分音频率的差异。

### 增益与合成延迟

`render(data, path, gain=0.5, paths=((480, 0.5), (1440, -0.25)))` 先按干声峰值确定归一化系数，再施加增益与按采样格延迟的压力路径。各路径绝对幅度之和至多为 1，避免输出截幅。`test_measured_room_and_gain` 用 48 kHz 的实际渲染 WAV，分别在第 36,000、48,000、72,000 帧取 9,600 帧窗，以 32,768 为数字满幅参照测均方值。核对半增益的窗能量比、首个非零采样延迟和逐采样叠加残差。路径参数为合成对照，声压级参考和实测房间响应另需标定。

## 音流分组的听者留出

对照[音流分组模型](../../Math/Sound/Streams.lean)时，先辨认实验问题。实验 I 计漏报，实验 II 计听成一组的报告。下表把每位听者在每个条件下的比例作为一个观测值，预测误差以留出的听者为准。另见[掩蔽模型](../../Math/Sound/Masking.lean)，其对应实验使用感觉级阈值。

Wu 等 [arXiv 2410.17620](https://arxiv.org/abs/2410.17620) 的 PDF 第 21–22 页介绍两项实验。PDF 的 SHA-256 为 `67c9d626d063c1d86fd428a8372373f27f577543c82dc6c95472d69d6a575f59`。[原仓库](https://github.com/yxwu1996/data-and-code-for-auditory-stream-segregation/tree/9f168b1edbb6f86554d688c05ee198c294124db9)采用 MIT 许可。[脚本](streaming.py)从本地裸库按固定提交读取 `Results of Experiments I & II.xlsx`，SHA-256 为 `f333b1be0a39e5c683ba10e027385f52ee1498e7e3584e8a4c4b8d4b78cf6b86`。仅输出汇总与预测误差。

```sh
python Services/Audio/streaming.py "$studies/data.git" "$work/streaming.json"
```

刺激序列为 A、B、A、空白，四段等长，A 约 440 Hz。相邻音起奏间隔为 100、150、200、250 ms，频差为 4、8、12、16、20 个半音。首张工作表第 2、72 行 E 至 N 列给出十位听者。实验 I 用第 4–63 行的 `miss` 除以 15。实验 II 用第 74–133 行的整合报告数除以 5，另分 5、20、40 秒分心条件。实验 II 中 4 半音的 12 行缺测，整行排除。读入的是个体条件计数，原始按键时间未提供。

依次留出一名听者，将该听者各条件的观测比例与其余九人的总均值、相同起奏间隔均值、相同半音差均值和相同全部条件均值比较。每个听者和条件组合等权。改写留出听者的计数后，四组预测均须保持。D 列只与 E 至 N 列均值比较，容差为 10⁻⁹。实验 I 中 60 行有 59 行不一致，最大绝对差 0.418182，原因未明。实验 II 有效 48 行一致。两个实验的因变量分别报告。[掩蔽实验](#前向后向和联合掩蔽)另用 Berg 的听者阈值。

`bf4988f` 的四种预测以比例为单位计算均方根误差。实验 II 的 5、20、40 秒条件各有 160 个听者与条件组合，分别累计报告整合 565、628、737 次，每组共 800 次试验。

| 观测 | 组合数 | 均值 | 常数 | 起奏间隔 | 半音差 | 全部条件 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| I 漏报率 | 200 | 0.222667 | 0.184653 | 0.170875 | 0.127345 | 0.104389 |
| II 整合报告比例 | 480 | 0.804167 | 0.213454 | 0.199266 | 0.203274 | 0.164680 |

## 前向、后向和联合掩蔽

K. M. Berg（1985），[Perception & Psychophysics 37，397–406](https://doi.org/10.3758/BF03202870)，实验四，第 402 页表 2、3。[脚本](masking.py)按表内行序记录两位听者的感觉级阈值（dB SL）。瞬态声为低通（0.5–2,000 Hz，表 2）或高通（2,000–8,000 Hz，表 3）滤波的短脉冲。双耳同相宽带噪声持续 3 或 300 ms，前向条件从噪声结束计至脉冲，后向条件从脉冲计至噪声开始，静默间隔均为 1 ms。两表均列双耳同相 `NoSo` 与单耳信号 `NoSm`，表 2 另列双耳反相 `NoSπ`。实验四沿用实验三的听者和程序，采样率和噪声声级未单列，单一纯音频差不适用。

```sh
python Services/Audio/masking.py "$work/masking.json"
python -m unittest discover -s Services/Audio -p 'test_masking.py' -v
```

每张表按听者、耳间条件、本方向噪声时长核对单向阈值，另一方向两种时长对应的重复值须一致。每次留出整名听者，用另一人的数据分别拟合前向和后向的 `T(d) = T(3) + b log₁₀(d/3)`，每个频带和耳间条件各自取 `b = (T(300) − T(3))/2`，仅预测两个实测端点。联合条件直接使用另一人同一对时长的阈值。三个常数对照各用训练听者该项去重后的均值。两折按观测等权合并，前向 20 项、后向 20 项、联合 40 项的同条件均方根误差依次为 3.475342、3.624638、2.267929 dB，常数误差见 `results` 的 `constantRmseDb`。

图 5 的附加掩蔽量按每人 `联合 − 10 log₁₀(10^(前向/10) + 10^(后向/10))` 复算，保留负值，另列两人均值及差异超过 2 dB 时的范围。图值由表中一位小数的阈值计算。音流分组测漏报率和整合报告比例，`test_render.py` 测 WAV 的实际采样时刻和功率，三者分别核对。上文的完整 Audio 测试命令同时运行 [掩蔽测试](test_masking.py) 和 WAV 测试。

## 长笛与大提琴的方向响应

从[配器的频带功率](../../Syntax/Instruments/Orchestration.lean)出发，先按[房间响应的命令](#三个房间的双耳脉冲响应)运行到 [Bands.lean](Bands.lean) 导出 `bands.json`。只比较乐器方向时，准备下列 1b 压缩包即可；要比较接收端，再用房间原件生成 `room.json`。两次计算共用相同的频带和声部顺序。

Weinzierl 等的 [TU Berlin 第 3 版数据集](https://doi.org/10.14279/depositonce-19858)，[官方目录](https://depositonce.tu-berlin.de/items/b194da8b-e98c-4761-9100-2b0bb6ba93e8)收录 2024-02-02 版说明书，CC BY-NC-SA 4.0。使用 [1b_Directivities3rdOctave_SOFA.zip](https://api-depositonce.tu-berlin.de/server/api/core/bitstreams/11bc7c3e-1092-494c-8999-3595e05b207c/content)，SHA-256 为 `1e817125a488e16a0b136d1f1474e18ac343d2aad43757ec49eb5de8ccb86318`。`0_Documentation.pdf` 的 SHA-256 为 `f6bf92e4c06a0740790f088bf98532db71efc5b348d644a40dc7e54107169d45`，物理页 2、4、7 分列许可、校准和音域。压缩包有 42 份 SOFA，包含人声和不同版本。本例选现代长笛与现代大提琴。按下节先导出 `bands.json`，额外安装 h5py 3.13.0，执行以下命令。

```sh
python Services/Audio/directivity.py "$studies/1b_Directivities3rdOctave_SOFA.zip" "$work/bands.json" "$work/directions.json"
```

每份包含 32 个方向，接收位置按方位角、仰角（度）和距离（2.06 m）读取。两份均以 443 Hz 调音，原件最高声压级分别为 88.5514、79.9075 dB SPL。说明书表 1 列长笛 pp 为 B3–A♯6、ff 为 B3–D7，大提琴 pp 与 ff 均为 C2–G6。`Data.Real` 给出 20 至 20,000 Hz 的 31 个三分之一倍频程的校准平均声压，`Data.Imag` 为零。长笛前 11 列和大提琴前 5 列全零，按缺测保留，其余分别有 640、832 个方向与频带组合。说明书第 5 页的 1 对应 1 Pa 适用于录音。此处只用同频带声压比。1b 汇总数据保留各频带平均值。按具体音高分开的 ff 方向测量见下节的 1a。

[复算程序](directivity.py)每次留出一个完整方向。每个有效频带分别取其余 31 个方向的声压平方均值，另取球面角距最小的 3 个方向按角距倒数加权平均声压平方。排序时将弧度值取到小数点后 12 位，等距方向按原接收位置的行序选取。第三、第四近邻等距时 `tiedThird` 记录留出方向。计算倒数权重时使用原角距。用预测与实测之比取十进对数乘 10 得误差（dB）。负例将留出行声压加倍，检查两种预测和近邻编号均保持。每带选用所有可用方向相同的中心频率，整列缺测不插值。

配器采用下节的两带功率。各声部各带按有效中心频率的声压平方和除以训练方向的平均值，作为相对增益。假定同朝向、相同介质的远场行波及两声部互不相关，分别将增益乘以谱例功率再相加。`blend` 依次给出各向同性基线、三近邻预测和留出实测方向的高频功率占比。该计算使用两个独奏测量和给定的配器功率。先执行下节命令获得 `room.json`，再在上述 `directivity.py` 命令后加 `--room "$work/room.json"`，即可核对双耳接收端。

程序把每个出射方向下两声部的频带功率之和乘以对应频带的 `gainSquared`。每室 32 个方向与 128 条接收通道组成 4,096 种组合。`propagation.rooms` 中的 `blend` 依次按乐器出射方向、接收通道和三种计算方法定位。各向同性一列必须逐个还原原房间报告的双耳高频占比，交换频带顺序会被拒绝。此处假定乐器可相对接收器旋转，每条房间传递函数采用同一个出射方向增益。方向和耳位来自两套独立测量，同场演奏及各反射路径方向缺测。

`a2ad8d5` 的逐方向留出结果如下。长笛低频带取 250、315、400 Hz，大提琴另含 125、160、200 Hz。两者高频带均取 500、630、800、1,000、1,250、1,600 Hz。逐乐器的平均绝对误差覆盖全部有效中心频率。配器比例在 32 个方向上取平均，实测方向对应的平均高频功率占比为 0.615871。

| 量 | 其余方向均值 | 三近邻 |
| --- | ---: | ---: |
| 长笛平均绝对误差（dB） | 3.804858 | 2.762016 |
| 大提琴平均绝对误差（dB） | 3.093578 | 2.187694 |
| 预测平均高频功率占比 | 0.625000 | 0.625270 |
| 高频功率占比平均绝对误差 | 0.075372 | 0.057924 |

`a157782` 的联合结果按每室 4,096 个组合等权平均。末两列为逐组合相对实测出射方向输入的高频功率占比平均绝对误差。

| 房间 | 各向同性 | 三近邻 | 实测方向 | 各向同性误差 | 三近邻误差 |
| --- | ---: | ---: | ---: | ---: | ---: |
| lab | 0.639700 | 0.639917 | 0.630973 | 0.070984 | 0.054576 |
| reha | 0.741548 | 0.740830 | 0.731550 | 0.060677 | 0.046545 |
| tvstudio | 0.637616 | 0.637878 | 0.629081 | 0.070433 | 0.054165 |

## 同音高力度与单音分音

同一版本的 [3_Audio_Features.csv](https://api-depositonce.tu-berlin.de/server/api/core/bitstreams/51186d50-5128-43ec-a49a-4b555adf3206/content) 的 SHA-256 为 `6fc7085c5d2454f7a205329490c48b67b01e6d68fb0535ced158680c3edbb68b`。[脚本](tones.py)以第二行为字段名，取 3,305 条记录中 `Transverse flute modern` 和 `Cello modern` 的 `SoundPower in dB`，按同乐器、同音高配对，分别核对文件名中的力度和音高。`k` 表示升号。长笛 pp 有 39 条，ff 有 36 条，共同 35 个音高。只有 pp 出现 B6、C7、C♯7、D7，只有 ff 出现 B5。此处与说明书表 1 的音域有出入，保留文件原力度。大提琴两组各 56 个音高，全部配对。

```sh
python Services/Audio/tones.py "$studies/3_Audio_Features.csv" "$work/tones.json"
```

`b28d405` 的同音高声功率级差用 ff 减 pp，长笛平均 6.926016 dB，中位数 6.081317 dB，范围 2.701996–16.106507 dB。大提琴平均 21.397147 dB，中位数 21.287912 dB，范围 15.039726–26.402136 dB。

另可加 `--tones "$studies/1a_DirectivitiesSingleTones_SOFA.zip"` 核对 [1a 原件](https://api-depositonce.tu-berlin.de/server/api/core/bitstreams/94c03246-dce3-4d50-8c14-70973d056e3d/content)。SHA-256 为 `98525ac61faf13d57b4f4225d362851b50447e34fcb093aabd91cd1bee73a058`。42 个目录共 1,469 份 SOFA。长笛 36 个单音与大提琴 56 个单音均标 ff，调音 443 Hz，MIDI 范围依次为 59–94 与 36–91。`N` 为频率（Hz），`Data.Real` 为基频及各分音的均方根声压（Pa），每个文件最后一个频率列全零，保留其频率并排除该列。32 个方向逐个留出，以分音均方声压之和比较其余方向均值和三近邻预测。演奏技法字段未取得，留空。

说明书第 5 页按 DIN EN ISO 3745 包络面法计算声功率级。按式 (2) 至 (4) 取参考声压 2×10⁻⁵ Pa、测量面 54.63 m²、参考面积 1 m²。假定稳态各分音交叉项的时间均值为零，在每个方向对分音声压平方求和，再对 32 个方向取算术平均。除以参考声压平方，乘以测量面和参考面积之比，取十进对数乘 10 得估计声功率级。`residualDb` 为该值减特征表的全带声功率级。未计入的噪音与分析窗差异也会影响残差。

`7397f23` 的逐音结果列于下表。分音列包含各音末尾的零列，缺测格按方向计数。偏差与平均绝对误差按音高等权，方向预测的平均绝对误差按音高和方向等权，单位均为 dB。

| 乐器 | 分音列 | 缺测格 | 功率偏差 | 功率平均绝对误差 | 方向均值 | 三近邻 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 长笛 | 1,232 | 1,152 | −0.157381 | 0.175938 | 2.855624 | 2.655526 |
| 大提琴 | 5,166 | 1,792 | −0.402484 | 0.403484 | 2.632118 | 1.797172 |

长笛 A4 的前三个频率为 441.898、880.304、1,318.711 Hz，估计 88.909535 dB，原表 89.255814 dB。大提琴 A2 估计 92.551231 dB，原表 92.746976 dB。

## 吉他与竖琴的拨弦测量

[拨弦分析](plucked.py)读取上节同一版本的特征表与 1a SOFA 压缩包，依赖与长笛、大提琴单音测量相同。`Group` 为 `Plucked` 的 256 行分属 `Acoustic guitar modern` 和 `Double action harp modern`。原表每个力度 pp、ff 各有吉他 50 行、竖琴 78 行。`features` 逐行保留发声组、文件名、`TEE_Att`、`TEE_Dec`、`TEE_Rel`、`TEE_EffDur` 等原列。发声组与文件名中的 `et`、`st` 分开记录，具体奏法留空。

```sh
features="$studies/3_Audio_Features.csv"
tones="$studies/1a_DirectivitiesSingleTones_SOFA.zip"
python Services/Audio/plucked.py "$features" "$tones" "$work/plucked.json" --template "$work/techniques.json"
python Services/Audio/test_plucked.py --features "$features" --tones "$tones" -v
```

1a 仅有 ff。吉他 MIDI 40–83 共 44 音，竖琴 MIDI 23–102 缺 24、26，实有 78 音。调音 443 Hz，每音 32 个接收方向。频率、末列零值、各方向分音声压平方和与上节同法核算，列出有效分音的最低和最高频率，单个分音的测量带宽留空。全部实测音高逐方向留出，以其余方向均值和三近邻预测，另将留出值改变后复查预测。

吉他两个力度的 `a2`、`b3`、`d3`、`e2`、`e4`、`g3` 各有两行同音记录。SOFA 说明只标音高和力度，故逐音保留全部候选及各自的声功率级差。`uniqueResidualDb` 仅在唯一配对时填写。按上节模型，估计值减原值在吉他 38 个唯一配对上的均值约 4.4475 dB，在竖琴 78 个唯一配对上的均值约 3.4035 dB。

可选的 `--template` 输出 122 个测量对象的空白奏法记录。收到独立原始证据后，仅保留有依据的条目，将 `source` 指向相对记录文件的 UTF-8 原件，`sourceSha256` 为原件摘要，`line` 从 1 起，`technique` 为该行原文，`signer` 为可选的同一行署名。原行须标明 SOFA 成员路径。用 `--evidence` 传入填好的 JSON 数组，校验版本、对象、原文和位置。不同来源意见各自保留，冲突时奏法字段留空。原件真实性和署名由审阅者核对。[集成测试](test_plucked.py)显式接受原件参数，普通 Audio 测试发现阶段无需加载 h5py。

### 演奏要求与全乐器频带

Weinzierl 等（2018），[Sound power and timbre as cues for the dynamic strength of orchestral instruments](https://doi.org/10.1121/1.5053113)，JASA 144(3)，1347–1355，第 1350 页。32 通道以 24 bit、44.1 kHz 录制，改变增益后重新校准电路，B&K 4230 活塞发声器以 1 kHz、94 dB 标定绝对灵敏度。B 节记载现代乐器以 443 Hz 调音，演奏者尽量保持姿势，按半音分别演奏 ff、pp，每音约 3 秒，要求无颤音。每个音高和力度录三次，从音乐表现合适的版本中人工选取最响或最弱的一次。

C 节将拨弦吉他和竖琴列为瞬态声。式 (5) 先对声压平方作 IEC 61672-1 快时间加权，指数时间常数为 0.125 s，再作平均。原文另有 −0.17、−0.13 dB 气象修正。`experiment.protocol` 记录实验条件。上节 1a 分音估计使用已汇总的均方根声压，缺少复算瞬态滤波的时间序列，未施加上述修正。

下列命令还需 Poppler 的 `pdftotext`。成对提供 `--octaves` 和 `--documentation` 才会增加 `experiment`。第三版说明书与 1b 包的下载目录和摘要见[长笛与大提琴的方向响应](#长笛与大提琴的方向响应)。

```sh
octaves="$studies/1b_Directivities3rdOctave_SOFA.zip"
manual="$studies/0_Documentation.pdf"
python Services/Audio/plucked.py "$features" "$tones" "$work/plucked-bands.json" --octaves "$octaves" --documentation "$manual"
python Services/Audio/test_plucked.py --features "$features" --tones "$tones" --octaves "$octaves" --documentation "$manual" -v
```

程序核对第三版说明书物理页 2、5、8 的原文，保留页码和文本行号。文献 [1] 指向[前版数据](https://doi.org/10.14279/depositonce-5861.2)。`st` 表示特殊音，`tl` 表示音阶。第 5 页按 `pdftotext -layout` 排列，第 8 行标明录音幅值 1 对应 1 Pa，第 34 行 `time-weighted filtering (fast)` 指瞬态快时间加权，第 2 行的 `fast` 属于快速傅里叶变换。第 37 行说明特征计算排除特殊音。`conflictingFeatureRows` 列出拨弦特征表仍含 `_st_` 的 12 条记录的文件名与行号。实验要求和特殊音代码均未细分到每个单音的具体动作。

`instrumentOctaves` 按乐器与 1a 核对调音和 32 个方向的位置。1b 按全乐器汇总 31 个三分之一倍频程，吉他前 6 列、竖琴前 2 列全零，分别有 800、928 格有效测量。程序按上文的方向留出方法计算 `maeDb` 和 `maeByHz`，先列其余 31 个方向的均值，再列按球面角距倒数加权的三近邻估计。`bandwidthHz` 保留给单音分音的独立测量。`789d0e7` 在 218 逐方向留出得到以下结果。

| 乐器 | 有效中心频率范围（Hz） | 方向与频带组合 | 训练均值 MAE（dB） | 三近邻 MAE（dB） |
| --- | ---: | ---: | ---: | ---: |
| 吉他 | 80–20,000 | 800 | 2.875341 | 1.746927 |
| 竖琴 | 31.5–20,000 | 928 | 2.608478 | 2.394293 |

## 三个房间的双耳脉冲响应

[Klein、Werner、Chilian 与 Gadyuchko，AES 142，E-Brief 326，2017](https://github.com/pyBinSim/HeadRelatedDatabase/tree/a0b0cf43012570784ba3e565818be66e45eb0b1d) 的 `TUI_InEar_BehindEar_BRIR_dataset.zip` 采用 CC BY-NC 4.0。外部原件由调用者提供，[脚本](brir.py)核对 SHA-256，并在本地读入 `lab_brirs`、`reha_brirs`、`tvstudio_brirs`。使用 Python 3.11 以上、NumPy 2.2.6 与 SciPy 1.15.3。在仓库根运行以下命令。

```sh
work=$(mktemp -d)
lake build Syntax.Instruments.Orchestration
lake env lean --run Services/Audio/Bands.lean > "$work/bands.json"
python Services/Audio/brir.py "$studies/TUI_InEar_BehindEar_BRIR_dataset.zip" "$work/bands.json" "$work/room.json"
```

每室 32 个位置，采样率 44.1 kHz。Geithain MO-2 扬声器发声，耳内使用 KEMAR 45BA 大耳。耳后通道在实验室使用研究用助听器，另两室使用 Earthworks M30。逐行保留方位角、原距离值、耳侧和传感器。全窗长度在实验室和康复室为 22,050 个采样，在电视演播室为 44,100 个采样。到达时刻取绝对幅度首次达到本通道峰值 10% 的采样点。在同室、同方位、同传感器、同耳侧内，以最近距离为参照，计算较远位置的实测延迟差和两个频带的能量比。自由场预测按距离差除以 343 m/s 和距离反比的平方计算。原说明未列距离单位，延迟预测暂按厘米换算。测量无绝对声压标定，报告 dB 相对于同组最近点。所有房间使用同一组预设参数，无拟合。

实数 FFT 以全窗长归一化功率，除直流与奈奎斯特频点外乘二，检查频域总和等于时域样本平方和。矩形频带为 [125, 500) 和 [500, 2000) Hz。[Bands.lean](Bands.lean) 从 `Orchestra.doubling` 的第 1 拍导出长笛和大提琴的两带功率 `[1,3]` 与 `[2,2]`。假定两声部同位置、互不相关且各带内功率谱平坦，将功率和乘以带内传递函数模平方的均值，对照高频带占比与干声的 5/8。频带选择和源功率为配器算例，实测量是扬声器到接收器的响应。

在 `2d01497` 上每室核对 128 条通道记录和 64 组同方位距离差，另以双边 FFT 复核。下表前三列误差取绝对值后按 64 组平均，高频带占比按全部 128 条平均。

| 房间 | 到达差误差（ms） | 低频带误差（dB） | 高频带误差（dB） | 高频带占比 |
| --- | ---: | ---: | ---: | ---: |
| 实验室 | 0.059878 | 1.170240 | 1.290861 | 0.639700 |
| 康复室 | 0.203019 | 2.874104 | 2.754776 | 0.741548 |
| 电视演播室 | 0.068736 | 1.513372 | 1.782843 | 0.637616 |

## 谱面与渲染参数

若测得的起音或频峰与示例不同，先对照请求中的分音与时间变换，再检查采样率、分析窗和增益。两步分别使用参数相等证明和实际 WAV 读数。

在 `Render.lean` 中用 `Realization sounds warp` 为已有对象提供可计算表示。`sounds` 顺序列出每个音的有理起止拍和 `Spectrum`，`warp` 是实数时间函数。`sounds_eq` 证明传给渲染器的 `Note` 逐项对应输入，`warp_eq` 证明 `Clock.warp` 与输入曲线处处相等。`Realization.json` 使用这组经过核对的参数。`reject_missing_partial` 与 `reject_straight_clock` 分别排除漏写第二分音和误用等分拍的绑定。实数频谱和函数需要调用者提供可表示性证明。

`Timbre.spectrum` 把同一份参数解释成 Stage 6 的 `Spectrum`。`.explicit` 给出非空的正频率、正振幅对，`.stretch` 对第 k 个分音计算 `f₀ k^γ`，从 k=1 算起。γ=1 得到谐波。频率和振幅都一样的重复项只保留一份。

`request` 导出 JSON，有理数一律写作 `[分子,正分母]`。`rate` 为采样率，`secondsPerBeat` 是每拍秒数，`ratio` 在 1 到 3 之间，`rubato` 控制 `Tempo.wave`。每个音符用拍作单位写 `start`、`stop`，`tone` 写 `partials` 或 `base`、`gamma`、`amps`。也可用 `--input request.json` 指定输入文件。

渲染器对首尾分别计算 `Clock.warp` 的浮点近似，先 Swing 后 Rubato，乘每拍秒数和采样率，四舍六入、正好一半取偶到整数采样点，区间左闭右开。每个音符从零相位开始，按物理时间叠加正弦波，最后统一缩放到 16 位单声道。测试用实际 WAV 内的频率分量、静默区和帧数核对输出。数值近似与 PCM 量化由 Python 执行，没有做浮点误差的形式证明。

输入需满足采样率 8000 至 192000 Hz、每个频率严格低于采样率一半、整段不超过 1200 万帧。零时长、量化后消失的音符、空谱及超出浮点范围的参数会报错。
