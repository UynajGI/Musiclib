# 演奏视频的主题定位与实播回读

| 任务 | 入口与输出 |
| --- | --- |
| 从原片定位主题 | [film.py](film.py) 提取音频峰值；输入路径和运行参数见[原片与分析命令](#原片与分析命令)。 |
| 检查实际播放 | [play.cjs](play.cjs) 记录帧回调；保留 `playback.json` 及其摘要，按[日志复查](#播放回调与日志复查)重放分析。 |
| 比较观测值 | 对照[三次实播](#三次实播的观测值)的时间偏差与[独立标注](#独立标注的比较条件)的事件位置。 |

[主题再现](../../Syntax/Styles/Film.lean)讨论音高与时值在给定变换下的关系，[媒体时间](../../Syntax/Styles/MediaTime.lean)讨论离散化后两个时刻何时落在同一帧。本页从一段固定录音出发，按连续九个音高匹配四次主题，共得到 36 个目标位置。要复查某一音，依次核对原片中的频峰、浏览器回调的帧号和同一时间窗的音高。主题指涉与解释由[独立标注](#独立标注的比较条件)另行记录。

按[运行环境](../README.md#演奏视频与实播日志)准备原片和依赖。先建好 `work` 指向的父目录，`film` 与 `replay` 子目录由程序分别新建。每次实播建立一份日志；回读时直接使用原日志和该次摘要。

| 文件 | 记录内容 |
| --- | --- |
| `source.json` | 解码后的音高段及主题起点 |
| `playback.json` | Firefox 播放回调及音频测量 |
| `report.json` | 逐事件帧差、音高命中和状态切换 |
| `template.json`、`comparison.json` | 独立标注输入与逐字段对照 |

## 原片与分析命令

[原片](https://github.com/WalaHassine/Beyond_Harmonies/blob/c8ff4bca62a9f339d5c1e25bfbb49bfbf38e50ed/BeyondHarmonies/assets/video/piano/piano_furElise01_v4.mp4)的 Git 对象为 `e9b02f6860b0da49f99636b9b1182e8d4d221b9a`，SHA-256 为 `90a5a8c7b310d99f92be1707a9d995988d73f73674aba094932c65e76e017920`。片段由外部提供，仓库只含核对程序。使用 Python 3.12、NumPy、GStreamer 的 `gst-launch-1.0`、H.264 与音频解码器、VP8、Vorbis、WebM 插件，以及 Node、Playwright 和配套 Firefox。Node 需能从 `Services/Media` 或 `NODE_PATH` 找到 `playwright`。

```sh
clip="$sources/piano_furElise01_v4.mp4"
python Services/Media/film.py "$clip" "$work/film"
python Services/Media/test_film.py --source "$clip" --run "$work/film" -v
```

[原件分析](film.py)按 24,000/1,001 帧每秒、320 × 180 解码，核对 499 帧。音频为 48 kHz 单声道小端有符号 16 位 PCM，1,994,752 字节，SHA-256 为 `5788b90a2f58674a80bac5de9715962c9d3889bc5a4d055c1f0acfa9f39e58e6`。每 480 个采样取 4,800 点 Hann 窗，补零至 24,000 点，在 180–2,598 Hz 中取幅度最大值，将 440 Hz 对应到 MIDI 69 后按最近半音取整。合并连续同音窗，保留至少 7 窗且首窗幅度大于 50,000 的段。`source.json` 保存 77 段及匹配的四组 `[76,75,76,75,76,71,74,72,69]`。首窗中心依次为 0.19、5.04、9.72、14.29 秒。频峰来自混合音频，触键时间缺测。

## 播放回调与日志复查

在 `source.json` 和 `report.json` 的 `events` 中用同一 `id` 定位。`centerCs` 的单位为百分之一秒，`target` 是目标帧号。`callback` 是 `playback.json` 中 `frames` 的下标；用它取出回调，再核对 `frame − target = delta`。`window` 和 `pitchMatches` 也存回调下标。汇总的 `summary.pitchMatches` 逐事件计数，一个窗内有多个匹配回调只加一次。

[实播](play.cjs)临时转为 VP8/Vorbis，Firefox 在 `requestVideoFrameCallback` 记录媒体时间、显示时间、呈现计数、缩小画面的绿色通道和，以及 4,096 点 Web Audio 频谱峰和时域均方根。取第 16 至 221 个频率格，频峰超过 −80 dB 时才换算 Hz。将均方根乘 2,000 后四舍五入并截到 100，达到 70 置为开，降到 40 置为关，其余保持。输出在分析节点之后静音，未测声卡或扬声器时延。

`playback.json` 记录单次播放。目标帧为首窗中心秒数乘帧率后向上取整，回调帧按媒体时间乘帧率后取最近整数。`report.json` 逐音列出不早于目标帧的首个回调及帧差，另列从中心起 130 ms 半开窗内的回调和音高命中，汇总双阈值切换与掉帧。测试核对实际回调偏差是否均在两帧内，每次播放独立记录。用首次命令打印的摘要赋给 `logSha`，可重新解码并复查同一轮日志。

```sh
python Services/Media/film.py "$clip" "$work/replay" --log "$work/film/playback.json" --sha256 "$logSha"
```

`--log` 与 `--sha256` 必须同时提供。可从原报告的 `logSha256` 取摘要。回读会重新解码原片并校验日志字节，随后重算报告，跳过 Firefox 实播。若要观察另一次调度，换用新输出目录并省去这两个选项。下面三次历史记录分别对应三份日志。

## 三次实播的观测值

218 上三次播放同一原片，每次核对 36 个事件。每次均有 35 处帧差为零、1 处晚一帧。下表按事件编号（从 0 起）分列帧差和音高，回读同一日志时逐字节比较报告。

| 提交 | 晚一帧的事件 | 音高命中 | 未命中事件 | `playback.json` SHA-256 |
| --- | --- | --- | --- | --- |
| `ce0716f` | 24 | 35/36 | 21 | `c9df8b5920086fa9a26beb63b20695c337c5b590e35d0ef8ecb9a3a3c178c644` |
| `e9c1a1b` | 0 | 36/36 | 无 | `442c9e991c778ee95ed13d588c4dd53a5d3ae466da22c6324fe43638a0921b59` |
| `f78715d` | 0 | 35/36 | 17 | `5cb9a648bd5336adb2e19670e48e387c28f9f07b4a4ff00a0f39bc780bf67ba2` |

`f78715d` 的事件 17 对应第 158 帧，帧差为零。原片分析得到 MIDI 69。自 6.57 秒起的 130 ms 内，两次回调的频峰为 527.34375 和 878.90625 Hz，分别取整为 MIDI 72 和 81。按此判据，该窗的音高未命中。

## 独立标注的比较条件

把 `template.json` 的副本分发给标注者，保持每行的 `id`、`centerCs`、`midi` 与 `target` 不变。回读命令末尾可加 `--annotations A.json B.json`。程序按署名两两比较：任一侧为空时记 `undecided`，双方都有文本时按原文是否相同记 `agree` 或 `disagree`。即使只在一个字段出现分歧，也已经有可比较的意见；其他位置的空白仍列在 `undecided` 中。

`template.json` 按 36 处观测定位，独立标注者填写 `annotator`、`independent`、`source` 与 `locator`，在 `event`、`referent`、`rule` 分别记录事件判断、指涉和解释规则，未定留 `null`。将真实文件以 `--annotations` 接在命令后，`comparison.json` 保留各自来源，并按人对、位置、字段逐项比较原文。仅当至少两人在同一位置的同一字段都给出判断时，`pending` 才变为假。无人提交、仅一份提交、两份全空或判断位置与字段互不重合均保留待审。测试中的临时差异只用于核对比较逻辑。
