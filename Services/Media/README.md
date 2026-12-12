# 演奏视频的主题回归与实播帧

[原片](https://github.com/WalaHassine/Beyond_Harmonies/blob/c8ff4bca62a9f339d5c1e25bfbb49bfbf38e50ed/BeyondHarmonies/assets/video/piano/piano_furElise01_v4.mp4)的 Git 对象为 `e9b02f6860b0da49f99636b9b1182e8d4d221b9a`，SHA-256 为 `90a5a8c7b310d99f92be1707a9d995988d73f73674aba094932c65e76e017920`。片段由外部提供，仓库只含核对程序。使用 Python 3.12、NumPy、GStreamer 的 `gst-launch-1.0`、H.264 与音频解码器、VP8、Vorbis、WebM 插件，以及 Node、Playwright 和配套 Firefox。Node 需能从 `Services/Media` 或 `NODE_PATH` 找到 `playwright`。

```sh
clip="$sources/piano_furElise01_v4.mp4"
python Services/Media/film.py "$clip" "$work/film"
python Services/Media/test_film.py --source "$clip" --run "$work/film" -v
```

[原件分析](film.py)按 24,000/1,001 帧每秒、320 × 180 解码，核对 499 帧。音频为 48 kHz 单声道小端有符号 16 位 PCM，1,994,752 字节，SHA-256 为 `5788b90a2f58674a80bac5de9715962c9d3889bc5a4d055c1f0acfa9f39e58e6`。每 480 个采样取 4,800 点 Hann 窗，补零至 24,000 点，在 180–2,598 Hz 中取幅度最大值，将 440 Hz 对应到 MIDI 69 后按最近半音取整。合并连续同音窗，保留至少 7 窗且首窗幅度大于 50,000 的段。`source.json` 保存 77 段及匹配的四组 `[76,75,76,75,76,71,74,72,69]`。首窗中心依次为 0.19、5.04、9.72、14.29 秒。频峰来自混合音频，触键时间缺测。

[实播](play.cjs)临时转为 VP8/Vorbis，Firefox 在 `requestVideoFrameCallback` 记录媒体时间、显示时间、呈现计数、缩小画面的绿色通道和，以及 4,096 点 Web Audio 频谱峰和时域均方根。取第 16 至 221 个频率格，频峰超过 −80 dB 时才换算 Hz。将均方根乘 2,000 后四舍五入并截到 100，达到 70 置为开，降到 40 置为关，其余保持。输出在分析节点之后静音，未测声卡或扬声器时延。

`playback.json` 是本轮实际日志。目标帧为首窗中心秒数乘帧率后向上取整，回调帧按媒体时间乘帧率后取最近整数。`report.json` 逐音列出不早于目标帧的首个回调及帧差，另列从中心起 130 ms 半开窗内的回调和音高命中，汇总双阈值切换与掉帧。测试核对实际回调偏差是否均在两帧内，每次播放独立记录。用首次命令打印的摘要赋给 `logSha`，可重新解码并复查同一轮日志。

```sh
python Services/Media/film.py "$clip" "$work/replay" --log "$work/film/playback.json" --sha256 "$logSha"
```

`template.json` 按 36 处观测定位，独立标注者填写 `annotator`、`independent`、`source` 与 `locator`，在 `event`、`referent`、`rule` 分别记录事件判断、指涉和解释规则，未定留 `null`。将真实文件以 `--annotations` 接在命令后，`comparison.json` 保留各自来源，并按人对、位置、字段逐项比较原文。仅当至少两人在同一位置的同一字段都给出判断时，`pending` 才变为假。无人提交、仅一份提交、两份全空或判断位置与字段互不重合均保留待审。测试中的临时差异只用于核对比较逻辑。
