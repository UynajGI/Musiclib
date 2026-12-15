# Media：视频频峰提取与实播日志回放

本服务处理固定的钢琴演奏视频：`film.py` 解码原片、抽取音频主峰并定位九音主题；默认调用 `play.cjs` 转码并在 Firefox 中播放，记录视频帧回调和 Web Audio 数据；也可读已有日志重算报告。输入视频必须与脚本内固定 SHA-256 一致。

## 依赖与输入

需要 Python 3 与 NumPy、`gst-launch-1.0`（GStreamer，含视频/音频解码及 VP8、Vorbis、WebM 插件）、Node、可导入的 `playwright` 和 Playwright Firefox。原片不随服务脚本自动提供。程序校验的原件 SHA-256 为 `90a5a8c7b310d99f92be1707a9d995988d73f73674aba094932c65e76e017920`。输出路径必须尚不存在，因为程序以新建目录/独占写入方式保存文件。

```sh
python Services/Media/film.py /path/to/piano_furElise01_v4.mp4 _scratch/film
```

参数依次是原片和输出目录。脚本调用 GStreamer 将视频解为 320×180、24000/1001 fps，将音频转换为 48 kHz 单声道 S16LE，并校验帧数、音频字节数及 PCM 摘要。NumPy 对 4,800 点窗口乘 Hann 窗、补零到 24,000 点，在指定频率范围取最大 FFT 幅度，转为 MIDI 半音；合并连续同音窗口，按脚本阈值筛段并定位固定九音序列。

默认运行 `play.cjs`：转成临时 WebM，启动 Playwright Firefox，在浏览器 `requestVideoFrameCallback` 中记录媒体时间、显示时间、呈现计数、画面亮度、4,096 点音频 FFT 峰和时域 RMS。临时 WebM 在系统临时目录删除；浏览器播放日志写入输出目录。

## 输出文件

| 文件 | 内容 |
|---|---|
| `source.json` | 原片与解码 PCM 摘要、视频格式、音高段和主题事件 |
| `playback.json` | 单次浏览器回调、音频测量、浏览器及转码摘要 |
| `report.json` | 逐事件目标帧、首个不早于目标帧的回调、帧差、频峰匹配及汇总 |
| `template.json` | 36 个事件的独立标注空表 |
| `comparison.json` | `--annotations` 提交的标注意见逐字段比较 |

程序只把音频混合信号的主峰映射为音高；不能分离同一时刻的多声部。播放回调和静音 Web Audio 分析不是扬声器声压或声卡到达延迟测量。

## 回读已有日志

`--log` 与 `--sha256` 必须同时提供。摘要来自 `film.py` 首次运行打印的 `sha256`，验证日志原始字节后重新分析，不再启动 Firefox：

```sh
python Services/Media/film.py /path/to/piano_furElise01_v4.mp4 _scratch/replay \
  --log _scratch/film/playback.json --sha256 LOG_SHA256
```

`--annotations FILE...` 可附加标注 JSON。每份文件需要与模板定位相同的 `id`、`centerCs`、`midi`、`target`，并含来源、署名和三个可空判断字段。比较器按两两署名比较原文是否相同，并保留 `undecided`；它不判断解释是否正确，也不认证署名身份。

## 验证

```sh
python Services/Media/test_film.py --source /path/to/piano_furElise01_v4.mp4 --run _scratch/film -v
```

测试通过源码输出复核解码、报告与日志回放路径。若无匹配原片、依赖、Firefox 或历史日志，不能据此声称实播验证完成。本轮未执行该测试。
