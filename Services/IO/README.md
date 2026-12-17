# 乐谱导入、导出与渲染

构建 `ScoreIO` 后，可以直接使用 [ScoreData](ScoreData.lean) 的编解码接口：

```lean
import Services.IO.ScoreData
open Musiclib.ScoreIO

#check ScoreData.encode
#check ScoreData.decode
#check EventData.decode
```

`ScoreData.decode` 接受版本 `1`。事件时值用自然数对 `(n, d)` 表示；`d = 0` 时解码报错，`n = 0` 且 `d > 0` 时得到零时值。后续[对位校验](../Validation/README.md)要求事件时值严格为正。文件转换使用 [score_io.py](score_io.py)，测试输入见 [MusicXML 样例](fixtures/README.md)。

[示例](#运行示例)的上声部依次奏 C♯4、D♭4，下声部先休止再奏 G3，全谱两拍。在 [Core 的记谱模型](../../Core/README.md)中，上声部有两种拼写。导出为 MIDI 后两音都用键 61，仍有两次起奏。若后续要检查[声部规则](../Validation/README.md)，请保留带拼写和休止的 `ScoreData`；若只核对发声时刻，则比较 MIDI 音符的键号和区间。

| 目标 | 使用方式 | 复核方法 |
| --- | --- | --- |
| 查看原事件 | [Infoview](#在-lean-infoview-中读谱) | 悬停检查声部、音名、起点和时值 |
| 交换乐谱 | [从 Lean 导出](#从自己的-lean-乐谱导出) | 在[支持子集](#可交换的子集)内核对 MusicXML 或 LilyPond 的两种拼写 |
| 对读 MIDI | [运行示例](#运行示例) | 比较键号和起止 tick，两个音同键 |
| 刻谱与播放 | [PDF 与音频](#实际生成-pdf-和音频) | 检查文件和实际渲染结果 |

## 在 Lean Infoview 中读谱

[ScoreWidget.lean](ScoreWidget.lean) 通过锁定版本的 [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4/tree/106ff4fafc74ef4ac99d81dbf3ab399118f497a5) 显示 `Core.Score`。首次使用时在仓库根运行 `lake build +Syntax.BachSATB +ProofWidgets.Component.HtmlDisplay`，构建示例谱和显示组件。打开该文件，把光标移到 `#html display Schenker.SATB.R278.score`。每行一个声部，横向每拍 100 像素。蓝色标音符，灰色标休止，悬停可查原事件号、音名与有理数起始拍。图中采用事件时间线，精确时值在 `timeline` 中保留。命令行用 `lake env lean --error=hasSorry Services/IO/ScoreWidget.lean` 核对组件类型和时值、拼写的谱例。

Lean 4.34.0 配合上方锁定的 ProofWidgets 提交。两个 `#html` 命令分别检查四行（3、5、4、3 个事件）与一行（4 个事件）。后一行从 0 开始，依次为休止 1/3 拍、C♯4 1/2 拍、C♯4 1/2 拍、D♭4 1/128 拍。起点依次为 0、1/3、5/6、4/3。两次 C♯ 的事件号分别为 1、2。起点和终点各向下取整到像素，宽度取两端之差减 2 且至少 1 像素，窄于 30 像素隐藏框内文字。悬停提示保留原始有理时值。

### 编辑器核对记录

在 218 的 `2b2fc75` 工作副本上使用 OpenVSCode 1.109.5、lean4 VSIX 0.0.246、Lean 4.34.0 和上述 ProofWidgets，通过 Playwright 1.55.1 与 Firefox 141.0 操作编辑器。因 DNS 故障，由 Playwright 将 8 个资源请求指向同版 VSIX 的 `dist` 原始文件。Lean 扩展、语言服务与 Infoview 均在运行。命令行 `#guard` 检查生成的行数、事件数和短谱例的标题文本，另有以下实测。

| 操作 | 结果 |
| --- | --- |
| 光标置于 71 行第 3 列，切换 Default Dark Modern 与 Default Light Modern | 背景依次为 `#1f1f1f`、`#ffffff`，WebView 前景分别为 `rgb(204,204,204)`、`rgb(59,59,59)`。四行 3、5、4、3 个事件，逐项核对 `title`、`aria-label`、音名、事件号、起点和时值。指针悬停触发 `:hover`，原生提示气泡未单独截屏。 |
| 窗口缩至 840 × 850，横向滚动到末尾 | SVG 宽 448 像素，可视宽 168 像素，滚动量 280 像素。 |
| 移到 72 行第 3 列 | 四个事件的矩形宽度依次为 31、48、48、1 像素。最后的 D♭4 留有 1/128 拍的精确提示。 |
| 关闭全部标签页，再打开文件回到 71 行第 3 列 | 原四行各项与首次读取一致。 |

远端记录 `run-2b2fc75.rX8wcwqr/ide-result.json` 包含测量值及 `dark`、`narrow`、`light`、`edge`、`reopened` 五张截图的 SHA-256。记录文件的 SHA-256 为 `27480c86396123fc0c5a5e8de4d3bcc7db8c4b4e6f7b651412d96c94bfeb9c46`。

### 首次构建核对

在 218 的临时校验副本中移走 `ProofWidgets.Component.HtmlDisplay` 的编译缓存。`b23aac1` 的服务构建未指定此模块，随后校验 `ScoreWidget.lean` 因缺失 `ProofWidgets/Component/HtmlDisplay.olean` 失败。`939d218` 在同样条件下按 [CI](../../.github/workflows/ci.yml) 构建 `ScoreIO ScoreValidation FiniteSynthesis ScoreTemplates +ProofWidgets.Component.HtmlDisplay`，随后校验通过。记录为 `run-939d218.hUt7CZez`，工具链和依赖版本未改动。

## 运行示例

先在仓库根构建 `ScoreIO` 并安装 Python 依赖。下面用 Python 3.12 或更新版本及仓库指定的 Lean 工具链。`example` 直接从 Lean 的 `exampleScore` 生成交换文件，每条转换命令最后一个参数都是写入路径。

```sh
lake build ScoreIO
python -m pip install -r Services/IO/requirements.txt
mkdir -p _scratch
python Services/IO/score_io.py example _scratch/example.json
python Services/IO/score_io.py export musicxml _scratch/example.json _scratch/example.musicxml
python Services/IO/score_io.py import musicxml _scratch/example.musicxml _scratch/xml.json
python Services/IO/score_io.py export midi _scratch/example.json _scratch/example.mid
python Services/IO/score_io.py import midi _scratch/example.mid _scratch/notes.json
python Services/IO/score_io.py export lilypond _scratch/example.json _scratch/example.ly
python Services/IO/score_io.py import lilypond _scratch/example.ly _scratch/ly.json
python Services/IO/test_score_io.py
```

将 `example.json` 与 `xml.json`、`ly.json` 作为 JSON 对象比较：三份都应有 `version = 1` 和两行 `voices`，每行两个事件，四个 `duration` 均为 `[1,1]`。上行两个音的 `letter` 与 `alter` 分别为 `C`、`1` 和 `D`、`-1`；下行第一个事件的 `pitch` 为 `null`。也可从[手写的两种 MusicXML 分谱](fixtures/README.md)出发核对同一结果。

`notes.json` 采用另一种结构：`ppqn = 480`，`tracks` 保存轨号、通道和轨尾 tick；`notes` 保存所属轨/通道、键号及起止 tick。示例有两个轨道，键 61 先在 `[0, 480)` 发声，随后键 55 和 61 同在 `[480, 960)` 发声。轨号可恢复为声部顺序，tick 间隙可恢复休止与时值；MIDI 不含音名拼写、和弦标签或段落结构。`score_io.py export` 和校验器需要前一组文件中的 `version` 与 `voices`。

## 从自己的 Lean 乐谱导出

Lean 的 `Musiclib.Core.Score` 让每个声部从零开始，依次排放音符与休止，四分音符占一拍。`ScoreData.lean` 把它编码为版本 1 JSON。一个 C♯4 四分音符写成 `{"pitch":{"letter":"C","alter":1,"octave":4},"duration":[1,1]}`，休止的 `pitch` 为 `null`。声部顺序、字母、整数变化量、八度和精确分数时值都保留下来。

[命令行](score_io.py)在导出前调用 [Lean 的 `normalize`](Main.lean)，读回 MusicXML 和 LilyPond 时也做同样的检查。程序先检查字段，再将数据解码成 `Score` 并重新编码。未知版本、多余字段、非法字母、负时值和零分母都会报错。`ScoreData` 允许分子为零，下面三种交换格式都要求事件时值为正。

把下面的代码保存为 `_scratch/MyScore.lean`，将 `myScore` 换成自己的 `Score`。运行 `lake env lean --run _scratch/MyScore.lean > _scratch/my-score.json`，再把 JSON 交给前面的 `export` 命令。

```lean
import Services.IO.ScoreData

open Musiclib.Core Musiclib.ScoreIO

def myScore : Score := ⟨[⟨[.note ⟨.A, 0, 4⟩ 1]⟩]⟩

def main : IO Unit := IO.println (Lean.toJson (ScoreData.encode myScore)).compress
```

[`ScoreData.decode_encode`](ScoreData.lean) 对任意 Lean `Score` 证明先编码再解码能拿回原谱。外部文件经过各自的解析器和写出器，[集成测试](test_score_io.py)对 MusicXML、LilyPond 比较可交换子集内的事件，对 MIDI 比较发声键号与时间。若要核查原小节号和歌词等源谱信息，应另存原件；[巴赫全曲导入](../Corpus/README.md#从-core-事件回到原谱)另为事件建立原谱索引。

## 可交换的子集

导入时要区分单个 part 中的多个声部和多个 part 中相同的声部号。可用[两份同谱异写的测试文件](fixtures/README.md)核对。

| 格式 | 支持范围 | 拒绝情形举例 |
|---|---|---|
| MusicXML | 读取 `score-partwise` 3.0/4.0 的有序 part、对应小节和命名 voice。`backup` 回退当前小节游标；同一 voice 的音符与休止按真实起点排序。`divisions` 从小节开头继承，弱起长度按实际事件计算。导出 4.0，每声部一个 part，以其时值分母的最小公倍数确定精度。 | 越过小节开头的 `backup`、同一 voice 的事件重叠、`forward`、小节编号不一致、小节中途改变 `divisions`、和弦、延音线、反复、装饰音（如颤音）、踏板指示、乐器移调（`transpose`）、微分音、超出 0–9 的八度与零时长事件。 |
| MIDI | 导出同步 SMF 1，每声部一轨，各占独立非打击乐通道，支持 1–15 声部。固定 PPQN 480。回读支持 SMF 0/1 的单声部轨、`note_on`、`note_off`、零力度 `note_on` 以及每轨末尾的 `end_of_track`。 | 非整数 tick、零时长、键超出 0–127、超出 SMF delta-time 上限、SMPTE 时间码、非 480 PPQN、声部内重叠或未配对的音符、控制器（含延音踏板 CC64）与变速等其他消息。 |
| LilyPond | 读取 `2.24.0`、`nederlands` 及 `\score { << … >> }` 中的并行 `\new Staff { … }`。绝对音名支持重降至重升、八度 0–9。未加八度标记的 `c` 是 C3。每个音符或休止都显式写 `4` 或 `4*n/d`，其中 `n,d` 为正整数。 | 相对音高、隐式时值、其他时值写法、和弦、连音线、变量、Scheme 与额外命令；空谱或零时长事件。 |

同是 `voice=1`，在不同 part（分谱）里仍是两个声部。导入时先按 `part-list` 逐份读谱，再按 voice 在该 part 中第一次出现的顺序排列。省略 voice 的事件算作该 part 的 `1`。输入给命令行的是解压后的 `score-partwise` XML，`version` 可取 `3.0` 或 `4.0`。若手上是 `.mxl`，先照 `META-INF/container.xml` 中 `rootfile` 的路径取出主谱 XML。

BWV 269 的第 0 小节标了 3/4，四个声部却都只唱一拍，这是弱起。下一小节就从这一拍结束处开始。导入器让各 part 的同一小节同时开始，用实际 `duration/divisions` 算出最晚的结束时刻，再开始下一小节。声部进入前有空隙就补等长的休止。谱上可以省略 `implicit="yes"`。

谱上的调号可以在小节开头读入，也可在后续小节开头改调。每个音实际取值看自己的 `step`、`alter`、`octave`，省略 `alter` 就按零算。导入后只留声部事件，调号、谱号、拍号、符干、歌词、版面和原 part 分组都会丢失。小节中第一个有时值事件之后再出现 `<attributes>` 会报错。乐器移调 `<transpose>`、发声延音线 `<tie>`、记谱延音线 `<notations><tied>`（含跨小节）也会报错。

## 实际生成 PDF 和音频

CI 让 LilyPond 刻两份谱，再用 FluidSynth 和 TimGM6mb 声库播放同一份谱导出的 MIDI。一份是 Lean 双声部例子，另一份是 `import musicxml` 读进来的 BWV 269 四声部弱起。程序检查 PDF 头尾、WAV 实际采样及每一拍的音量。双声部有两拍，弱起只有一拍，每拍峰值至少 32/32768。输出为 44.1 kHz、16 位 PCM WAV。CI 在临时目录运行，结束后清理；Ubuntu 24.04 可用以下命令将文件留在自己的输出目录。[这两份谱的出处](fixtures/README.md)

```sh
sudo apt-get install --no-install-recommends lilypond fluidsynth timgm6mb-soundfont
python Services/IO/check_render.py _scratch/render --soundfont /usr/share/sounds/sf2/TimGM6mb.sf2
```

打开输出目录中的 `.pdf` 看谱、`.wav` 听声音；同目录还有 `.json`、`.ly` 和 `.mid`。整首巴赫众赞歌的读法与这里的通用交换子集分别说明。[全曲语料](../Corpus/README.md) · [研究计划](../../PHASE1.md#v1)
