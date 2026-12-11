# 从 Lean 乐谱读写谱面

`Core.Time.Score` 的各声部同时从零开始，每个声部顺序排放音符与休止。四分音符占一拍。`ScoreData.lean` 将这个 Lean 对象编码为版本 1 JSON，保留声部次序、音名字母、整数变化量、八度和精确的有理时值。JSON 的每个事件形如 `{"pitch":{"letter":"C","alter":1,"octave":4},"duration":[1,1]}`，休止的 `pitch` 为 `null`。导出先由 Lean 解码再重新编码。MusicXML 与 LilyPond 的回读同样经过 Lean。未知版本、额外字段、非法字母、负时值与零分母均报错。

## 运行示例

在仓库根目录用 Python 3.12 或更新版本和仓库指定的 Lean 工具链运行。命令的最后一个参数是输出文件路径。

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

`example` 直接编码 Lean 的 `exampleScore`。上声部依次奏 C♯4、D♭4，下声部休止一拍再奏 G3。四个事件各占一拍，总时长两拍。MusicXML 与 LilyPond 可还原这四个事件的拼写和时值。MIDI 回读返回 `ppqn` 及 `notes`，每项记录 `key`、`start`、`end`，起止使用文件的 tick。在 PPQN 480 下，期望的发声为键 61 在 `[0, 480)`，键 55 与 61 同时在 `[480, 960)`。MIDI 投影舍去记谱拼写、休止分段与声部标识。

## 从自己的 Lean 乐谱导出

构建 `ScoreIO` 后，自己的 Lean 文件可直接导入编码器。下例的 `main` 接受替换成任意 `Score` 的 `myScore`。将文件保存为 `_scratch/MyScore.lean` 后运行 `lake env lean --run _scratch/MyScore.lean > _scratch/my-score.json`，即可将产物交给任一 `export` 命令。

```lean
import Services.IO.ScoreData

open Musiclib.Core Musiclib.ScoreIO

def myScore : Score := ⟨[⟨[.note ⟨.A, 0, 4⟩ 1]⟩]⟩

def main : IO Unit := IO.println (Lean.toJson (ScoreData.encode myScore)).compress
```

`ScoreData.decode_encode` 证明了对每个 Lean `Score`，解码其编码都得到原谱。MIDI 的键与时间投影有单独的集成测试。

## 可交换的子集

| 格式 | 支持范围 | 拒绝情形举例 |
|---|---|---|
| MusicXML | 读取 `score-partwise` 3.0/4.0 的有序 part、对应小节和命名 voice。`backup` 回退当前小节游标；同一 voice 的音符与休止按真实起点排序。`divisions` 从小节开头继承，弱起长度按实际事件计算。导出 4.0，每声部一个 part，以其时值分母的最小公倍数确定精度。 | 越过小节开头的 `backup`、同一 voice 的事件重叠、`forward`、小节编号不一致、小节中途改变 `divisions`、和弦、延音线、反复、装饰音（如颤音）、踏板指示、乐器移调（`transpose`）、微分音、超出 0–9 的八度与零时长事件。 |
| MIDI | 导出同步 SMF 1，每声部一轨，各占独立非打击乐通道，支持 1–15 声部。固定 PPQN 480。回读支持 SMF 0/1 的单声部轨、`note_on`、`note_off`、零力度 `note_on` 以及每轨末尾的 `end_of_track`。 | 非整数 tick、零时长、键超出 0–127、超出 SMF delta-time 上限、SMPTE 时间码、非 480 PPQN、声部内重叠或未配对的音符、控制器（含延音踏板 CC64）与变速等其他消息。 |
| LilyPond | 读取 `2.24.0`、`nederlands` 及 `\score { << … >> }` 中的并行 `\new Staff { … }`。绝对音名支持重降至重升、八度 0–9。未加八度标记的 `c` 是 C3。每个音符或休止都显式写 `4` 或 `4*n/d`，其中 `n,d` 为正整数。 | 相对音高、隐式时值、其他时值写法、和弦、连音线、变量、Scheme 与额外命令；空谱或零时长事件。 |

MusicXML 输入为解压后的 XML，根元素须为 `score-partwise`，`version` 须为 `3.0` 或 `4.0`。对 `.mxl`，先按 `META-INF/container.xml` 的 `rootfile` 路径取出主谱 XML。读取器按 `(part id, voice)` 区分声部，先按 `part-list` 的次序处理各 part，再按 voice 在该 part 中首次出现的次序写入 Lean `Score`。两个 part 各自的 `voice=1` 形成两个独立声部；未标 voice 的事件归入其所属 part 的 `1`。

**弱起。** 每一小节中的所有 part 从同一时刻开始；下一小节从本小节最晚的事件结束时刻开始。长度由 `duration/divisions` 决定，`implicit="yes"` 可省略。BWV 269 的第 0 小节标为 3/4，四个声部各奏一拍，因此下一小节从第 1 拍结束处开始。声部在下一事件之前的空隙以精确休止补足。

**调号、移调与延音线。** 音高取自各音符 `pitch` 的 `step`、`alter` 和 `octave`，省略 `alter` 时变化量为零。小节开头的 `<key>` 及后续小节开头的换调号可读入，调号本身在投影中舍去。小节中首个有时值的事件之后再出现 `<attributes>` 会报错。乐器移调 `<transpose>`、发声延音线 `<tie>` 和记谱延音线 `<notations><tied>` 都会导致导入报错，包括跨小节的延音线。谱号、拍号、符干、歌词、版面和原有 part 分组同样在声部投影中舍去。

## 刻谱与发声验收

Ubuntu CI 对两份乐谱执行同一条刻谱和发声管线。第一份由 `example` 命令直接编码 Lean 的双声部 `exampleScore`，第二份由 `import musicxml` 导入 BWV 269 四声部弱起。每份 `ScoreData` 分别导出 `.ly` 和 `.mid`，LilyPond 将前者刻成 PDF，FluidSynth 使用 TimGM6mb 声库将后者合成为 44.1 kHz、16 位 PCM WAV。验收检查 PDF 文件头尾和 WAV 实际采样，并逐拍检查黄金谱例的两拍与巴赫弱起的一拍，要求每拍峰值至少为 32/32768。CI 在 runner 的临时目录运行，步骤结束时清理产物。以下命令可在 Ubuntu 24.04 复现。[外部样例](fixtures/README.md)

```sh
sudo apt-get install --no-install-recommends lilypond fluidsynth timgm6mb-soundfont
python Services/IO/check_render.py _scratch/render --soundfont /usr/share/sounds/sf2/TimGM6mb.sf2
```

输出目录包含 `.json`、`.ly`、`.mid`、`.pdf` 和 `.wav`。完整语料与规则证明见后续阶段。[实施计划](../../PLAN.md)
