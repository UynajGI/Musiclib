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
| MusicXML | UTF-8 等标准 XML 编码的 `score-partwise` 4.0。每个有序 `part` 对应一个声部，每个 part 使用一个小节。小节开头声明正整数 `divisions`，其后顺序列出带正整数 `duration` 的音高或休止，可显式写 `<voice>1</voice>`。导出按各声部时值分母的最小公倍数确定精度。 | 多小节、`backup`/`forward`、和弦、延音线、装饰音、微分音、八度超出 0–9、未知记谱字段、空谱或零时长事件。 |
| MIDI | 导出同步 SMF 1，每声部一轨，各占独立非打击乐通道，支持 1–15 声部。固定 PPQN 480。回读支持 SMF 0/1 的单声部轨、`note_on`、`note_off`、零力度 `note_on` 以及每轨末尾的 `end_of_track`。 | 非整数 tick、零时长、键超出 0–127、超出 SMF delta-time 上限、SMPTE 时间码、非 480 PPQN、声部内重叠或未配对的音符、控制器与变速等其他消息。 |
| LilyPond | 读取 `2.24.0`、`nederlands` 及 `\score { << … >> }` 中的并行 `\new Staff { … }`。绝对音名支持重降至重升、八度 0–9。未加八度标记的 `c` 是 C3。每个音符或休止都显式写 `4` 或 `4*n/d`，其中 `n,d` 为正整数。 | 相对音高、隐式时值、其他时值写法、和弦、连音线、变量、Scheme 与额外命令；空谱或零时长事件。 |

公开入口对超出子集的输入返回非零退出码。CI 通过同一入口生成样例、检查三种输出和回读、导入独立的三连音 MusicXML 片段，并检验典型拒绝情形。完整的语料导入与规则证明见后续阶段。[实施计划](../../PLAN.md)
