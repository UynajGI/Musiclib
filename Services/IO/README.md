# IO：ScoreData 与交换格式

`Services/IO/score_io.py` 是命令行入口。它用 `Services/IO/Main.lean` 调用 Lean 的 `ScoreData` 解码/规范化，再在支持子集内读写 MusicXML、MIDI 和 LilyPond。Python 依赖固定为 `mido==1.3.3`（`Services/IO/requirements.txt`）。

## 命令与产物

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
```

`example` 通过 Lean 的 `example` 命令生成 ScoreData JSON。`export FORMAT INPUT OUTPUT` 先将输入交给 Lean `normalize`，再写出目标格式；`import FORMAT INPUT OUTPUT` 先由 Python 解析，MusicXML/LilyPond 结果再交给 Lean `normalize`，MIDI 直接写出 MIDI 解析结果。输出文件由命令覆盖写入。

ScoreData v1 顶层包含 `version` 与 `voices`。声部是事件数组；音符保存 `pitch.letter`、整数 `pitch.alter`、`pitch.octave` 和正有理 `duration`，休止以 `pitch: null` 表示。Lean 侧 `ScoreData.decode_encode` 证明 Lean `Score` 编码后可解码回原值。命令行额外要求规范 JSON；未知版本、多余字段、非法音名、无效时值和零分母会被拒绝。

## 格式子集

| 格式 | 读写范围 | 主要丢失或拒绝项 |
|---|---|---|
| MusicXML | `score-partwise`；按 part 和 voice 投影事件，读取小节游标、`backup`、正有理时值和拼写音高；导出 4.0 | 和弦、`forward`、延音线、反复、装饰音、踏板、移调、微分音、重叠事件、非法小节/`divisions` 等不在子集内 |
| MIDI | 导出 SMF 1，PPQN 480，每声部一轨/通道；读 SMF 0/1 中可配对的 `note_on`/`note_off`（零力度 `note_on` 也可） | 只保留键号和起止 tick；音名拼写、休止分段和声部语义丢失；非 480 PPQN、控制器、变速、重叠/未配对音符等被拒绝 |
| LilyPond | 读 `2.24.0`、`nederlands`、并行 `\new Staff`；绝对音名和显式正时值 | 相对音高、隐式时值、和弦、变量、Scheme、额外命令、空谱和零时值不支持 |

MIDI 回读结构不是 ScoreData：包含 `ppqn` 与 `notes`，每项是键号及 `[start,end)` tick。MusicXML/LilyPond 回读才会再次经过 ScoreData 校验。

## 从 Lean 导出

将自定义 `Score` 编码为 JSON 的最小程序：

```lean
import Services.IO.ScoreData
open Musiclib.Core Musiclib.ScoreIO

def myScore : Score := ⟨[⟨[.note ⟨.A, 0, 4⟩ 1]⟩]⟩
def main : IO Unit := IO.println (Lean.toJson (ScoreData.encode myScore)).compress
```

保存为 `_scratch/MyScore.lean` 后运行：

```sh
lake env lean --run _scratch/MyScore.lean > _scratch/my-score.json
python Services/IO/score_io.py export musicxml _scratch/my-score.json _scratch/my-score.musicxml
```

Lean 命令本身依赖仓库工具链；导出命令会再次校验输入。

## PDF、音频和 Infoview

`ScoreWidget.lean` 是 ProofWidgets 显示组件，构建 `+ProofWidgets.Component.HtmlDisplay` 后可在 Lean Infoview 中查看 `Core.Score`。`check_render.py` 负责把指定的 LilyPond/MIDI/FluidSynth 外部渲染结果写入检查目录；刻谱和声库不属于 Python 依赖锁定范围，应以脚本参数和实际工具版本为准。

## 测试证据

```sh
python Services/IO/test_score_io.py
```

测试覆盖 ScoreData 规范化、MusicXML 分谱/voice、MIDI 时间和 LilyPond 交换子集。`fixtures/README.md` 说明手写双声部、完整小节和弱起样例。当前 worktree 未执行测试，本文不报告通过结果。
