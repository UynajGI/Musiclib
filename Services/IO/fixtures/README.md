# IO fixtures：MusicXML 导入样例

目录包含四份 `score-partwise` MusicXML：两份手写双声部样例和两份公开样例。它们用于 `Services/IO/test_score_io.py` 的 MusicXML 解析与事件顺序检查，不是完整 MusicXML 语料。

| 文件 | 场景 | 预期投影 |
|---|---|---|
| `duet-shared-part.musicxml` | 一个 part 内两个 voice，以 `backup` 回到小节起点 | 两个声部各两拍：上声部 C♯4、D♭4；下声部休止、G3 |
| `duet-two-parts.musicxml` | 两个 part，各自 `voice=1` | part 不合并，仍得到两个声部 |
| `hello-world.musicxml` | 一个 4/4 小节的全音符 | 一个时值 `[4,1]` 的事件 |
| `bwv269-pickup.musicxml` | BWV 269 的四声部弱起摘录 | 四个并行 `[1,1]` 事件，总时长一拍 |

从仓库根目录导入：

```sh
python Services/IO/score_io.py import musicxml \
  Services/IO/fixtures/duet-shared-part.musicxml _scratch/duet.json
python Services/IO/test_score_io.py
```

比较时按 `voices` 顺序读取事件；MusicXML 的原小节号、歌词、谱号、调号和版面信息不会进入 ScoreData。`bwv269-pickup.musicxml` 保留源摘录的谱面元数据，但命令行只投影事件。样例文件自身不构成对外部原谱版本或版权的独立证明。
