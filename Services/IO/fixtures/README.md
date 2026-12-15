# MusicXML 导入测试谱与预期事件

[导入器](../score_io.py) · [集成测试](../test_score_io.py) · [运行环境](../../README.md#构建与集成测试) · [已发表的样例](#已发表的样例)

核对读回结果时，先比较每个声部的事件数和总时值，再逐事件比较休止、书写音高与时值。只比较 MIDI 键号会遗漏等音异名。

这里有四份 MusicXML 测试谱。先用两份手写谱核对分谱、声部和拼写，再用两份已发表的样例核对完整小节和弱起。比较时按 [Core 事件](../../../Core/README.md)的顺序读取 `voices`，每个声部从零开始累加时值。两份手写 XML 都表示[交换示例](../README.md#运行示例)中的 `exampleScore`，取 `divisions=1`，即一个单位为四分音符。导入后应有两个声部，时长都为两拍。

| 位置 | 第一拍 | 第二拍 |
| --- | --- | --- |
| 上声部 | C♯4 | D♭4 |
| 下声部 | 休止 | G3 |

按[运行示例](../README.md#运行示例)构建并安装依赖后，可从仓库根目录运行 `python Services/IO/test_score_io.py`。[测试](../test_score_io.py)先核对 XML 中的分谱、声部号和回退量，再把两次导入的 JSON 分别与 Lean 导出的 `exampleScore` 比较。若两个声部先后响起，检查回退记号；若音符被合并，检查分谱和声部号的组合。

- 单 part 谱先把上声部写完，用 `backup=2` 将游标倒回小节开头，才写下声部。导入器须把它们放回同样的两拍。[同一谱表里的两声部](duet-shared-part.musicxml)
- 双 part 谱把旋律分别交给 `Upper` 和 `Lower`，两边都写 `voice=1`。即使声部编号相同，来自两个 part 的音也要分开。[分谱里的两声部](duet-two-parts.musicxml)

单独检查时，把[导入命令](../README.md#运行示例)的输入改成任一手写谱的路径，输出写入新 JSON。查 `voices[0][0].pitch` 和 `voices[0][1].pitch`，字母依次为 C、D，变化量依次为 1、−1。查 `voices[1][0]`，应读到 `pitch = null`、`duration = [1,1]`。这一个休止确定了 G3 与 D♭4 同时开始。

## 已发表的样例

下列两份样例都只有一个小节。[完整小节](hello-world.musicxml)导入为一个时值 `[4,1]` 的事件；[弱起](bwv269-pickup.musicxml)导入为四个并行的 `[1,1]` 事件，全谱只占一拍。检查弱起时，若得到三拍，先核对是否按拍号补足了小节；若得到四拍，检查是否误将四个声部的时值相加。

### 单声部完整小节

中央 C 的全音符占满一个 4/4 小节。`hello-world.musicxml` 收录了 MusicXML 4.0 教程第一个代码块的完整 XML。Copyright © 2004–2021 the Contributors to the MusicXML Specification. [W3C Music Notation Community Group 教程](https://www.w3.org/2021/06/musicxml40/tutorial/hello-world/) · [原文版权与许可](https://www.w3.org/2021/06/musicxml40/)

### 四声部弱起

`bwv269-pickup.musicxml` 是 J. S. Bach《Aus meines Herzens Grunde》BWV 269 的弱起。谱头写 3/4，第 0 小节里四个声部同唱 G4、D4、B3、G2，只占一拍。摘录保留原标题、谱组、四个 part 的第 0 小节，以及歌词、谱号、调号、拍号、编码者和排版信息。

最初的摘录来自 music21 v9.7.1。制作时从 `bwv269.mxl` 取出 `bwv269.xml`，去掉后续小节，再把 XML 写回文件。后来从 v10.5.2 独立解压并导入了同一弱起。两版 MXL 归档的 SHA-256 都是 `9676f11a2b26488bcf30db90c15576caa1ea2a616b909e376d44b8b804e9d138`。[v10.5.2 原谱](https://github.com/cuthbertLab/music21/blob/a1ee14f0bdcb56acc005d57151afaab2368bd709/music21/corpus/bach/bwv269.mxl) · [v9.7.1 原谱](https://github.com/cuthbertlab/music21/blob/0ea1e00570b76048b8332da50f2f90ef1fbed906/music21/corpus/bach/bwv269.mxl) · [music21 语料与版权](https://music21.org/music21docs/about/referenceCorpus.html)
