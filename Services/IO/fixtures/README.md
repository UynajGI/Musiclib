# 用哪几份谱检查 MusicXML 导入？

先看两份手写的双声部。上声部先奏 C♯4，再奏 D♭4；下声部先休止，再奏 G3。四个事件各占一拍，所以全谱两拍结束。这就是 Lean 的 `exampleScore`。两份 XML 都用 `divisions=1`（一个时值单位等于一枚四分音符），但把两条旋律写在不同位置。

- 单 part 谱先把上声部写完，用 `backup=2` 将游标倒回小节开头，才写下声部。导入器须把它们放回同样的两拍。[同一谱表里的两声部](duet-shared-part.musicxml)
- 双 part 谱把旋律分别交给 `Upper` 和 `Lower`，两边都写 `voice=1`。即使声部编号相同，来自两个 part 的音也要分开。[分谱里的两声部](duet-two-parts.musicxml)

## 已发表的样例

中央 C 的全音符占满一个 4/4 小节。`hello-world.musicxml` 收录了 MusicXML 4.0 教程第一个代码块的完整 XML。Copyright © 2004–2021 the Contributors to the MusicXML Specification. [W3C Music Notation Community Group 教程](https://www.w3.org/2021/06/musicxml40/tutorial/hello-world/) · [原文版权与许可](https://www.w3.org/2021/06/musicxml40/)

`bwv269-pickup.musicxml` 是 J. S. Bach《Aus meines Herzens Grunde》BWV 269 的弱起。谱头写 3/4，第 0 小节里四个声部同唱 G4、D4、B3、G2，只占一拍。摘录保留原标题、谱组、四个 part 的第 0 小节，以及歌词、谱号、调号、拍号、编码者和排版信息。

最初的摘录来自 music21 v9.7.1。制作时从 `bwv269.mxl` 取出 `bwv269.xml`，去掉后续小节，再把 XML 写回文件。后来从 v10.5.2 独立解压并导入了同一弱起。两版 MXL 归档的 SHA-256 都是 `9676f11a2b26488bcf30db90c15576caa1ea2a616b909e376d44b8b804e9d138`。[v10.5.2 原谱](https://github.com/cuthbertLab/music21/blob/a1ee14f0bdcb56acc005d57151afaab2368bd709/music21/corpus/bach/bwv269.mxl) · [v9.7.1 原谱](https://github.com/cuthbertlab/music21/blob/0ea1e00570b76048b8332da50f2f90ef1fbed906/music21/corpus/bach/bwv269.mxl) · [music21 语料与版权](https://music21.org/music21docs/about/referenceCorpus.html)
