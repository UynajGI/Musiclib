# MusicXML 导入验收样例

两份手写双声部谱采用 `divisions=1`，都对应 Lean 的 `exampleScore`。上声部是 C♯4、D♭4，下声部休止一拍后奏 G3，四个事件各占一拍。[单 part 谱](duet-shared-part.musicxml) 将第一声部写完后用 `backup=2` 回到小节起点，再写第二声部。[双 part 谱](duet-two-parts.musicxml) 将上下声部分别放在 `Upper`、`Lower`，并在两个 part 中都显式使用 `voice=1`。

## 已发表的样例

`hello-world.musicxml` 保留 MusicXML 4.0 教程首个代码块的完整 XML。原例在 4/4 拍中谱写中央 C 全音符。Copyright © 2004–2021 the Contributors to the MusicXML Specification. [W3C Music Notation Community Group 教程](https://www.w3.org/2021/06/musicxml40/tutorial/hello-world/) · [原文版权与许可](https://www.w3.org/2021/06/musicxml40/)

`bwv269-pickup.musicxml` 摘自 J. S. Bach《Aus meines Herzens Grunde》BWV 269。样例最初取自 music21 v9.7.1。也已从 v10.5.2 独立解压并导入第一小节。两版的 `bwv269.mxl` 归档 SHA-256 均为 `9676f11a2b26488bcf30db90c15576caa1ea2a616b909e376d44b8b804e9d138`。从归档读取 `bwv269.xml`，保留原有标题、谱组、四个 part 和各自的第 0 小节，删除后续小节并重新序列化 XML。弱起四声同时奏 G4、D4、B3、G2，各占一拍。文件保留原有的歌词、谱号、调号、3/4 拍号、编码者信息和排版数据。[v10.5.2 原谱](https://github.com/cuthbertLab/music21/blob/a1ee14f0bdcb56acc005d57151afaab2368bd709/music21/corpus/bach/bwv269.mxl) · [v9.7.1 原谱](https://github.com/cuthbertlab/music21/blob/0ea1e00570b76048b8332da50f2f90ef1fbed906/music21/corpus/bach/bwv269.mxl) · [music21 语料说明](https://music21.org/music21docs/about/referenceCorpus.html)
