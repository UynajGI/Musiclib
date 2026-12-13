# 44.4 Māori waiata 的配词与旋律

两份公开转录记载了旧曲配新词的做法：Rangimarie 团体改编动作歌，旅游演出者用《Little Brown Jug》的曲调演唱毛利语歌词。两例均未逐音标出各音节的起止位置。传统吟唱中换段后如何分配音符，仍需有逐段配词的谱例或演唱记录。

## 换词演唱的记录

1. *Te Unga Waka: Huri Tau 25, Silver Jubilee 5th March 1966 to 1991*，第 17 页 “RANGIMARIE”。[纪念册题页和序言](https://github.com/vpumarvellite/vpumarvellite.github.io/blob/adef449c71e8d15ed1f33689f6583d662e1e1067/waka.txt#L1-L29)说明作者亲历所记事件，序言署 Pa Ryan；[第 17 页转录，第 1023 至 1053 行](https://github.com/vpumarvellite/vpumarvellite.github.io/blob/adef449c71e8d15ed1f33689f6583d662e1e1067/waka.txt#L1023-L1053)未单独署名。段首先交代团体继续排练 waiata 和 haka，随后记述 Johnny Tapiata 和 Miria 的创作：“they had put new words to old tunes and re-shaped them into beautiful action-songs.” 原文同时说到沿用旧曲和改编，适用范围为这批动作歌。引文按 `waka.txt` 的分页转录，合并行末换行；同站网页改写了该句。

2. Pita Sharples，[*Self-determination: It Takes Two*](https://www.scoop.co.nz/stories/PA0610/S00222/self-determination-it-takes-two.htm)，惠灵顿，2006 年 10 月 12 日，The Maori Party 发布的讲稿。[转录第 69 至 81 行](https://github.com/JavaGT/wearetheuniversity.org/blob/6e29a64601f55f46d4cd71fe7ebcae61852b2741/source/archive/scoop/te-pati-maori/2006-10-12_self-determination-it-takes-two.md?plain=1#L69-L81)先举《Little Brown Jug》的英文唱词，接着引述一首哀歌的毛利语唱词，再记旅游演出者 “took the words of Hoki, hoki tonu mai and sung them to the tune of ‘Little Brown Jug’.” 两组歌词共用的曲调在这里有明确名称。[第 95、131 行](https://github.com/JavaGT/wearetheuniversity.org/blob/6e29a64601f55f46d4cd71fe7ebcae61852b2741/source/archive/scoop/te-pati-maori/2006-10-12_self-determination-it-takes-two.md?plain=1#L95-L131)讨论歌词作为 taonga 的保护及改配问题。此例记录后来的旅游演出，原哀歌的唱法另属一事。

两份材料均核公开文字转录。纪念册转录未见开放许可；Scoop 转载页注明个人阅读与工作用途许可有别。这里只引述记载改配行为的短句，不收录唱词和曲谱。

## 传统乐句的重复与术语

George Grey，*Polynesian Mythology & Ancient Traditional History of the New Zealanders*，附录 “On the Native Songs of New Zealand”，[第 240 页，NOTATION 之前](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L131-L136)：“the singer did not always repeat the musical phrase with precisely the same modulation”。记录者说明音程难以精确辨认，所给曲调为近似记谱。[第 243 页](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L200-L206)列第一例 “THE WAIATA AROHA”，署 “Reduced by James Davies”。第 240 页谈的是所听曲调的记谱经历，未指明变化发生在第一例的哪个音节。此处核对的是 [Sacred Texts 公开转录题页](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey00.md?plain=1#L11-L17)标作 [1854] 的版本（1999 年扫描，2002 年 7 月修订）；仅用公版原文，未据图像占位符推读乐谱。

Maree Sheehan，[*Contemporary Popular Waiata Provide a Place of Belonging*](https://doi.org/10.20507/MAIJournal.2017.6.2.13)，*MAI Journal* 6(2)，2017，[期刊公开 PDF](https://www.journal.mai.ac.nz/sites/default/files/MAIJrnl_Powhiri_Sheehan.pdf)，第 210 页左栏将 waiata 用作总称，列举 waiata tangi、waiata aroha、waiata-ā-ringa 和 mōteatea 等；第 215 页右栏释 mōteatea 为传统吟唱等，释 rangi 为 “melody, tune”。第 212 页右栏《Tahi》的副歌反复属于当代流行歌曲分析。按公开正文作术语和体裁区分，未见另授转载许可。

## 分行与演唱停顿

Davies 在同一附录[第 241 页，第 169 至 175 行](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L169-L175)记述 “the singer seemed to stop indifferently now at one, now at another word”，随后说明分行沿用书面文本。该段是对所记歌曲的总述，未给谱例一指定停顿。

[WaiataBreaks](Syntax/Traditions/WaiataBreaks.lean) 另取给定音节分界，要求每个音节对应连续非空音组。`split_iff`、`break_iff` 将配音拆成停顿前后两段，包括空段边界。两节都在内部停顿，按吟诵音之差移调，前段与后段的音节数分别取两节中的最大值 L、R。`shared_iff` 给共用位置 k 的全部条件 `L ≤ k ∧ k + R ≤ N`，N 为音符数。`exists_iff`、`unique_iff` 分别对应 `L + R ≤ N` 和 `L + R = N`，唯一性只涉及位置。`different_stops` 的音高和分段均为合成例。见[蓝图](Blueprint/src/p4waiata.tex)。

## 音节、计量元音与音符

Forrest Panther 等，[*Morphological segmentations of Non-Māori Speaking New Zealanders match proficient speakers*](https://doi.org/10.1017/S1366728923000329)，*Bilingualism: Language and Cognition* 27（2024），1–15 页，第 13 页 §5 左栏第 3 段，文中明确提到 “a single syllable containing an optional consonant and a long vowel”。作者在 *Te Aka* 词典的双音拍（bimoraic）词中区分双音节、含双元音和含长元音的情形。一个长元音所在的音节可以占两个音拍。此处音拍（mora）为语音单位；该文研究词的切分，未规定音乐节拍或配音。第 1 页列 [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/) 许可。

以下判据分别以元音、音节和音符为单位：

| 对象 | 文献依据与模型条件 |
| --- | --- |
| 半行计量 | [McLean（1982）摘要](https://www.jstor.org/stable/30027844)中所选十五首以短元音计一、长元音计二，半行共八单位。[WaiataMetre](Syntax/Traditions/WaiataMetre.lean) 按元音长度求和。例如四长与八短均得八单位，元音数分别为四与八。八单位本身不规定音节数或音符数。按每个元音切出连续非空音组是另加的模型条件。 |
| 音节配音 | [Oral](Syntax/Traditions/Oral.lean) 的 `Syllable` 含文本、首音和后续音。`setting_iff` 忽略文字，要求按次序逐音节对应，每对音组长度相同且其中各音都移同一个 `t − s`。上面两份改配记录只说明采用旧曲，未给这两列分组。 |
| 整体旋律 | `waiata` 比较相对音列；`setting_flat` 从保留音节分组推出展平后同移。`setting_cuts_iff` 证明逐音节相对旋律相同，当且仅当展平相对音列和逐音节音符数列分别相同。`resegmented` 中 `[[0,1],[0]]` 与 `[[5],[6,5]]` 展平后相差五，但音符数列 `[2,1]` 和 `[1,2]` 不同。要检验具体分节变体，须逐段记录吟诵音、音列与音节边界。 |
