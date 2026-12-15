# Māori waiata 的音节边界与旋律比较（44.4）

本附录保存第四版 44.4 的 waiata 谱例和音节边界来源。依次核对 [Davies 两小节转写](Syntax/Traditions/WaiataDavies.lean)、[音节分界](Syntax/Traditions/WaiataBreaks.lean)与[节律](Syntax/Traditions/WaiataMetre.lean)；句末附加音节和体裁依据见[文本附录](PLAN4-Waiata-Text.md)。

[39–44 原著对照](PLAN4-Chapters39-44.md) · [第四版来源总表](PLAN4-Sources.md) · [旋法与传统](Syntax/README.md#历史记谱与各地传统)

Davies 所记《He Waiata Aroha》前两小节的歌词不同，逐音节的音高和时值分组相同。另有两份公开转录记载旧曲配新词的做法：Rangimarie 团体改编动作歌，旅游演出者用《Little Brown Jug》的曲调演唱毛利语歌词。后两例均未逐音标出各音节的起止位置。

| 欲比较的内容 | 所需记录 |
| --- | --- |
| 旧曲是否配过新词 | 有署名或出处的[演唱与改编记录](#换词演唱的记录) |
| 两节是否逐音节同移 | [每个音节的起止位置](#第一例的逐音配词)、音高与时值 |
| 换词后停顿是否相合 | [分行与实唱停顿](#分行与演唱停顿)、计量元音和音节边界 |

## 第一例的逐音配词

George Grey，*Polynesian Mythology, and Ancient Traditional History of the New Zealand Race*，London: John Murray，1855 年版，附录署期 1854 年 9 月。印刷页 329–330，No. I “HE WAIATA AROHA: OR, THE BRIDE’S COMPLAINT”，署 “Reduced by James Davies”。题下的 Page 30 指脚注所列 Grey 编毛利歌曲集。两份馆藏扫描可对读：[多伦多大学，第 371 张](https://raw.githubusercontent.com/templeoflum/mythic-library/a4f099de1049f18d1547bd206d2ea4ff809e7aa5/texts/polynesian/polynesian-mythology-grey/downloads/polynesianmythol00greyuoft_Sir-George-Grey.pdf#page=371)、[印度数字图书馆，第 370 张](https://raw.githubusercontent.com/templeoflum/mythic-library/a4f099de1049f18d1547bd206d2ea4ff809e7aa5/texts/polynesian/polynesian-mythology-grey/downloads/in.ernet.dli.2015.219427_Sir-George-Grey.pdf#page=370)。下表按第 329 页首行谱下音节和末两音弧线分组。每四分音符计四格。

| 小节 | 歌词 | 音节对应的音高组 | 时值组 |
| --- | --- | --- | --- |
| 1 | Te-ra-te | E4、E4、(E4 F4) | 4、4、(6 2) |
| 2 | pu-ko-hu | E4、E4、(E4 F4) | 4、4、(6 2) |

[Standard Ebooks 重排 MusicXML 第 60–191 行](https://github.com/standardebooks/george-grey_polynesian-mythology/blob/14b2f52dbb2b3e6e33977fe46dbe39e145604c7d/images/illustration-15.musicxml#L60-L191)可核拍号、音高、时值及弧线。第 86 行 `words` 整行保存歌词，音节对位依据原版页影。例子限同一曲内的两小节。两节完整唱词的实际分配仍须另核；后续谱面含微分音，整数半音编码只用于所取两小节。

[WaiataDavies](Syntax/Traditions/WaiataDavies.lean) 的 `Line` 假定每个音都有一个正整数时值，按音节逐组对齐。`score_iff` 对任意两列和参照音 s、t 证明：忽略歌词后，逐音节的相对音高和时值均相同，恰须展平音列相差 t−s、展平时值列相同、音节的音符数列相同。`opening` 以 E4 为零核对上表。`cut_matters` 和 `duration_matters` 为合成反例：前者将第二小节改配成一、二、一音，后者将末两音均改为四分音符，仍保持各音节总时值。见[蓝图](Blueprint/src/p4waiata.tex)。

## 换词演唱的记录

1. *Te Unga Waka: Huri Tau 25, Silver Jubilee 5th March 1966 to 1991*，第 17 页 “RANGIMARIE”。[纪念册题页和序言](https://github.com/vpumarvellite/vpumarvellite.github.io/blob/adef449c71e8d15ed1f33689f6583d662e1e1067/waka.txt#L1-L29)说明作者亲历所记事件，序言署 Pa Ryan；[第 17 页转录，第 1023 至 1053 行](https://github.com/vpumarvellite/vpumarvellite.github.io/blob/adef449c71e8d15ed1f33689f6583d662e1e1067/waka.txt#L1023-L1053)未单独署名。段首先交代团体继续排练 waiata 和 haka，随后记述 Johnny Tapiata 和 Miria 的创作：“they had put new words to old tunes and re-shaped them into beautiful action-songs.” 原文同时说到沿用旧曲和改编，适用范围为这批动作歌。引文按 `waka.txt` 的分页转录，合并行末换行；同站网页改写了该句。

2. Pita Sharples，[*Self-determination: It Takes Two*](https://www.scoop.co.nz/stories/PA0610/S00222/self-determination-it-takes-two.htm)，惠灵顿，2006 年 10 月 12 日，The Maori Party 发布的讲稿。[转录第 69 至 81 行](https://github.com/JavaGT/wearetheuniversity.org/blob/6e29a64601f55f46d4cd71fe7ebcae61852b2741/source/archive/scoop/te-pati-maori/2006-10-12_self-determination-it-takes-two.md?plain=1#L69-L81)先举《Little Brown Jug》的英文唱词，接着引述一首哀歌的毛利语唱词，再记旅游演出者 “took the words of Hoki, hoki tonu mai and sung them to the tune of ‘Little Brown Jug’.” 两组歌词共用的曲调在这里有明确名称。[第 95、131 行](https://github.com/JavaGT/wearetheuniversity.org/blob/6e29a64601f55f46d4cd71fe7ebcae61852b2741/source/archive/scoop/te-pati-maori/2006-10-12_self-determination-it-takes-two.md?plain=1#L95-L131)讨论歌词作为 taonga 的保护及改配问题。此例记录后来的旅游演出，原哀歌的唱法另属一事。

两份材料均核公开文字转录。纪念册转录未见开放许可；Scoop 转载页注明个人阅读与工作用途许可有别。这里只引述记载改配行为的短句，不收录唱词和曲谱。

## 传统乐句的重复与术语

George Grey，*Polynesian Mythology & Ancient Traditional History of the New Zealanders*，附录 “On the Native Songs of New Zealand”，[第 240 页，NOTATION 之前](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L131-L136)：“the singer did not always repeat the musical phrase with precisely the same modulation”。记录者说明音程难以精确辨认，所给曲调为近似记谱。[第 243 页](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L200-L206)列第一例 “THE WAIATA AROHA”，署 “Reduced by James Davies”。第 240 页谈的是所听曲调的记谱经历，未指明变化发生在第一例的哪个音节。此处核对的是 [Sacred Texts 公开转录题页](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey00.md?plain=1#L11-L17)标作 [1854] 的版本（1999 年扫描，2002 年 7 月修订）；仅用公版原文，未据图像占位符推读乐谱。

Maree Sheehan，[*Contemporary Popular Waiata Provide a Place of Belonging*](https://doi.org/10.20507/MAIJournal.2017.6.2.13)，*MAI Journal* 6(2)，2017，[期刊公开 PDF](https://www.journal.mai.ac.nz/sites/default/files/MAIJrnl_Powhiri_Sheehan.pdf)，第 210 页左栏将 waiata 用作总称，列举 waiata tangi、waiata aroha、waiata-ā-ringa 和 mōteatea 等；第 215 页右栏释 mōteatea 为传统吟唱等，释 rangi 为 “melody, tune”。第 212 页右栏《Tahi》的副歌反复属于当代流行歌曲分析。按公开正文作术语和体裁区分，未见另授转载许可。

## 分行与演唱停顿

1855 年版第 326–327 页的记谱说明与下面转录的第 240–241 页对应。第 327 页明言 “I have, however, followed in my divisions those given in the book”。第一例在两本中分别占第 329–330 页和第 243–244 页。

Davies 在同一附录[第 241 页，第 169 至 175 行](https://github.com/jonnyg23/mahabrain/blob/b00aa504cf9a7fb368a040b97ebe9cafca950489/sacred_obsidian_vault/pac/grey/grey26.md?plain=1#L169-L175)记述 “the singer seemed to stop indifferently now at one, now at another word”，随后说明分行沿用书面文本。该段是对所记歌曲的总述，未给谱例一指定停顿。

[WaiataBreaks](Syntax/Traditions/WaiataBreaks.lean) 另取给定音节分界，要求每个音节对应连续非空音组。`split_iff`、`break_iff` 将配音拆成停顿前后两段，包括空段边界。两节都在内部停顿，按吟诵音之差移调，前段与后段的音节数分别取两节中的最大值 L、R。`shared_iff` 给共用位置 k 的全部条件 `L ≤ k ∧ k + R ≤ N`，N 为音符数。`exists_iff`、`unique_iff` 分别对应 `L + R ≤ N` 和 `L + R = N`，唯一性只涉及位置。`different_stops` 的音高和分段均为合成例。见[蓝图](Blueprint/src/p4waiata.tex)。

## 音节、计量元音与音符

Forrest Panther 等，[*Morphological segmentations of Non-Māori Speaking New Zealanders match proficient speakers*](https://doi.org/10.1017/S1366728923000329)，*Bilingualism: Language and Cognition* 27（2024），1–15 页，第 13 页 §5 左栏第 3 段，文中明确提到 “a single syllable containing an optional consonant and a long vowel”。作者在 *Te Aka* 词典的双音拍（bimoraic）词中区分双音节、含双元音和含长元音的情形。一个长元音所在的音节可以占两个音拍。此处音拍（mora）为语音单位；该文研究词的切分，未规定音乐节拍或配音。第 1 页列 [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/) 许可。

比较旋律时需要同时记录逐音高低关系和音节边界，才能区分同一音列的不同配词。增加句末音节时，见[词典条文与可行条件](PLAN4-Waiata-Text.md)。若保留音节边界、只在音节内插入折返音，可另查[阶段 54 的辅助音模型](Syntax/Traditions/OralOrnaments.lean)：`insertion_iff` 要求辅助音距吟诵音一格，音节总长至少三格。这一条件取自库内的离散装饰模型。

| 对象 | 文献依据与模型条件 |
| --- | --- |
| 半行计量 | [McLean（1982）摘要](https://www.jstor.org/stable/30027844)中所选十五首以短元音计一、长元音计二，半行共八单位。[WaiataMetre](Syntax/Traditions/WaiataMetre.lean) 按元音长度求和。例如四长与八短均得八单位，元音数分别为四与八。八单位本身不规定音节数或音符数。按每个元音切出连续非空音组是另加的模型条件。 |
| 音节配音 | [Oral](Syntax/Traditions/Oral.lean) 的 `Syllable` 含文本、首音和后续音。`setting_iff` 忽略文字，要求按次序逐音节对应，每对音组长度相同且其中各音都移同一个 `t − s`。上面两份改配记录只说明采用旧曲，未给这两列分组。 |
| 整体旋律 | `waiata` 比较相对音列；`setting_flat` 从保留音节分组推出展平后同移。`setting_cuts_iff` 证明逐音节相对旋律相同，当且仅当展平相对音列和逐音节音符数列分别相同。`resegmented` 中 `[[0,1],[0]]` 与 `[[5],[6,5]]` 展平后相差五，但音符数列 `[2,1]` 和 `[1,2]` 不同。要检验具体分节变体，须逐段记录吟诵音、音列与音节边界。 |
