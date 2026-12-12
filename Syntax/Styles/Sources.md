# 现代风格与媒体音乐的形式判据

各模块检验给定谱例或分析标注。例中的音高、时长、阈值与组合由本库选取。下文逐项区分文献中的观察与 Lean 中选用的变体。`Core.Duration` 以四分音符为单位，整数半音坐标以 C−1 为 0。

## 蓝调

- Hughes 与 Lavengood，[《Blues Harmony》](https://viva.pressbooks.pub/openmusictheory/chapter/blues-harmony/)，12-Bar Blues 节、例 1。`Blues.Twelve` 使用每小节一个属七和弦的三句原型。第二小节提前转 IV 和末小节用 V 回转可以分别启用。`unique_changes` 证明给定主音及和弦表后，两项选择唯一。末两小节 III–VI–II–V 等密集回转另有和声节奏。
- [《Blues Melodies and the Blues Scale》](https://viva.pressbooks.pub/openmusictheory/chapter/blues-melodies-and-the-blues-scale/)，Phrase and Lyric Structure 节及 [《A Comprehensive Approach to Teaching the Blues in the Music Classroom》](https://digitalrepository.unm.edu/cgi/viewcontent.cgi?article=1001&context=mus_etds) 对 Keil 的引述。歌词 AAB 可以伴随不同旋律。`AAB` 取前两次呼句音高、时值全同的变体，答句由另一声部在余下时间奏出。`Response` 分别检查呼句和答句的持续时间，允许中间留空。四小节 4/4 的窗口为 16 拍。
- Court B. Cutting，[《Microtonal Analysis of “Blue Notes” and the Blues Scale》](https://doi.org/10.18061/emr.v13i1-2.6316)。15 段早期蓝调录音的三个聚类中心为 319.1、582.8、1037.9 音分。`BlueInflection` 以 0.1 音分为单位，对主音取八度余数再比较，半径由调用者给定。`BlueDegree` 另取十二平均律记谱的降三级、降五级和降七级。两种判据可以给出不同结果。

## 爵士

- Eric O’Donnell，[《Master the Bebop Scale in Jazz Improvisation》](https://www.jazzadvice.com/lessons/mastering-the-bebop-scale-and-jazz-improvisation/)，The basic Bebop Scale 与 Getting started 两节。`Bebop.Beat` 以两个八分音符组成一拍，拍头为和弦音，后半拍用和弦音阶或半音趋近下一拍。G7 例从 G 经 F♯ 到 F，再向 Cmaj7 解决。`Rules` 参数化音阶、最大跳进和半音趋近许可。`Solo` 逐拍对齐和弦表，`Alternate` 要求落音相同且乐句不同。切分、跨拍延留以及故意偏离和声的独奏另需规则。
- Hamilton Pinheiro，[《Jazz bass method books versus actual performance: the case study of Charlie Haden》](https://ir.library.louisville.edu/cgi/viewcontent.cgi?article=4099&context=etd)，图 16 前关于强拍与连接音的比较。`Walking` 采用 4/4 每拍一个四分音符，第一拍可要求根音或放宽至转位，第三拍为和弦音，第四拍级进至下一和弦音。`walk_bound` 给出首音到下一小节首音的最大位移。文献另讨论第二至第四拍均用连接音的情形。
- Megan Lavengood，[《Substitutions》](https://viva.pressbooks.pub/openmusictheory/chapter/substitutions/)，Tritone Substitutions 节、例 4。`substitute_iff` 复用 `Jazz.tritone_substitution`，证明旋律的每个音都属于原属七和弦和替代属七和弦，当且仅当旋律只用三音与七音。此处取重配时要求旋律逐音属于和弦的严格版本，扩展音和经过音可放宽限制。
