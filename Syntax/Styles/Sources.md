# 风格写作、媒体时间与同步的规则依据

## 模型条件与证据范围

本页来源对应 `Syntax.Styles`、`Syntax.StyleProfile`、`Syntax.Jazz` 与媒体时间模块。风格判定使用给定和弦表、有限节奏格、谱面时间、演奏时间、画面帧和阈值；风格属性、循环边界、同步偏移与评分均由模型参数明确指定。文献支持各风格和媒体实践的术语、教学例和观测资料；Lean 结论只覆盖所列短谱、标签和离散规则，不代表对完整流派语料、录音表现或叙事解释的统计结论。

核对一处配乐同步需要三个位置：原谱拍位、演奏时间和画面帧。先据[演奏变换](../../Math/README.md#演奏与信号)换算时间，再与[媒体时钟](MediaTime.lean)及[实播记录](../../Services/Media/README.md)比较。主题的叙事含义另查[解释与指涉](../README.md#风格与媒体)。

各模块检验给定谱例或分析标注。例中的音高、时长、阈值与组合由本库选取。下文逐项区分文献中的观察与 Lean 中选用的变体。`Core.Duration` 以四分音符为单位，整数半音坐标以 C−1 为 0。

| 输入 | 适用章节 | 额外条件 |
| --- | --- | --- |
| 和弦表与旋律 | [蓝调](#蓝调)、[爵士](#爵士)、[流行歌曲](#流行歌曲) | 固定段落范围和所选配音规则 |
| 起音格和增益曲线 | [摇滚与金属](#摇滚与金属)、[电子舞曲](#电子舞曲) | 区分乐器各自的周期和共同起点 |
| 画面与请求序列 | [电影配乐](#电影配乐)、[交互式音乐](#游戏与交互式音乐) | 分列帧率、播放偏移和切换阈值 |

## 话题与评价（50.2）

Agawu，[《Playing with Signs》第 2 章](https://doi.org/10.1515/9781400861835.26)讨论话题与指涉，第 3 章讨论开端、中段与结尾。[分析文献](../Analysis/Sources.md)列出 Monelle 的军乐话题与 [Semiotics.lean](../Analysis/Semiotics.lean) 的谱例。[Interpretation.lean](Interpretation.lean) 沿用上行分解三和弦、短短长节奏两条线索。`Reading` 分列话题、意义、修辞音型、所引声部、指涉、期待的下一音与叙事功能。后五项由分析者标注。开端预告、中段介入、结尾回忆、整段框定的对应是库内限定，排除了中段预告等用法。

`readings` 固定惯例和位置，要求话题线索出现、话题与意义的配对在惯例内、功能符合位置、解释获许可且未被排斥。许可和排斥可检查任意字段，排斥优先。`inclusion_iff`、`cues_mono`、`permission_mono`、`exclusion_anti` 及三个 `eq_iff` 定理比较解释集合。`Examples.contrast` 用 C–D–E 换成 C–E–G、新增引用许可、排斥上行音型分别见证严格变化。`total_preorder` 采用自然数评分，可并列。`Examples.plural` 固定偏好和情绪唤醒度上典礼均低于通知、行进的两组判断，给出其余比较方向互换的相容评价。判断、分值与上述推论均为库内构造。蓝图 `thm:media-readings`。

## 蓝调

- Hughes 与 Lavengood，[《Blues Harmony》](https://viva.pressbooks.pub/openmusictheory/chapter/blues-harmony/)，12-Bar Blues 节、例 1。`Blues.Twelve` 使用每小节一个属七和弦的三句原型。第二小节提前转 IV 和末小节用 V 回转可以分别启用。`unique_changes` 证明给定主音及和弦表后，两项选择唯一。末两小节 III–VI–II–V 等密集回转另有和声节奏。
- [《Blues Melodies and the Blues Scale》](https://viva.pressbooks.pub/openmusictheory/chapter/blues-melodies-and-the-blues-scale/)，Phrase and Lyric Structure 节及 [《A Comprehensive Approach to Teaching the Blues in the Music Classroom》](https://digitalrepository.unm.edu/cgi/viewcontent.cgi?article=1001&context=mus_etds) 对 Keil 的引述。歌词 AAB 可以伴随不同旋律。`AAB` 取前两次呼句音高、时值全同的变体，答句由另一声部在余下时间奏出。`Response` 分别检查呼句和答句的持续时间，允许中间留空。四小节 4/4 的窗口为 16 拍。
- Court B. Cutting，[《Microtonal Analysis of “Blue Notes” and the Blues Scale》](https://doi.org/10.18061/emr.v13i1-2.6316)。15 段早期蓝调录音的三个聚类中心为 319.1、582.8、1037.9 音分。`BlueInflection` 以 0.1 音分为单位，对主音取八度余数再比较，半径由调用者给定。`BlueDegree` 另取十二平均律记谱的降三级、降五级和降七级。两种判据可以给出不同结果。

## 爵士

- Eric O’Donnell，[《Master the Bebop Scale in Jazz Improvisation》](https://www.jazzadvice.com/lessons/mastering-the-bebop-scale-and-jazz-improvisation/)，The basic Bebop Scale 与 Getting started 两节。`Bebop.Beat` 以两个八分音符组成一拍，拍头为和弦音，后半拍用和弦音阶或半音趋近下一拍。G7 例从 G 经 F♯ 到 F，再向 Cmaj7 解决。`Rules` 参数化音阶、最大跳进和半音趋近许可。`Solo` 逐拍对齐和弦表，`Alternate` 要求落音相同且乐句不同。切分、跨拍延留以及故意偏离和声的独奏另需规则。
- Hamilton Pinheiro，[《Jazz bass method books versus actual performance: the case study of Charlie Haden》](https://ir.library.louisville.edu/cgi/viewcontent.cgi?article=4099&context=etd)，图 16 前关于强拍与连接音的比较。`Walking` 采用 4/4 每拍一个四分音符，第一拍可要求根音或放宽至转位，第三拍为和弦音，第四拍级进至下一和弦音。`walk_bound` 给出首音到下一小节首音的最大位移。文献另讨论第二至第四拍均用连接音的情形。
- Megan Lavengood，[《Substitutions》](https://viva.pressbooks.pub/openmusictheory/chapter/substitutions/)，Tritone Substitutions 节、例 4。`substitute_iff` 复用 `Jazz.tritone_substitution`，证明旋律的每个音都属于原属七和弦和替代属七和弦，当且仅当旋律只用三音与七音。此处取重配时要求旋律逐音属于和弦的严格版本，扩展音和经过音可放宽限制。

[ModernJazz.lean](ModernJazz.lean) 的史料取自 [WJD 固定版本](../../Services/Corpus/audit/world/README.md)，只解析音名、单个升降号以及 `-7`、`7`、`j7` 三种后缀。第 222 条独奏第 8–13 小节，每组两小节，依次在首小节第 1、3 拍与次小节第 1 拍标出三个和弦。`WJD.melid222` 核对全部九个位置与解码所得和弦，目标按 E♭、G、C♭ 上行。原始拼写保留在 `source`，和弦比较按十二音级进行。

`voiced` 在原配音规则上要求九音、升十一音或十三音中每个指定音都实际奏出。音阶和避免音仍由调用者给定。`reharmonize` 要求两套配音分别合规，并让旋律逐音属于两组和弦音及指定扩展音。`modalVamp` 的教学例固定 D 低音，用 Dorian 音级构成两组不同的纯四度叠置。以上配置为自拟短例，WJD 数据仅用于和弦标签检查。

## 流行歌曲

- Hughes 与 Lavengood，[《Verse-Chorus Form》](https://viva.pressbooks.pub/openmusictheory/chapter/verse-chorus-form/)。`Pop.Song` 依次读取两轮主歌、可选的共同预副歌、副歌，继以可选桥段和副歌再现。`VerseChorus` 选用主歌同曲异词、副歌同曲同词、桥段另换旋律的版本。`Hook` 在指定音符偏移处核对含时值的连续旋律片段，`hook_returns` 证明后两次副歌均保留此片段。歌词钩句、器乐音色标志和记忆程度可独立变化。预副歌的能量增长取同时发声层数递增这一种代理指标，音区、响度也可产生相似效果。
- 同作者，[《Four-Chord Schemas》](https://viva.pressbooks.pub/openmusictheory/chapter/4-chord-schemas/)。`Axis` 保留大、小三和弦属性，取 I–V–vi–IV 与 vi–IV–I–V 两种起点。`Loop` 规定每小节一个和弦。`Pattern.lean` 的 `Repeats` 统一表示至少两次完整重复，`repeated_length` 计算和弦、鼓组或吉他击弦的总数。

## 摇滚与金属

- Fender，[《Standard Tuning》](https://www.fender.com/articles/setup/standard-tuning-how-eadgbe-came-to-be)、[《How to Play Some Notes on Your Guitar》](https://www.fender.com/articles/techniques/how-top-play-notes-on-guitar)、[《What Is a Power Chord?》](https://www.fender.com/articles/chords/what-is-a-power-chord)。`Guitar` 从低到高为弦编号 0–5，空弦半音数加品号得实音。`Power` 选取原位根音与上方纯五度，可加根音八度。按弦跨度和最高品由乐器参数给定，空弦免计手指跨度。`fifth_shape` 和 `drop_shape` 分别证明空弦相差 5 与 7 半音时的指型。标准调弦最低两弦相差 5 半音，最低弦降全音至 D 后相差 7 半音。倒置五和弦与跨八度配置另有指型。
- [《Compound Meter and Time Signatures》](https://viva.pressbooks.pub/openmusictheory/chapter/compound-meters-and-time-signatures/)、[《Twentieth-Century Rhythmic Techniques》](https://viva.pressbooks.pub/openmusictheory/chapter/twentieth-century-rhythmic-techniques/) 及 Gregory R. McCandless，[《Metal as a Gradual Process》](https://mtosmt.org/issues/mto.13.19.2/mto.13.19.2.mccandless.html) 第 7 段起。`Rock.Stroke` 令每次击弦保持到组末，组长以八分音符计。`MeterChange` 从每拍三分的复拍子转到含二分与三分的非对称节拍，并要求小节总长变化。谱例为 3+3 接 2+2+3。`Riff` 同时检查指型、时值与反复，`riff_duration` 将反复次数换算成八分音符总数。跨固定鼓拍错位的 riff 还需区分底层节拍与吉他周期。

## 电子舞曲

- Ableton Learning Music，[《Backbeats》](https://learningmusic.ableton.com/make-beats/backbeats.html) 与 [《Single Ladies》](https://learningmusic.ableton.com/make-beats/single-ladies.html)。`Electronic.Drums` 用从 0 开始的 16 格表示一小节 4/4。`Floor` 要求底鼓每拍一次，军鼓或拍手在第二、四拍。踩镲节型单独指定，例中落于各拍后半。`Breakdown` 保留部分打击乐，抽去底鼓。
- [Smith，《Continuous Processes in Contemporary Electronic Dance Music》](https://mtosmt.org/issues/mto.21.27.2/mto.21.27.2.smith.html) 第 1.3、3.7 段及[例 19](https://mtosmt.org/issues/mto.21.27.2/smith_examples.pdf)。`Opening` 用每拍边界的低通截止频率检验单调上扫与最小变化量，频率单位为 Hz。`BreakDrop` 取 Break 后段上扫、Drop 首拍恢复底鼓的版本，`kick_returns` 证明两段起始小节的底鼓位置。高通扫频、仅低频声部恢复及反向 Drop 需要其他条件。

## 电影配乐

主题是否再次出现取决于旋律材料，出现时画面是否同步还取决于帧率和播放时钟。实播与独立标注分别见[视频核对](../../Services/Media/README.md)。

- 박은경，[《The Study on the Analysis of Film Score viewed at the Leitmotif》](https://doi.org/10.34303/mscol.2007..14.006)，摘要讨论《迷魂记》中与人物关联的主题片段反复与发展。`Film.Recurrence` 要求同一叙事指涉在较晚的画面上再现，逐音检查半音移调或倒影与时值等比伸缩。`contour` 证明前两音的有向音程保持或反向。模型采用完整主题变形，例中使用自拟的三音动机。原作中的片段式再现还需先划定相应片段。
- Lehne 与 Koelsch，[《Toward a general psychological model of tension and suspense》](https://doi.org/10.3389/fpsyg.2015.00079) 及 Lehne 等人[关于连续张力评分的研究](https://doi.org/10.1525/mp.2013.31.2.171)。`Arc` 将已标注的张力按每拍一个值采样，选择先不降、后不升且峰顶与双侧样本至少相差指定幅度的单峰模型。输入可以来自评分或配乐计划，多峰曲线需分段分析。
- Lee 与 Lee，[《Automatic Synchronization of Background Music and Motion in Computer Animation》](https://doi.org/10.1111/j.1467-8659.2005.00860.x)，摘要介绍音乐和运动特征点配对。`Sync` 采用固定帧率及恒定速度，从共同零点把乐谱刻度换算到最近整数帧，恰好半帧时向上取整。`PeakHit` 令张力峰所在的拍与画面事件对齐。`timing_bound` 证明同一刻度对应的两个合格帧号最多相差两倍容差。浮动速度或视频变速需另给时间映射。

### 多重时间与帧碰撞（50.3）

[Kramer 1988 §2.1 及多种运动速率的讨论](../Analysis/Sources.md#音乐时间)提供时间关系的背景。最近帧取整沿用上文 `Film.frameAt`，线性序、碰撞判据与叙事标注是[库内构造](MediaTime.lean)。`weak_order_iff` 用任意自然数编号的非降事件列检验时间映射的单调性。`strict_iff`、`loss_iff` 分别刻画整体严格保序和一对刻度的严格次序丢失。若速度与每拍格数之积为正，`cell_iff` 和 `frame_loss_iff` 用同一左闭右开取整区间刻画最近帧重合。`finite_collision` 对严格递增的刻度列施加帧数上界；`clip_iff` 和 `collision_iff` 比较单个事件经半开帧窗筛选后的记录。24 帧每秒、每分钟 120 拍、每拍 480 格时，第 19 格舍至帧 0，第 20 格取帧 1。帧窗 [1,2) 同时删去第 19、60 格。蓝图 `thm:media-quantization`。

`Scene` 把 `Screening.Appearance` 和 `Narrative.Reading` 组合，`Shown` 核对谱面所截片段、刻度、演奏秒数、同步帧和解释惯例。循环相位按正周期对谱面刻度取余。叙事回归要求较晚位置出现同一非空指涉且故事时点相同；主题回归允许任意半音移调或倒影与正时值缩放。`joint_iff` 在谱序和帧号均严格前进时还原上文 `Recurrence` 加同一故事时点。`Examples.screening` 和 `Examples.independent` 取每拍一格、每分钟 120 拍，三段分别始于第 0、4、8 拍，演奏时间为 0、2、4 秒，对应第 0、48、96 帧。四拍相位均为零。C–E–G 移高为 D–F♯–A，指涉从队伍变到使者，故事时点从 10 倒退至 2；第三段回到队伍和时点 10，C–D–E 的首音程不符合任一允许变形。蓝图 `thm:media-recurrence`。

### 浏览器实播

218 以 `ba02611` 的[六音谱](Media.lean)合成 11 秒的 VP8/Vorbis 片段，视频每秒 24 帧，音频采样率 48 kHz。Firefox 141 的 `requestVideoFrameCallback` 实际返回 249 次。按每个音对应色块首次出现的帧号核对时间，Web Audio 用 8,192 点 FFT 读取各音频谱峰值，表中列中位数。

| 原事件号 | 音名 | 预期帧 | 首见帧 | 偏差（帧） | 峰值（Hz） |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | C4 | 0 | 0 | 0 | 263.671875 |
| 1 | E4 | 12 | 12 | 0 | 328.125 |
| 2 | G4 | 24 | 25 | +1 | 392.578125 |
| 3 | D4 | 72 | 72 | 0 | 292.96875 |
| 4 | F♯4 | 120 | 121 | +1 | 369.140625 |
| 5 | A4 | 168 | 169 | +1 | 439.453125 |

主题变形从事件 3 开始，首见于第 72 帧。六次首见的平均绝对偏差为 0.5 帧。另按 `Game.hysteresis` 的每分钟 100 拍、下限 40 和上限 70，在段内第 2、3、2、4 拍依次发送 50、70、50、40。四次实测频峰为 128.90625、146.484375、146.484375、128.90625 Hz。第二次请求 50 时保留警戒段。分析节点之后静音，测量位置在浏览器内。原始日志 `run-ba02611.eBqqJDxQ/playback.json` 的 SHA-256 为 `7a03af89068697d75fd4e4b331354425684416f71fe941959499908bd593b61e`。

[外部钢琴演奏片段](../../Services/Media/README.md)按原片帧率单独回读，独立标注待收。[`displayed_order`](Media.lean#L95) 给出模型内的顺序关系。两次出现都满足 `Displayed` 时，秒数由变换后的刻度确定，帧号满足零容差同步。若时间变换单调，较早刻度对应的秒数和帧号均不大于较晚刻度的值。实播另测回调帧差和各窗频峰。

## 手势、同步与通道（50.4）

Mazzola 与 Andreatta，[《Diagrams, gestures and formulae in music》](https://doi.org/10.1080/17459730601137716)，*Journal of Mathematics and Music* 1(1)，2007，23–46，[开放稿](https://hal.science/hal-01161060v1/file/index.pdf)。摘要将手势的连续变化和多层组织列入拓扑研究。[Gesture.lean](Gesture.lean) 取单条有端点的连续路径，使用 [Mathlib.Path](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Topology/Path.lean) 的连接、反向和重参数化。提示、指挥、舞步、演奏四类动作共用这一模型。`joined_iff` 采用均分时间的连接，`reverse_join` 交换两段次序，`retime_range` 与 `retime_order` 分别对应轨迹与参数次序。`sync_iff` 允许任意非空演奏者集合，逐标记为每人给出以起音为中心的闭区间，公共时点取左端点上确界。蓝图 `thm:gesture-sync`。

三种通道记录的信息是库内假设。`recoverable_iff` 对任意观察映射复用 [Observation.unique_factor_iff](../../Math/Observation.lean)，只在实际输出范围上要求唯一读出。`rhythm_iff` 指定视觉为起音列加姿态列、触觉为减去基准拍的起音列、听觉为起音列加频率。此时任两拍的时距均可读出。`Example.threeBeatTiming` 取静止姿态、两秒时长和三个等距标记，`threeBeatInterval` 将频率固定为 440 Hz。这里检验给定记录所含的时间信息，通道采样和感知误差另需观测模型。蓝图 `thm:gesture-channels`。

`Example.duet` 让指挥与演奏者在两秒内沿单位区间的恒等路径移动。两人起拍时刻相差的绝对值至多为两倍共同容差时，各标记都有公共时点（`duet_sync`）。`absolute_lost` 将演奏者的整列起音推迟一秒，固定相对起音即可改变第一拍的绝对起音，听觉所附的频率函数可以任意选取。

## 游戏与交互式音乐

- Elizabeth Medina-Gray，[《Analyzing Modular Smoothness in Video Game Music》](https://doi.org/10.30535/mto.25.3.2)。文中研究游戏触发不同音乐模块时的衔接。`Game.OnGrid` 检查 `Core.Score` 每个声部的事件时值为正、总时值恰好占满给定小节。`Loop` 在谱面上再要求每声部尾音到首音的半音距离不超过阈值，排除边界休止。`loop_length` 证明两次循环后各声部仍然等长。音频采样点连续性、混响尾音和交叉淡化属于音频层。
- Gómez-Zamalloa 等，[《Towards a Reaper/FMOD Framework for Seamless Horizontal Re-Sequencing in Game Music》](https://doi.org/10.1109/cog67430.2026.11778626)，摘要区分横向片段重排与纵向分层。`Transition` 在同速片段之间检查首声部衔接和请求后的第一个小节边界，允许正好在边界提出请求。`next_unique` 证明符合条件的边界唯一。`Layering` 要求保持原声部次序与内容、同速同长，并追加至少一层。`Interactive` 取单阈值双状态控制，`threshold_crossed` 证明换段必然经过阈值。多状态及自由节拍转场可另定控制条件。

## 编配与同步的组合条件

组合判据使用上文的段落与声部规则，时点、旋律、控制曲线和阈值采用教学例中的具体选择。对照另一版本时，要分别替换这些参数。

- [Arrangements.lean](Arrangements.lean) 的 `Blues.Chorus` 把十二小节和弦表与三次 AAB 呼应联查。第一次呼句中要有蓝调音，三次应答在各自四小节窗口的第三小节开始，首音属于当时的属七和弦。反例将最后应答首音换为 C7 以外的 D，或将应答提前一拍。
- `Pop.Accompanied` 把旋律按每小节四拍分组，要求与和弦表等长、首音是相应三和弦成员。各组拼回完整段落后再查给定旋律片段。例取 I–V–vi–IV 两轮，弱拍允许和弦外音。
- `Rock.Displaced` 在统一的八分音符计时下，要求吉他重复音型跨过固定四拍鼓组的小节线，且两部同时结束。例中吉他按 3+3 重复四次，每小节首拍有底鼓、第二和第四拍有军鼓。改用 Drop D 调弦而保持原指型会破坏纯五度。`common_boundary` 证明总长被两周期的最小公倍数整除。
- `Electronic.Duck` 按小节内最近一次底鼓计算另一声部的增益百分数，击点降至下限，此后每格增加固定量，饱和值为 100。首击之前取 100。例取下限 40、恢复量 25，得到 40、65、90、100。此处只给离散控制量。
- [Media.lean](Media.lean) 的 `Film.Placed` 取原主题的连续真子段，在同一指涉下按 `Recurrence` 再现并对齐到指定刻度。例取中间两音，升全音且时值加倍，在每秒 24 帧、每分钟 120 拍下第 8 拍结束时到达第 96 帧。
- `Game.run` 从给定初态处理一列请求。控制量达到上阈值进入警戒，回到下阈值退出，两界之间保留状态。每次请求的拍号从当前片段起点计算，下一小节边界须为片段末尾。同状态查 `Loop`，变状态查 `Transition`。示例中同一个 50 在越过 70 前后选择不同片段。
