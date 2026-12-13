# 模型、来源与适用范围

## 曲式中的旋法与节奏

[Performance.lean](Performance.lean) 结合下列各节和[世界乐理数据表](../../Math/Global/Sources.md)。这些练习的组合条件及短句由本库给定，实测音分与文献音级仍各用原来的表。

- 印度例用 Bhimpalasi 的有向骨架，结尾乐句按一音一格实奏三次，空格保留为 `none`。五音句加两次一格的间隔，在十六拍循环起点开始时，末音落在下一首拍。
- 阿拉伯例把 `Sayr.route24` 的四段路径与逐音音阶、每段时长、实际相接的枢纽音和末音联合核对。波斯例在 Čahārgāh 的 `path` 之外核对分段时值与收束起点。土耳其例每段各配一个 Sofyan，第三音取第 17 格，保留与 `Maqam.rast53` 第 16 格的差异。
- 西非应答练习在半周期延迟外另指定答句的整句移调。古巴例取 A–B–A 三个双小节段，每段都有同向的 clave。两例的移调和段落结构均为分析参数。甘美兰练习核对两声部互锁和指定落点的实测音分，示例取 M0404 的 228 和 728 音分。

`Interlock.measured_offsets` 将 DaMuSc M0404、M0408 从起点累计的音分分别减去 240、171 音分的整数步长参照。第二项为近似格距。`Clave.changed_attacks` 分别列出两个方向删去和加入的击点。只取资料表数值与上述节奏型，所有演奏时间戳、转写者与录音版本均待独立材料。

## 节奏输入

`Pulse.fits` 读取 `Core.Voice` 里的音符与休止，按四分音符为一单位累计有理数时值。调用者给定一格的时值，循环起点为第 0 格。判定要求每个事件时值为正、声部总长恰好覆盖一个周期、全部发音起点与指定格点逐一相等。音高、力度和发音后的延音比例不参与这一项判定。谱例使用人工编写的短句。

## 波斯 Čahārgāh

- Jean During 的 [DASTGĀH](https://www.iranicaonline.org/articles/dastgah/) 与 [FORŪD](https://www.iranicaonline.org/articles/forud/) 分别说明主调式、曲调单元的次序和回到起始调式的收束。`Persian.follows` 接受指定的 `Radif` 片段和已分句的音符。`path` 检查三段及其后的独立收束。练习里的 `forud` 要求至少两个音，音高严格下行至原主音。
- Bruno Nettl 的 [ČAHĀRGĀH](https://www.iranicaonline.org/articles/cahargah/) 记述第二、第六级各降四分之一音的音阶，开头动机为 6、5、6、5、6、5、6、1、6、1。文章还记述了 1960 至 1970 年代录音中常见的 Darāmad、Zābol 顺序和后续变化。此处取包含 Moḵālef 的一条短路径。`hasOpening` 在任意位置匹配连续的十个音级，忽略八度。
- [波斯文《چهارگاه》条目关于各曲调中心的概述](https://fa.wikipedia.org/wiki/چهارگاه) 列出 Zābol 的第三级和 Moḵālef 的第六级。`Modal.focus` 用目标音在指定音区的累计时值严格大于每一个其他音来近似中心音。`Modal.Note` 记录带八度的整数格位和 `Core.Duration`，`Persian` 每八度 24 格，中心相对主音为 8 和 17。全程限制在一个理论音阶，覆盖静态音准练习，省略变音转调、装饰变奏和未分句的录音分析。

## 土耳其 Rast 与 Sofyan

- İsmail Hakkı Özkan 的 [RAST](https://islamansiklopedisi.org.tr/rast) 说明 Rast 的上行倾向、在 Nevâ 上的半终止及下降时改用 Acem 的变体。[Modeling and Measuring of the Oriental Musical Scale](https://www.chrysalis-foundation.org/wp-content/uploads/s17.pdf) 列出理论音程与实测差异。[World Scales Atlas 的 Rast 条目](https://worldscalesatlas.com/scales/makam-rast/) 列出 Rast 与 Bûselik 四音列的格距。
- `Turkish.seyir` 采用每八度 53 格的近似。Rast 五音列步长为 9、8、5、9，Nevâ 上方四音列为 9、8、5，下行可换为 9、4、9。这里的第三级为 17 格，库中 `Musiclib.Global.Maqam.rast53` 的第三级为 16 格。谱例限于两段严格上行和一段严格下行，要求显出第三级、第七级和位于第 31 格的分句接点，省略实际旋律的折返及音准浮动。
- Özkan 的 [SOFYAN](https://islamansiklopedisi.org.tr/sofyan) 给出四拍三击和力度次序。[Türk Mûsıkîsi Usûlleri](https://turkmuzigiusulleri.com/usul/sofyan.html) 给出 4/4 的 Düm、Tek、Kâ 基本型，依次占 2、1、1 拍。`DrumKeys` 让调用者指定三个区分击法的记谱键。`accompanied` 比较整周期的击法、时值和旋律总长，允许旋律自由细分。省略加花击法和力度曲线。

## 中亚器乐段与中非声部

[Arabov，2024，第 201–203 页](https://doi.org/10.5281/zenodo.12609991) 分 Mushkilot 和 Nasr。Tasnif 开始器乐部，传统 Iroq 缺 Gardun；作者另有补入版本。按 2/4 小节计，Muxammas 与 Saqil 的 do(y)ra usul 分别为 16、24 小节。一次或多次 xona 后回 bozguy，所列两种曲式中二者等长。此处为器乐段内部的回返，另见 [套曲层次](../../PLAN4-Sources.md#传统音乐的文献和模型)。

[Fürniss 2006，第 177–182 页，图 5.3–5.6](https://doi.org/10.1093/acprof:oso/9780195177893.003.0006) 采用相对 D、E、G、A、C 五音和十二拍。主声部 mòtángòlè 首词定第 1 拍，低声部 ngúé wà lémbò 的记谱周期由主声部第 6 拍起。按图示拍号相减得偏移 5；低声部变体 a 的发声段为第 7–12 拍。主声部七个变体的第 12 拍都休止。下列西非应答模型另有独立来源。

## 西非合奏与应答

- [Cross-cultural studies of musical pitch and time](https://doi.org/10.1250/ast.25.433) 讨论三个埃维群体和约鲁巴音乐中的 `2212221` 时间线型。`WestAfrica.bell` 从该排列的第一击开始计数，十二格内的击奏落在 0、2、4、5、7、9、11。`bell_phase` 证明其与库中七击欧几里得节奏相差一个格点。
- [Comparing Timeline Rhythms in Pygmy and Bushmen Music](https://doi.org/10.18061/emr.v12i3-4.5823) 讨论三对二交叉节奏、舞步与鼓的不同分工及标准时间线型。`ensemble` 将两个六格的三对二单元与十二格钟型叠置。每三格一次主拍，每两格一次交叉拍。这是对齐三层脉冲的练习，省略演奏中的微时差和音色变化。
- [Music of the Tabom: An Emblem of Identity](https://doi.org/10.3390/h8020095) 描述加纳塔博姆人的 Agbe 领唱与合唱。`echo` 选用等长、节奏模仿的应答练习，要求非空领唱起点全在前六格，合唱逐个延后六格。半周期延迟是练习约束，允许尾音延续。应答和钟型分别判定，来源涉及不同音乐群体。

`WestAfrica.joint_bell` 将每个候选钟击分别与两层等距脉冲接到 [30.1](../../Math/Meter/LayerFamily.lean)。`joint_bell_iff` 取整数相位，`bell_phases` 和 `shifted_bell` 比较原位与移动主拍、交叉拍。`Ensembles.unique_answer` 用允许延迟的任意子集检验同一领句能否唯一反推出延迟。`swap_delay` 检查反向应答，`joint_phase` 同时比较两个声部。此处观察的是一周期内的击点集合，不保留时值、音高和同格重数。

## 巴厘与爪哇（44.1）

[Capung Gantung 图 6](https://doi.org/10.21977/d96110016) 的 polos、sangsi 提供分声背景。[Gamelan](../../Math/Global/Gamelan.lean) 的逐格互斥、允许休止和掩码计数为库内条件。Ellis（1885）经 DaMuSc 转录的 M0404 与 M0408 仅用于音分表。[Heins 第 114 页注 22](https://doi.org/10.2307/3350625) 记每个 gong 分四个 kenong。

`Ensembles.keys` 采用一基键号，lima、nem 同取 {1,2,3,5,6}，barang 取 {2,3,5,6,7}。这是可奏键的库内选择，未编码旋律走向、终止和各键功能。`sounding_iff` 对任意严格递增七键表成立，M0408 的第一与第七键用于区分。`gong` 对四段任意自然数长度成立；`gong_boundary` 按统一正整数细分比较骨干边界与细分格，排除段内新格。

## 声部和相位（44.2）

- `aka_entry` 以上述 Fürniss 低声部变体 a 为例，从零开始计拍。低声部当地的格位 1 至 6 加五格得到主声部坐标的 6 至 11；逆向须加七格。`aka` 对任意两音域检验只靠音高能否认出声部，音域不交是判据，未对原曲预设此条件。
- `Kinit` 的 tizita、bati、ambassel、anchiHoye 各由输入给定五个互异整数音高。`kinit_shift` 和 `kinit_exchange` 比较同移与交换声部，未指定以十二平均律或某次实测为准。四种调式的具体版本与音表待核。
- `shumba` 取六格双手练习 {0,1,3,4} 与 {0,2,4}；另以 {0,3} 和 {1,4} 比较交换前后的延迟。这两组均为库内构造，曲名所指演奏版本与双手原谱待核。

## 呼吸与分节（44.4）

[Inuit Vocal Games](https://thecanadianencyclopedia.ca/en/article/inuit-vocal-games-emc) 的半拍模仿和吸气、呼气交替给出两种观察。[Oral](Oral.lean) 的 `duet` 另要求两人同序号方向相同，各自交替，经过 n 次回到初态。布尔值只记方向，零次允许，延迟单位是半拍。三次后方向相反；四次后同向。

[Te Ara，1966，Māori music 第 4 页](https://teara.govt.nz/en/1966/maori-music/page-4) 描述吟诵音与辅助音。`Syllable` 为每个音节保留歌词、首音和任意多个后续音。`setting` 允许换词，固定音节序号与每个音节内的音高位置，减去各节吟诵音后比较。严格逐音节移调与切分例为库内条件。`resegmented` 说明只观察全部音高会丢失配词边界。

## 四种分组比较（44.5）

- [Phaksuchon 与 Rungrueang，§4.2 第 67 页](https://doi.org/10.1163/26659077-02002003) 的 Yodaya 第二张 Plengching / Plengcha 伴奏表。四栏各解释为四个等长位置，忽略击音大小写。Chau Loung Pat 取 4、7、12、15，Sa Khun 取 1、3、6、9、11、14。`Oral.yodaya` 比较按一栏与两栏平移。
- [Goldsworthy 2008，公开摘要](https://openalex.org/W2285233461) 将库克群岛的 ʽimene tuki 描述为有节奏性喉音的多声赞美诗。`tuki` 比较新增节奏层前后合并的起音集，`hidden` 用合成谱区分起音集相同与声部标签相同。取同一周期和只观察起音属库内约定。
- [Turpin 与 Laughren 2013，§1](https://doi.org/10.1080/07268602.2013.857569) 中 Warlpiri yawulyu 的每个音节对应一个节奏音，韵律短语边界落在节奏单元边界。`yawulyu` 以序号配对。`added_edges` 比较要求音步边界也对齐的附加规则；`feet` 的六音和边界序号为库内例。
- [Hofmann 1997，第 262 页](https://doi.org/10.2307/40240274) 述 honor beats 可标记多轮交接。[Goertzen 2001，第 74 页例 1](https://doi.org/10.2307/852634) 讨论重音位置、加速与偏离鼓拍的起音。`honor` 在等长轮次上比较按轮次分组与按全部重音分组；`extra_mark` 的四格两重音为库内例。

## 古巴 clave

- Godfried Toussaint 的 [The Rhythm that Conquered the World](https://cgm.cs.mcgill.ca/~godfried/publications/Percussive-Notes-Web.pdf) 给出 son 的起点 0、3、6、10、12。[Clave Rhythm](https://makeaudio.app/clave-rhythm) 将 rumba 的第三击从第四拍移至第四拍后半拍。[关于古巴 timba 的研究](https://doi.org/10.1017/S1478572220000614) 讨论把五击记作两个 4/4 小节时的两种方向。
- `Clave.plays` 每格取八分音符，`son` 与 `rumba` 从三击小节开始，`swapBars` 将整小节顺序交换得到二击在先的方向。这里选定等分的二拍细分版本，省略三连音格的变体。

## 巴西与阿根廷伴奏

`Accompaniment` 每格取十六分音符，巴西谱例为两个 2/4 小节，探戈谱例为一个 4/4 小节。吉他与钢琴练习用 `Core.Score` 的独立声部表示和弦，至少两个上声部同节奏发音。低音与各上声部按音区从低到高输入，全程音域互不交叠。和弦音选择留给调用者。

- [Performing Rhythms of the Brazilian Bateria](https://doi.org/10.1177/1048371319867426) 描述 Samba 的 surdo de primeira 主击第二拍，较高的 surdo de segunda 应答。`samba` 选用两鼓交替的练习，低鼓固定在 4、12，高鼓在 0、8，省略第三面鼓和学校间的加花差异。桑巴在巴西的社会史背景见 [Samba: da margem social a identidade nacional](https://doi.org/10.5212/rif.v.21.i46.0005)。
- Demaine 等的 [The distance geometry of music](https://doi.org/10.1016/j.comgeo.2008.04.005)（*Computational Geometry*，[开放稿](https://arxiv.org/abs/0705.4085)）列出 Bossa Nova 循环间隔 `33334`，从第三击开始得到 `33433`。[Gigging on the World Stage](https://doi.org/10.1590/S0102-8529.2016380200001) 描述拇指弹低音、其他手指弹切分节奏的分工。`bossaNova` 选用每拍低音和 0、3、6、10、13 的和弦起点，限于这一种固定伴奏练习。
- Adam Tully 的 [Intro to Accompaniment – Rhythm](https://www.adamtully.com/single-post/2017/04/27/intro-to-accompaniment-rhythm) 介绍探戈伴奏的 marcato 与 síncopa。[关于 Pugliese 等人风格改编的研究](https://revistas.ucundinamarca.edu.co/index.php/arteycreacion/article/download/462/452) 讨论 marcato en cuatro 及突出第一、三拍的 yumba 变体。`tangoMarcato` 取基本四拍的齐奏练习，低音与和弦均在 0、4、8、12 起音，省略力度变化、拖拍及切分变体。
