# 世界乐理示例的数据选择

## 律名、宫调名与律高

`Chinese.jingfangName` 按《後漢書》卷九十一《律曆上》的相生顺序列六十律，采用简体字。索引 0 对应黄钟，11 对应中吕，12 对应执始。`jingfang` 用每次折回一个八度内的五度连生法求频率比。`jingfang_distinct` 证明这 60 个比值各不相同。

`yanYueName` 依《新唐書》卷二十二《禮樂十二》列七宮、七商、七角、七羽。`name_tables_nodup` 分别验证两张表内的名字没有重复。这里的组内列次不指定绝对音高。十二律与五声、七声组合的 60 和 84 个位置是另一项计数。

[Lu.lean](Lu.lean) 的 `root_octave` 以正实十二次方根表示等分半音。`zhu25` 取十进制数 1.059463094359295264561825，`zhu25_bound` 证明它在精确值下方且差小于十的负二十四次方；`truncation`、`historical_gap` 和 `cent_drift` 分别给出幂差界、十二步误差区间和音分漂移。该数与《律吕精义》具体版本、原书位数和页码的对应待核。

本库以宫为零，五声取 0、2、4、7、9，清乐增 5、11，雅乐增 6、11，燕乐增 5、10。`change_mode`、`shift_roles`、`tables` 比较固定表内的主音、音集和职能；表名的不同历史用法待分版本核对。`counts`、`orbit_iff`、`representatives` 计算具名位置和忘去绝对宫位的轨道。燕乐名表另用 `anchored` 和 `name_ambiguity` 比较给定绝对参照和仅给相对差的两种假设。`distinguish` 把骨干音、终止音和偏音许可作为输入，`shared_evidence` 给出共同许可例。这些判据是库内推论。

## 印度音级与走向

`Indian.ratio` 采用 Komaragiri（2010）[论文第 8 页](http://www.madhumohan.com/Articles/Music%20Academy%202010%20Paper.pdf) 的 Modern Values 一列。用低音 1 代替上方八度 2，第 13 个位置为 64/45。`Raga.frequency` 另外保留八度 2。

[Bhimpalasi](https://ragajunglism.org/ragas/bhimpalasi/) 示例将上行简化为 Sa g ma Pa n Sa，下行为 Sa n Dha Pa ma g Re Sa。ma 为主音，Sa 为次主音，检验的特征片段是 gmPnDP，其中 n→D 是转折。上行跳过 Re、Dha。音高表中的格点选取只为演示有向规则，未模拟滑音、语境音准和更多乐汇。

## 阿拉伯四音列与甘美兰音分

`Maqam.steps` 的 53 等分版本按 [Alsiadi 升序](https://www.microtonaltheory.com/microtonal-ethnography/arabic-maqamat-in-53-edo-per-alsiadi) 近似，Rast 用 9、7、6，Bayati 用 6、7、9，Hijaz 用 5、13、4。五音 Rast 追加 9。24 等分版本独立计算。

`Gamelan.measured_steps` 对照 DaMuSc 的 `Data/measured_scales.csv`，提交 `9a4589b99d229691fbefd99b4174e39814789a16`。两行均源于 A. J. Ellis 的 *On the Musical Scales of Various Nations*（1885）。M0404 的相邻音分为 228、256、244、232、240，M0408 为 137、309、129、112、133、278、102。各自相加为 1200 音分。`tone` 可以配上另选的拉伸频谱，表中没有给出该乐器的拉伸指数。
