# 跨理论谱例的比较条件

## 四声部的配对与许可（51.3）

[Motion.lean](Motion.lean) 的 `compatible_iff` 和 `exists_compatible` 对每一对带拼写四声部配置作如下比较，蓝图 `thm:p4cross-four`。两列均取单位时值；第 0 和 3 部组成种类对位输入，第 0、1、2 部按此顺序组成三和弦。四个部号固定，第二列共用同一个置换。此处抽取两个重叠的声部集合，未给第四部追加和弦成员条件。

- [书写音程](../../Core/Pitch.lean) 用字母位移与半音位移。`liftable_iff` 按声部给出十二音级加法群的平移，严格拼写由两端的 `Interval.between` 恢复。[最大位移](../../Math/Geometry/VoiceLeading.lean) 先将半音坐标放入周长 12 的圆，再对目标位置的所有置换求最小值，`max_match_iff` 将最优性化为逐部距离上界。
- [Species.valid_iff](../Counterpoint/SpeciesEvidence.lean) 使用[库内五类对位规则](../Species.lean)，按所选种类检验硬性约束。功能推导的来源见 [Functional.lean](../Functional.lean)：Rohrmeier（2011），[§3.2.1 规则 4–10、§3.3.2 规则 20、22、23](https://doi.org/10.1080/17459737.2011.573676)；头部选择采用 Lerdahl 与 Jackendoff（1983）第 158–159 页的普通归约。库内固定大调密集原位 I、IV、V，[parses_iff](../Language.lean) 以分块和出现 I 刻画主区推导。
- `tonic_repeat` 取两次 C4、E4、G4、C5。`parallel` 的最短平行五度、`inner` 的七音解决差异和 `centers` 的同表层双中心是三个独立的比较例。联合判据和这些音列均为库内构造。

## 周期标记、细分与反复（51.4）

[Time.lean](Time.lean) 取有理演奏时间和非负整数格号。`marked_commute` 逐一比较时间分点与格点标记，`grid_record` 再取格点本身作为时点。`accent_recovery` 复用[观察分解](../../Math/Observation.lean)：允许任意布尔重音时，格上单射是恢复的充要条件；对指定重音只需同一演奏时点上的标记相同。`weight_scale` 按[既有强度函数](../../Math/Meter/Syncopation.lean)取同一时点的首个匹配脉冲，无匹配时强度取零。蓝图 `thm:p4cross-marked`。

- 板眼采用[西皮常格与央视戏曲频道出处](../EastAsia/Sources.md)，第 0 格为板，原板一板一眼，慢板一板三眼。`xipi_marked`、`xipi_marks` 复用 [Opera.lean](../EastAsia/Opera.lean) 的第 1、8 格入收例，二倍格取第 2、16 格。
- [Indian.lean](../../Math/Global/Indian.lean) 用 `Tala.atBeat` 从分组读出 sam、tali、khali、plain，`NextSam` 按首尾均计入的格数定义三叠句末击。`tala_marked` 在一般周期的每两拍之间插入普通拍。`doubled_atBeat` 与 `tihai_marked` 另建四组各八格的表，逐格比较十六拍原表，段长 5、间隔 1 改为段长 9、间隔 3。
- [Gamelan.lean](../../Math/Global/Gamelan.lean) 按布尔掩码将目标音分给 polos 和 sangsih，互补要求同时至多一部发声且两部合并还原目标。`alternating_marked` 把 60、61 分到第 0、2 格，另两格同时休止。布尔分声、二倍细分及所列数值为库内模型。
