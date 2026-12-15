# 同谱比较中的匹配、时间与概率（51.3–51.5）

## 模型条件与证据范围

本页来源对应 `Syntax.Bridges`。桥接定理要求两套输入共享明确的事件索引、时间单位、候选域或观察映射；概率合并只在源码给定的有限推导集和分布上进行，匹配代价、标记和投影也由参数确定。文献与来源页支持被桥接的和声、节拍、谱本和观察概念；Lean 结论说明这些形式化映射在给定模型内的等价、恢复或信息损失，不直接断言不同传统或真实录音具有同一结构。

先确定两套分析共享的是原谱、原事件的配对，还是同一观测值。[声部最短匹配](../../Math/Geometry/Matching.lean)保留代价界，[属性恢复](../../Math/Observation.lean)检查同一观测下属性是否恒定。两个判据在[跨理论比较](../README.md#搜索与跨理论比较)中分别用于查找共同配对和识别信息损失。

若两个分析分别找到合格的声部匹配，还要查它们能否共用一组匹配。若两个推导映到同一份谱，还要把它们的概率相加。两类问题分别涉及约束交集和概率合并。一般观察映射及循环群映射见[51.1–2](../../PLAN4-Index.md#跨理论比较与文献核对)。

## 四声部的配对与许可（51.3）

[Motion.lean](Motion.lean) 的 `compatible_iff` 和 `exists_compatible` 对每一对带拼写四声部配置作如下比较，蓝图 `thm:p4cross-four`。两列均取单位时值；第 0 和 3 部组成种类对位输入，第 0、1、2 部按此顺序组成三和弦。四个部号固定，第二列共用同一个置换。此处抽取两个重叠的声部集合，未给第四部追加和弦成员条件。

- [书写音程](../../Core/Pitch.lean) 用字母位移与半音位移。`action_iff` 用 `Interval.pitchClass_applyTo` 和 [T_smul](../../Math/SetTheory/Basic.lean) 识别二面体群的逐声部平移，拼写由两端的 `Interval.between` 恢复。
- [最大位移](../../Math/Geometry/VoiceLeading.lean) 先将半音坐标放入周长 12 的圆，再对目标位置的所有置换求最小值。`max_match_iff` 将最优性化为逐部距离上界，`restricted_iff` 用 `matching`、`minDist_le` 比较有许可限制和无限制的最小值。`geodesic_iff` 和 `permitted_path_iff` 用 [max_geodesic](../../Math/Geometry/Geodesics.lean) 比较指定配对的代价与无序和弦之间的测地线长度。路径只记录商空间的和弦，声部对应由置换另行给出。
- [Species.valid_iff](../Counterpoint/SpeciesEvidence.lean) 使用[库内五类对位规则](../Species.lean)，按所选种类检验硬性约束。功能推导的来源见 [Functional.lean](../Functional.lean)：Rohrmeier（2011），[§3.2.1 规则 4–10、§3.3.2 规则 20、22、23](https://doi.org/10.1080/17459737.2011.573676)；头部选择采用 Lerdahl 与 Jackendoff（1983）第 158–159 页的普通归约。库内固定大调密集原位 I、IV、V，[parses_iff](../Language.lean) 以分块和出现 I 刻画主区推导。
- `tonic_repeat` 取两次 C4、E4、G4、C5。`tonic_centers` 在同一配对的 I、I 上使用 [Readings.tree](Readings.lean) 的左右两种推导，`center_split` 证明中心位置是其前方的叶数，两个主和弦分别位于第 0 和第 1 个位置。
- `parallel_forbidden` 用 `Species.parallels_iff` 排除几何最短的平行五度。`inner_resolution` 取[四部谱](../Harmony/Score.lean)中的两份完全终止，[inner_parts_matter 与 seventh_diagnosis](../EnsembleChecks.lean) 比较外声部，并把七音解决的违规定位到 F4 上行至 G4。联合判据和这些音列均为库内构造。

## 周期标记、细分与反复（51.4）

先固定时间原点与一格的实际时长。平移改变绝对时点，细分改变格号，反复则允许同一原事件在演奏中多次出现。

[Time.lean](Time.lean) 取有理演奏时间和非负整数格号。`cut_translate` 把端点同移化为分点平移。`origin_commute` 在 `marked_commute` 上加入保原点条件，`origin_record` 给出每轮首拍的演奏时点和原标签。`grid_record` 再取任意格点本身作为时点。`accent_recovery` 与 `record_recovery` 复用[观察分解](../../Math/Observation.lean)：允许任意布尔重音时，格上单射是恢复的充要条件；对指定标记，任意轮反复后能恢复的充要条件是同一演奏时点上的原标记相同。`weight_scale` 按[既有强度函数](../../Math/Meter/Syncopation.lean)取同一时点的首个匹配脉冲，无匹配时强度取零。蓝图 `thm:p4cross-marked`。

- 板眼采用[西皮常格与央视戏曲频道出处](../EastAsia/Sources.md)，第 0 格为板，原板一板一眼，慢板一板三眼。`xipi_marked`、`xipi_marks` 复用 [Opera.lean](../EastAsia/Opera.lean) 的第 1、8 格入收例，二倍格取第 2、16 格。`xipi_bars`、`xipi_phases` 使用 [Opera.bars 与 Opera.phase](../EastAsia/Practice.lean) 检查分句点，`xipi_cycles` 将例句平移任意多个慢板周期。
- [Indian.lean](../../Math/Global/Indian.lean) 用 `Tala.atBeat` 从分组读出 sam、tali、khali、plain，`NextSam` 按首尾均计入的格数定义三叠句末击。`sam_return` 将第 N+1 拍换算成下标 N，再用 `Tala.cyclic` 取回第 0 格标记。`tala_marked` 在一般周期的每两拍之间插入普通拍。`doubled_atBeat` 与 `tihai_marked` 另建四组各八格的表，逐格比较十六拍原表，段长 5、间隔 1 改为段长 9、间隔 3。
- [Gamelan.lean](../../Math/Global/Gamelan.lean) 按布尔掩码将目标音分给 polos 和 sangsih，互补要求同时至多一部发声且两部合并还原目标。`embedded_pulse` 由 `interlock` 和 `pulse_iff` 得到原格目标音与细格发声的等价条件。`alternating_marked` 把 60、61 分到第 0、2 格，另两格同时休止。布尔分声、二倍细分及所列数值为库内模型。

## 同谱解释与概率（51.5）

最可能的推导与最可能的谱分别在两个集合上比较。两个概率较低的推导若给出相同的谱，合并后的概率可能超过原来最高的一项。

[SharedScore](SharedScore.lean) 在有限推导集上给定概率，观察的目标类型任意，只在像上赋权。`project` 由联合分布遗忘坐标的链式法则得到熵损失；`same_statistics` 要求两个观察对每对推导都给出相同的相等判断，推出像上熵和各点的众数判定相同。一般的众数交换条件见 [Inference](../../Math/Expectation/Inference.lean)。

`common_fibres` 的七种观察限于三个库内推导：C4、E4、G4 按一、一、二拍奏一组或两组。两组版本分别以左、右组为中心。功能树与时间跨度按[功能语法](../Functional.lean)和[普通归约](../Analysis/Reduction.lean)分列；和弦层只比较低音和高音。右手指法先按[跨度表](../Instruments/Fingerings.lean)核验，再删除指号。听觉观察保留分音频率集，音高到频率的映射任意，两种基频假设共用同一频率集。另取谱面分类、单腿协调图及[两种意图留下的谱面](../Analysis/Semiotics.lean)。上述观察均可用音列长度或对应坐标区分一组和两组，均合并两种双组读法。`reversal` 用 5/12、4/12、3/12 展示最优推导投影后失去众数资格。蓝图 `thm:p4stat-image`、`thm:p4stat-score`。
