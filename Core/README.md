# 记谱、发声与演奏次序

[全库索引](../THEORY.md) · [导入入口](../Core.lean) · [数学模型](../Math/README.md) · [音乐句法](../Syntax/README.md) · [谱面交换](../Services/IO/README.md)

读谱时常有三种问题：谱上写了什么，某一拍有哪些音在响，某次演奏读到原谱的哪个位置。三种问题保留的信息不同。例如两枚连续的四分音符 C4 和一枚二分音符 C4 可以占据相同的发声区间，前者在第二拍还可能有一次起音。要检查挂留，需继续查原事件号和延音关系。

## 音高与时间

| 输入 | 可查的结果 | 源码 |
| --- | --- | --- |
| 正频率、音程比 | `logEquiv` 给出对数坐标。`cents_mul` 把频率比相乘换成音分相加；`centsBetween_trans` 允许插入中间参照音。 | [Frequency](Frequency.lean) |
| 字母、升降、八度 | `SpelledPitch` 保留拼写。`Interval.unique_between` 给出把一个书写音移到另一个书写音的唯一音程。`Interval.same_key` 和 `Interval.same_class` 分别检查半音坐标和模八度关系。 | [Pitch](Pitch.lean) |
| 时长、时点、节拍树和分声部事件 | `Duration` 取非负有理数，`TimePoint` 取有理数，可表示弱起。`BeatTree.triplet_duration` 核对三连音的总长；`Score.unequal_voices_duration` 展示各轨时长不齐时的总谱时长。 | [Time](Time.lean) |

`C4 → C♯4` 和 `C4 → D♭4` 的半音增量都为一，字母增量分别为零和一。检查增一度和小二度用 `Interval.written_examples`；按十二音级集合计数时才投到 `PitchClass12`。频率比的选择见[律制与音阶](../Math/README.md#律制与音阶)。

## 顺接与并行

把两个长短不齐的声部合成片段，再接一个新音。有两种解释方式：保留独立声部并推迟新音，或按轨号接续，给短轨补足休止。比较前要说明是否关心声部编号。

1. [ScoreTree](ScoreTree.lean) 用顺接、并行和叶节点描述谱。给叶节点指定正时长后，`duration_interpret` 核对解释前后的总时长，`event_duration_pos` 核对事件时长。
2. [AlgebraicScore](AlgebraicScore.lean) 的 `padTo` 和 `splice` 处理短轨与新增轨。`Trackwise` 允许非负时长；要得到事件严格为正的结论，还要用相应的正性条件。`unequal_tracks` 和 `zero_and_new_track` 给出边界实例。
3. [Sounding](Sounding.lean) 的 `same_sound` 对同一棵树、同一拼写映射和正时长映射比较两种解释。结论为总时长相等，且起点为零时的发声音符多重集相等。每个 `Note` 保留起音、长度和书写音高；同时重复的音仍计重数。声部号与休止符的写法不在多重集中。

`Equivalent.combine` 允许把满足该等价关系的片段继续组合。检查平行五度或声部交叉时要回到分轨乐谱，见[声部规则](../Syntax/README.md#对位与复调)。

## 延音与反复

| 问题 | 结论 | 核对位置 |
| --- | --- | --- |
| 怎样合并已标出的延音链？ | `terminating`、`normal_form` 和 `unique_normal` 给出合并终止、正规形存在和唯一性。合并只在指定块内进行。 | [Ties](Ties.lean) |
| 连续发声能否确定第二次起音？ | `sound_preserved` 比较发声；`reattack` 给出同音重奏和单个长音在分界时刻的起音差异。 | [Ties](Ties.lean) · [挂留和原事件](../Syntax/Harmony/Sources.md) |
| 两个结尾怎样对应原谱？ | `volta_play` 依次读主体、第一结尾、主体、第二结尾。`body_twice` 区分同一位置的两个轮次，`Passage.read_position` 从任一合法输出下标恢复原事件。 | [Repeats](Repeats.lean) |

对任意回跳，[JumpRules](JumpRules.lean) 把原谱位置和轮次列组成状态，由 `route` 指定每次发声或无声转移的后继。只要两类转换都严格降低同一良基量，`no_infinite` 就排除无限合法轨迹。`read_output` 对每次输出核对原谱事件。若每个非出口状态都有后继，`reaches_exit` 还给出从初态到出口的轨迹。

## 从文件回到原谱

[IO](../Services/IO/README.md) 分别说明 MusicXML、LilyPond 的回读子集及 MIDI 的键号和 tick。要检查原小节、声部、同音重起或跨小节延音，按[语料导入](../Services/Corpus/README.md)保留逐音定位表，再查[事件边界](../Services/Corpus/audit/README.md#原谱边界索引)。同一份谱可以有多个曲目编号，计数时注明使用编号、源谱还是事件时刻。
