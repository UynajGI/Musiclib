# Core API

[全库索引](../THEORY.md) · [聚合导入 `Core.lean`](../Core.lean) · [数学模型](../Math/README.md) · [音乐句法](../Syntax/README.md) · [谱面交换](../Services/IO/README.md)

本文档只记录 `Core/*.lean` 与 [聚合入口](../Core.lean) 中已经声明的 Lean API。各模块的完整定义、参数和证明以对应源码为准。

## 聚合入口

在需要 Core 全部公开声明时导入：

```lean
import Core
```

`Core.lean` 按以下顺序导入：

```text
Core.Frequency
Core.Pitch
Core.Time
Core.AlgebraicScore
Core.Sounding
Core.Ties
Core.Repeats
Core.JumpRules
```

`Core.AlgebraicScore` 会继续导入 `Core.ScoreTree`，因此 `ScoreTree` 也包含在 `import Core` 的环境中。

## 依赖关系

箭头从依赖模块指向导入它的模块。`Frequency` 只依赖 Mathlib，其余模块的库内依赖如下：

```text
Pitch → Time → ScoreTree → AlgebraicScore → Sounding → Ties → Repeats → JumpRules
```

| 领域 | 源文件 | 直接导入 | 主要对象 |
| --- | --- | --- | --- |
| 频率与律制坐标 | [Frequency](Frequency.lean) | `Mathlib.Algebra.Order.Positive.Field`、`Mathlib.Analysis.SpecialFunctions.Log.Base` | `Frequency`、对数和音分 |
| 音高与书写音程 | [Pitch](Pitch.lean) | `Mathlib.Data.ZMod.Basic` | `SpelledPitch`、`Interval`、`PitchClass12` |
| 时间、节拍、事件、声部 | [Time](Time.lean) | `Core.Pitch`、`Mathlib.Data.NNRat.Defs` | `Duration`、`Event`、`Voice`、`Score` |
| 泛型谱树 | [ScoreTree](ScoreTree.lean) | `Core.Time`、`Mathlib.Algebra.Order.Ring.NNRat` | `ScoreTree`、`PositiveDuration` |
| 轨道解释 | [AlgebraicScore](AlgebraicScore.lean) | `Core.ScoreTree` | `Algebraic.Score`、`Algebraic.Trackwise` |
| 发声集合 | [Sounding](Sounding.lean) | `Core.AlgebraicScore`、`Mathlib.Data.Multiset.AddSub`、`Mathlib.Data.Multiset.MapFold` | `Sounding.Note`、`collect`、`Equivalent` |
| 延音合并 | [Ties](Ties.lean) | `Core.Sounding`、`Mathlib.Logic.Relation` | `Ties.Block`、`Ties.Merge`、`normalize` |
| 反复展开 | [Repeats](Repeats.lean) | `Core.Ties` | `Repeats.Passage`、`Visit`、`play` |
| 跳转执行规则 | [JumpRules](JumpRules.lean) | `Core.Repeats` | `Repeats.JumpRules`、`Step`、`Trace` |

使用跳转规则时，直接 `import Core.JumpRules` 即可。打开 `Musiclib.Core.Repeats` 命名空间后，可用 `#check JumpRules.Step` 查看单步转换，用 `#check JumpRules.Trace` 查看完整轨迹。

## `Core/Frequency.lean`：频率与对数坐标

**命名空间**：`Musiclib.Core`、`Musiclib.Core.Frequency`

**导入路径**：

```lean
import Core.Frequency
```

### 核心类型与定义

- `Frequency := { hz : ℝ // 0 < hz }`：正实数频率。
- `LogPitch := ℝ`：相对于 1 Hz 的自然对数坐标。
- `Frequency.logEquiv : Frequency ≃* Multiplicative LogPitch`：把频率乘法转换为对数坐标加法的乘法等价。
- `Frequency.cents (ratio : Frequency) : ℝ`：以二为一倍频程的频率比音分值。
- `Frequency.octaveRatio : Frequency`：频率比 2。
- `Frequency.centsBetween (source target : Frequency) : ℝ`：从 `source` 到 `target` 的有向音分距离。
- `Frequency.octavesAboveA (f : Frequency) : ℝ`：相对于 440 Hz 的八度坐标。
- `Frequency.ratioOctaves : Frequency →* Multiplicative ℝ`：频率比到八度坐标平移的乘法同态。

### 定理

- `Frequency.cents_mul`：频率比相乘时音分相加。
- `Frequency.cents_octave`：`octaveRatio` 为 1200 音分。
- `Frequency.centsBetween_self`：自身到自身的音分距离为 0。
- `Frequency.centsBetween_double`：任意频率加倍后上升 1200 音分。
- `Frequency.centsBetween_trans`：有向音分距离满足传递加法。
- `Frequency.octavesAboveA_concert`：440 Hz 的八度坐标为 0。
- `Frequency.octavesAboveA_mul`：频率乘以比值时，八度坐标按比值坐标平移。
- `Frequency.octavesAboveA_sub`：两个频率的八度坐标差等于它们频率比的八度坐标。

**典型入口**：已知正频率比并需要进行音分或八度计算时，从 `Frequency.cents`、`Frequency.centsBetween` 或 `Frequency.octavesAboveA` 开始；需要把频率乘法线性化时使用 `Frequency.logEquiv`。

## `Core/Pitch.lean`：音高、音级与书写音程

**命名空间**：`Musiclib.Core`；定义和定理主要使用 `SpelledPitch`、`Interval`、`Letter` 的命名空间。

**导入路径**：

```lean
import Core.Pitch
```

### 核心类型与定义

- `PitchClass (n : ℕ) [NeZero n] := ZMod n`：周期为 `n` 的音级。
- `PitchClass12 := PitchClass 12`：十二平均律音级。
- `Letter`：七个字母音 `C | D | E | F | G | A | B`。
- `Letter.degree : Letter → ℤ`：以 C 为 0 的七声音级坐标。
- `Letter.semitones : Letter → ℤ`：自然音在十二平均律中的半音坐标。
- `SpelledPitch`：由 `letter`、整数 `alter` 和整数 `octave` 构成的书写音高。
- `SpelledPitch.chromatic`：以 C−1 为 0 的绝对半音坐标。
- `SpelledPitch.pitchClass`：投影到 `PitchClass12` 的音级。
- `Interval`：由 `diatonic` 和 `chromatic` 两个有符号整数坐标构成的书写音程。
- `Interval.between p q`：从 `p` 到 `q` 的有符号书写音程。
- `Letter.ofIndex`、`SpelledPitch.diatonic`、`SpelledPitch.ofCoordinates`：在字母索引、七声音级坐标和半音坐标之间转换。
- `Interval.applyTo`：把书写音程作用于书写音高。
- `SpelledPitch.coordinates : SpelledPitch ≃ ℤ × ℤ`：书写音高到七声音级/半音坐标的等价。

### 定理

- `Interval.between_trans`：书写音程的两个坐标分别满足传递加法。
- `enharmonic_cs4_db4`、`cs4_pitchClass`、`db4_pitchClass`：C♯4 与 D♭4 的书写形式不同而十二音级相同。
- `Letter.degree_ofIndex`：`Letter.ofIndex` 的七声音级坐标等于索引。
- `SpelledPitch.diatonic_ofCoordinates`、`SpelledPitch.chromatic_ofCoordinates`：坐标构造保持两个坐标。
- `Interval.between_applyTo`：`applyTo` 后计算得到原音程。
- `Interval.pitchClass_applyTo`：作用音程后的十二音级按半音坐标平移。
- `SpelledPitch.ext_coordinates`：两个坐标都相等时书写音高相等。
- `SpelledPitch.ofCoordinates_self`：由一个书写音高自身坐标重建它。
- `Interval.applyTo_between`：`between p q` 作用于 `p` 得到 `q`。
- `Interval.unique_between`：把一个书写音高移到另一个书写音高的 `Interval` 唯一。
- `Interval.applyTo_comp`、`Interval.undo`：音程作用满足复合与逆运算。
- `Interval.same_key`：半音坐标相同时，`between` 的半音分量为 0；反之亦然。
- `Interval.same_class`：十二音级相同时，`between` 的半音分量被 12 整除；反之亦然。
- `Interval.written_examples`：源码中的书写音程示例。

**典型入口**：谱面需要保留升降号和字母拼写时使用 `SpelledPitch`；只比较十二音级时使用 `SpelledPitch.pitchClass`；从两个书写音高推导或应用转调时使用 `Interval.between`、`Interval.applyTo` 和 `Interval.unique_between`。

## `Core/Time.lean`：时间、节拍、事件、声部和总谱

**命名空间**：`Musiclib.Core`；节拍树定理位于 `BeatTree`，声部和总谱定理位于 `Voice`、`Score`。

**导入路径**：

```lean
import Core.Time
```

### 核心类型与定义

- `Duration := NNRat`：以四分音符为单位的非负有理时长。
- `TimePoint := ℚ`：允许弱起等负时间点的有理时间轴。
- `TimePoint.durationTo (a b : TimePoint) (h : a ≤ b) : Duration`：有序时间点之间的时长。
- `BeatTree`：`beat length` 叶节点或 `group children` 嵌套节拍组。
- `BeatTree.duration`、`BeatTree.forestDuration`：节拍树和节拍森林总时长。
- `Event`：`note pitch length` 或 `rest length`；休止符显式占据时间。
- `Event.duration`：事件时长。
- `Voice`：顺序事件列表 `events`。
- `Voice.elapsed`：从时间 0 消耗事件列表后的累计时长。
- `Score`：并行声部列表 `voices`。
- `Score.duration`：所有声部从 0 开始时的最大结束时刻。

### 定理

- `TimePoint.add_durationTo`：从 `a` 加上 `durationTo a b h` 得到 `b`。
- `BeatTree.duration_group_append`：节拍森林拼接时总时长相加。
- `Voice.elapsed_append`：事件列表拼接时累计时长相加。
- `Score.duration_empty`：空总谱时长为 0。
- `BeatTree.triplet_duration`：三个 `1/3` 四分音符组成 1 拍。
- `Score.unequal_voices_duration`：不同长度声部的总谱时长取较晚结束的声部。

**典型入口**：用 `Event` 和 `Voice` 表示线性事件，用 `Score` 表示从同一时间起点并行的声部；需要嵌套节拍分组时使用 `BeatTree`；需要在后续谱树解释中保证叶时长严格为正时使用 `ScoreTree.PositiveDuration`，而不是 `Duration` 本身。

## `Core/ScoreTree.lean`：泛型谱面树

**命名空间**：`Musiclib.Core.ScoreTree`

**导入路径**：

```lean
import Core.ScoreTree
```

### 核心类型与定义

- `ScoreTree Pitch Length`：四种节点 `rest`、`note`、`seq`、`par`。
- `PositiveDuration := {d : Duration // 0 < d}`：严格正的时长子类型。
- `ScoreTree.duration (length : D → PositiveDuration)`：顺接取和，并行取最大值。
- `ScoreTree.delay (d : Duration) (v : Voice)`：在声部事件前插入一段休止。
- `ScoreTree.interpret (pitch : P → SpelledPitch) (length : D → PositiveDuration)`：把泛型谱树解释成 `Score`。

### 定理

- `ScoreTree.duration_pos`：每棵谱树的计算时长严格为正。
- `ScoreTree.duration_interpret`：解释后的总谱时长等于谱树时长。
- `ScoreTree.event_duration_pos`：解释输出中的所有事件（包括顺接分支前的延迟休止）均为正时长。

**典型入口**：需要对音高类型 `P` 和时长标签类型 `D` 保持泛型时构造 `ScoreTree P D`，再提供 `pitch : P → SpelledPitch` 与 `length : D → PositiveDuration` 调用 `ScoreTree.interpret`。需要允许零时长叶节点时使用 `AlgebraicScore` 的解释，而不是此处要求严格正时长的解释。

## `Core/AlgebraicScore.lean`：按轨道解释的谱面

**命名空间**：`Musiclib.Core.Algebraic`、`Musiclib.Core.Algebraic.Score`、`Musiclib.Core.Algebraic.Trackwise`

**导入路径**：

```lean
import Core.AlgebraicScore
```

### `Musiclib.Core.Algebraic.Score`

- `Score (P : Type*) := ScoreTree P Duration`：以 `Duration` 作为叶标签的谱树。
- `Score.padTo (t : Duration) (v : Voice) : Voice`：在声部不足 `t` 时追加休止，已达到 `t` 时保持不变。
- `Score.splice (t : Duration) : List Voice → List Voice → List Voice`：按轨道位置拼接两组声部，并为较短左轨补齐到 `t`。

定理：

- `Score.elapsed_padTo`：当原声部累计时长不超过 `t` 时，`padTo t v` 的累计时长为 `t`。
- `Score.length_splice`：`splice` 后轨道数为两组输入长度的最大值。

### `Musiclib.Core.Algebraic.Trackwise`

- `Trackwise.duration (length : D → Duration)`：对自定义叶标签计算谱树时长。
- `Trackwise.interpret (pitch : P → SpelledPitch) (length : D → Duration)`：按轨道号解释谱树，保留零时长事件。
- `Trackwise.PositiveLeaves length`：所有叶节点时长严格为正的命题。

定理：

- `Trackwise.duration_interpret`：按轨道解释后的总谱时长等于树时长。
- `Trackwise.event_duration_pos`：`PositiveLeaves` 足以推出输出事件时长严格为正；解释本身仍允许零时长叶节点。

### `Musiclib.Core.Algebraic.Score` 的便捷别名与示例定理

- `Score.rest`、`Score.note`、`Score.seq`、`Score.par`：`ScoreTree` 构造器的带匹配模式别名。
- `Score.duration`、`Score.interpret`、`Score.Positive`：使用 `id` 长度解释的便捷定义。
- `Score.duration_interpret`、`Score.event_duration_pos`：便捷定义对应的时长保持和事件正性定理。
- `Score.single_track`：两个顺接音符解释为一个轨道上的两个事件，即使时长为零也保留。
- `Score.unequal_tracks`：左右并行分支轨道长度不同时，较短左轨插入休止，新轨从左分支结束处开始。
- `Score.zero_and_new_track`：零时长叶节点保留，右侧新轨道在完整左分支跨度后开始。

**典型入口**：需要零时长叶节点、按轨道位置顺接、或显式观察补休止结果时使用 `Algebraic.Score.interpret`；只需要抽象树的严格正时长解释时使用 `ScoreTree.interpret`。两种解释的区别由 `ScoreTree` 的轨道延迟和 `Algebraic.Score.splice` 分别实现。

## `Core/Sounding.lean`：事件到发声多重集

**命名空间**：`Musiclib.Core.Sounding`

**导入路径**：

```lean
import Core.Sounding
```

### 核心类型与定义

- `Sounding.Note`：记录 `onset`、`length` 和 `pitch` 的发声音符。
- `Sounding.events (t : Duration) : List Event → Multiset Note`：把单个声部事件转换为带起音时间的多重集；休止符推进时间，音符产生一个 `Note`。
- `Sounding.notes (t : Duration) : List Voice → Multiset Note`：合并多个声部的发声多重集。
- `Sounding.collect (p : P → SpelledPitch) (l : D → PositiveDuration) (t : Duration)`：直接从 `ScoreTree` 收集发声音符。
- `Sounding.shift`：把发声音符整体平移指定时长。
- `Sounding.Equivalent p l a b`：两棵树的时长相等且从时间 0 收集到的发声多重集相等。

### 定理

- `Sounding.events_append`：事件列表拼接后，后半部分从前半部分累计时长处开始。
- `Sounding.notes_separate`：`ScoreTree.interpret` 的物理声部转换与 `collect` 得到相同发声多重集。
- `Sounding.notes_trackwise`：`Trackwise.interpret` 与 `collect` 得到相同发声多重集。
- `Sounding.same_sound`：严格正时长的树在两种解释下总时长和时间 0 发声多重集相同。
- `Sounding.translate`：改变收集起点等价于对多重集中的起音统一应用 `shift`。
- `Sounding.Equivalent.combine`：发声等价可分别沿顺接和并行组合。
- `Sounding.two_tracks`：同一顺接树在两种解释下分别保留两轨或合并为一轨的轨道数差异。

**典型入口**：验证谱面转换是否保持实际发声时使用 `Sounding.same_sound`；从树直接获得带起音的音符集合时使用 `Sounding.collect`；需要定义可组合的“同声”关系时使用 `Sounding.Equivalent`。

## 延音与反复

分析挂留时，先用 [Ties](Ties.lean) 区分跨拍延续和同音重新起奏。若谱面含反复，用 [Repeats](Repeats.lean) 的 `Visit` 区分同一原谱位置的不同演奏轮次。含跳转的谱段还可用 [JumpRules](JumpRules.lean) 的 `Trace` 追踪每个输出事件。

### `Core/Ties.lean`：延音链、正规形与重奏

**命名空间**：`Musiclib.Core.Ties`

**导入路径**：

```lean
import Core.Ties
```

### 核心类型与定义

- `Ties.Length := PositiveDuration`：延音块使用的严格正时长。
- `Ties.join`、`Ties.total`：合并两个长度或一条长度列表。
- `Ties.Link`：在长度列表中把相邻长度合并一步的关系。
- `Ties.Block`：`rest` 或带书写音高和长度链的 `chain`。
- `Ties.Block.edges`：延音链边数。
- `Ties.Block.collapse`：把链折叠为一个总时长块。
- `Ties.Block.written`：把块写回事件列表。
- `Ties.Merge`：在 `List Block` 中合并同一位置的延音块。
- `Ties.edges`、`Ties.normalize`：计算列表边数并逐块折叠。
- `Ties.Normal`：不能再进行 `Merge` 的列表命题。
- `Ties.Sounds`、`Ties.Attacks`：分别表示某音高在时刻区间内发声、在指定时刻起音。

### 定理

- `Ties.Link.count`、`Ties.Link.sum`：一次长度链合并减少一个元素且保持总长度。
- `Ties.Merge.count`：一次块合并减少一个边。
- `Ties.Merge.invariant`：合并保持 `normalize` 结果不变。
- `Ties.terminating`：`Merge` 关系良基。
- `Ties.fixed`：正规列表的 `normalize` 等于自身。
- `Ties.normal_form`：任意块列表可到达正规形，且正规形不可再合并。
- `Ties.unique_normal`：任意到达正规形的路径都得到 `normalize xs`。
- `Ties.sounds_append`：事件列表拼接时发声命题按两段分解。
- `Ties.chain_sound`：同音链的发声区间等于总长度覆盖的区间。
- `Ties.Block.elapsed`、`Ties.Block.sounds`：折叠块保持累计时长和发声区间。
- `Ties.sound_preserved`：整列表正规化保持发声命题。
- `Ties.reattack`：连续同音事件与单个合并长音发声区间相同，但分界处的 `Attacks` 和事件多重集不同。
- `Ties.middle_c`：源码中的中间 C 延音正规化示例。

**典型入口**：从带延音标记的 `List Ties.Block` 得到规范表示时调用 `Ties.normalize`；证明规范化过程终止和结果唯一时使用 `Ties.terminating`、`Ties.normal_form`、`Ties.unique_normal`；需要区分“持续发声”和“再次起音”时分别使用 `Ties.Sounds` 与 `Ties.Attacks`。

## `Core/Repeats.lean`：反复结构、展开与原谱定位

**命名空间**：`Musiclib.Core.Repeats`；谱段操作位于 `Musiclib.Core.Repeats.Passage`。

**导入路径**：

```lean
import Core.Repeats
```

### 核心类型与定义

- `Passage`：`empty`、单事件 `event`、顺接 `seq`、带主体和两个结尾的 `volta`。
- `Pass`：`.first` 或 `.second` 两次经过标记。
- `Position`：原谱位置，包括顺接的 `left`/`right`、反复主体 `body` 和 `.ending pass`。
- `Visit`：一次输出访问，记录 `source`、`passes` 和 `event`。
- `Visit.inside`：在访问中变换位置并追加经过标记。
- `Passage.read`：按 `Position` 从原谱读取事件；不匹配时返回 `none`。
- `Passage.expand`：展开反复结构为 `List Visit`。
- `Passage.count`：展开事件数的递归计数。
- `Passage.position`：由展开下标得到原谱位置。
- `Passage.play`：只取展开访问中的事件。

### 定理

- `Passage.expand_length`：展开列表长度等于 `count`。
- `Passage.source_event`：展开访问的原谱位置读取出该访问事件。
- `Passage.read_position`：由 `position` 得到的原谱位置读取出对应展开事件。
- `Passage.body_twice`：反复主体分别带 `.first` 和 `.second` 经过标记出现。
- `Passage.volta_play`：`volta b a c` 的演奏顺序为 `b ++ a ++ b ++ c`。
- `Passage.tied_play`：若块写回事件等于反复演奏列表，延音正规化前后的发声命题保持一致。
- `Passage.first_second`：源码中的第一结尾/第二结尾展开示例。

**典型入口**：构造反复谱段后调用 `Passage.expand` 取得带原谱位置和经过信息的输出；只需事件序列时调用 `Passage.play`；需要把输出事件追溯到原谱时使用 `Passage.position` 和 `Passage.read_position`。

## `Core/JumpRules.lean`：带状态的跳转执行

**命名空间**：`Musiclib.Core.Repeats`、`Musiclib.Core.Repeats.JumpRules`

**导入路径**：

```lean
import Core.JumpRules
```

[JumpRules](JumpRules.lean) 直接导入 [Core.Repeats](Repeats.lean)。`Step` 描述一次发声或静默跳转，`Trace` 记录沿途输出的原谱位置与事件。

### 核心类型与定义

- `Cursor`：跳转状态，由原谱 `source` 和轮次列表 `rounds` 组成。
- `JumpRules`：包含 `score : Passage`、`initial : Cursor`、出口谓词 `exit` 和有声/无声路由关系 `route`。
- `JumpRules.Step r`：从一个 `Cursor` 到下一个 `Cursor` 的一步；`silent` 不输出事件，`play` 输出当前原谱事件。
- `JumpRules.Trace r`：有限执行轨迹；`stop` 在出口结束，`next` 追加一步并继续。

### 定理

- `JumpRules.read_output`：轨迹中的每个输出事件都等于其 `source` 在 `score` 中读取的事件。
- `JumpRules.no_infinite`：若每一步都严格降低给定良基秩，则不存在无限步骤序列。
- `JumpRules.reaches_exit`：若每个状态要么已出口，要么存在一步，并且步骤严格降低良基秩，则初态存在到出口的有限轨迹；输出事件同时满足 `read_output`。

**典型入口**：把反复、跳房子或其他回跳编码成 `Cursor`、`exit` 和 `route` 后，用 `JumpRules.Step` 描述局部转移，用 `JumpRules.Trace` 描述完整输出；用 `JumpRules.no_infinite` 和 `JumpRules.reaches_exit` 证明执行终止并到达出口。

## 与其他库层的连接

- 音高的具体数学模型和律制扩展见[数学模型](../Math/README.md)；Core 只提供 `Frequency`、`SpelledPitch`、`Interval` 等基础坐标与结构。
- 对位、和声及其他音乐句法规则见[音乐句法](../Syntax/README.md)；Core 的 `Score`、`Event`、`Sounding.Note` 和 `Ties.Sounds` 可作为这些规则的输入。
- MusicXML、LilyPond、MIDI 等文件回读见[谱面交换](../Services/IO/README.md)；导入层应保留事件、声部、原谱位置和延音信息，再调用 Core API 进行结构化处理。
