# Musiclib

Musiclib 用 Lean 4 定义音高、时值、乐谱和乐理命题。`import Musiclib` 导入 `Core`、`Math` 和 `Syntax`。`Services` 用这些对象做谱面交换、校验、作曲与语料审计。数学证明可以独立于这些服务构建。[实施计划](PLAN.md) · [在线蓝图](https://uynajgi.github.io/Musiclib/)

模块名取自相对路径，例如 `Core/Frequency.lean` 对应 `import Core.Frequency`，其中的声明位于 `Musiclib.Core` 命名空间。

## 六阶段与核验入口

| 阶段 | 仓库中的结果 | 查看或核验 |
| --- | --- | --- |
| 0 · 核心语义与谱面交换 | 440 Hz 为零点的对数音高、音差与音分、拼写音程、带符号有理时间点及多声部 `Score`。`Algebraic.Score α` 按轨号接续声部，或使平行声部同时开始。MusicXML 子集可从 ScoreData 导出并回读。MIDI 回读给出键号与起止 tick，LilyPond 输出用于刻谱，其绝对音名和显式时值子集也可回读。CI 将 Lean 示例与 BWV 269 弱起片段刻成 PDF，并把 MIDI 合成为音频。 | [Core](Core) · [格式、样例与渲染命令](Services/IO/README.md) |
| 1 · 十二音集合与新黎曼理论 | Burnside 计数给出 224 个 T/I 集合类，另有音程向量不变性、Z 关系和六音互补。PLR 与 T/I 在 24 个三和弦上互为中央化子，Tonnetz 无限三角格上的翻转投影为 PLR，其有限商实现同胚于环面。 | [Forte](Math/SetTheory/Forte.lean) · [群对偶](Math/NeoRiemannian/Duality.lean) · [环面实现](Math/NeoRiemannian/Realization.lean) |
| 2 · 律制、音阶与节奏 | `justGroup p` 给出音程群，`JustScale p k` 选出八度内从 1 起严格递增的 `k + 1` 个音级。5-limit 五声音阶为 1、9/8、5/4、3/2、5/3，`meantone19` 将它们映到 0、3、6、11、14 步。三种音差有严格音分界，12、31、53 EDO 的五度与大三度加权误差在给定权重区间内和所有较低阶逐一比较。经典 Bjorklund 分组的原始脉冲字在循环移位后与取整模型一致，因而最大均匀。互素伸缩分离差值的 gcd 类，有限证书排除 1–71 阶，72 阶实例给出最小正阶。 | [纯律音阶](Math/Tuning/JustScale.lean) · [平均律](Math/Tuning/EqualTemperament.lean) · [十二音音阶分类](Math/Tuning/TwelveTone.lean) · [Bjorklund](Math/Rhythm/Bjorklund.lean) · [Vuza 最小性](Math/Rhythm/Minimum.lean) |
| 3 · 和弦几何与音乐拓扑斯 | 声部匹配给出可达到的最短距离和常速测地线，`Atlas.chord_atlas` 构造有限稳定子作用下相容的开图册，双音空间同胚于莫比乌斯带。有址坐标满足 Yoneda 对应。时间窗上的 Simple、极限、余极限与层化幂构造作品，局部作品可沿开覆盖唯一粘合。 | [图册](Math/Geometry/Atlas.lean) · [双音几何](Math/Geometry/Dyad.lean) · [Topos 模型和文献](Math/Topos/Basic.lean) |
| 4 · 对位、语法与作曲 | 双声部按有理时刻对齐，五类对位练习与 `chorale`、`palestrina` 剖面逐条报告硬违规及软罚分。书写大小调驱动功能树，双声部 `Score` 可经申克归约导出 3–2–1 上声部与 I–V–I 低音。Z3 支持第一类候选及多族有限模板；Lean 独立复核硬规则、音域、精确软罚分及域内最优性。 | [规则与独立校验器](Services/Validation/README.md) · [功能语法](Syntax/Functional.lean) · [申克归约](Syntax/Schenker.lean) · [合成与证书](Services/Synthesis/README.md) |
| 5 · 语料审计与论文形式化 | 固定 music21 10.5.2 的 371 个众赞歌编号、350 份源谱，检查 2,230 对人声。`chorale` 与 `palestrina` 各有 0、59 个硬命中，三张 CSV 与六处原谱定位可重算。四音集合论文示例的候选证明经内核核验，人工语义审阅仍为 `pending`。 | [导入与往返](Services/Corpus/README.md) · [分母、硬软计数和反例](Services/Corpus/audit/README.md) · [论文示例与审阅](Services/Formalization/README.md) |

`Algebraic.Score α` 是泛型谱树 `ScoreTree α D` 在 `D = Duration` 时的实例，以非负有理数计拍。`.note` 先取时值，再取音高。`interpret` 将音高映射为 `SpelledPitch`，输出谱面服务使用的 `Musiclib.Core.Score`。自定义时值标签的谱树可通过 `Algebraic.Trackwise.interpret pitch length` 使用同一解释器。顺序组合在同轨接续，左侧较短的轨在右侧进入前补休止。解释保持总时长，所有叶子时值严格为正时，输出事件也都严格为正。[逐轨解释与定理](Core/AlgebraicScore.lean)

```lean
import Core.AlgebraicScore
open Musiclib.Core

def c : SpelledPitch := ⟨.C, 0, 4⟩
def phrase : Algebraic.Score SpelledPitch := .seq (.note 1 c) (.rest 0)
example : (phrase.interpret id).voices = [⟨[.note c 1, .rest 0]⟩] := by decide +kernel
```

对每个 `n > 1`，`exists_vuza_iff_not_goodShape` 证明，存在双方均非平凡且无周期的循环铺砌，当且仅当 `n` 不属于 `p^a`、`p^a q`、`p²q²`、`pqr`、`p²qr`、`pqrs`。不同字母表示不同素数，`a ≥ 1`。等价地，`goodShape_iff_periodic_factor` 说明这些形状恰是每个铺砌都至少有一个周期因子的阶。阶一单独排除。[全阶分类](Math/Rhythm/Classification.lean)

语料审计的硬软分类由所选规则集规定，出现率的分母取自固定谱本与配对方式。

## 构建与复验

安装 elan 后，在仓库根运行 `lake build`。Lake 使用 `lean-toolchain` 指定的 Lean 4.34.0 与 `lake-manifest.json` 锁定的依赖，项目将 `sorry` 警告视为构建错误。首次构建需要的 Mathlib 缓存模块列在 CI 的 `lake exe cache get` 步骤中。[CI 工作流](.github/workflows/ci.yml) · [Windows 共享缓存](scripts/README.md)

在构建完成的工作树中，以下命令核验公开导入与 Vuza 证书。生成器会重写 `Minimum.lean`，最后一步要求结果与版本库一致。

```sh
lake env lean --stdin <<'LEAN'
import Musiclib
#check Musiclib.Math.Rhythm.Vuza.exists_vuza_iff_not_goodShape
#print axioms Musiclib.Math.Rhythm.Vuza.exists_vuza_iff_not_goodShape
#check Musiclib.Math.Rhythm.Vuza.least_vuza_order
#print axioms Musiclib.Math.Rhythm.Vuza.least_vuza_order
LEAN
python scripts/vuza_certificates.py
git diff --exit-code -- Math/Rhythm/Minimum.lean
```

每个 PR、`main` 推送和手动运行均执行库构建、公开定理的公理核验、服务回归与蓝图渲染。`main` 通过后部署到 GitHub Pages。服务回归包含独立校验器的退出码与 JSON、Z3 合成、固定 wheel 全量导入和审计、论文工作流及实际谱面渲染。[服务入口](Services/README.md) · [蓝图与声明检查](Blueprint/README.md)
