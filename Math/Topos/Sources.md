# Topos 模块与文献来源

本页按 `Musiclib.Math.Topos.*` 模块整理具名对象、地址、时间窗层、递归和下降的用途、主要声明及本库所采用的原著版本。文献与 Lean 声明的细项对应见[形式化服务：音乐拓扑斯](../../Services/Formalization/README.md#音乐拓扑斯的定义与证明)。

## 模块用途、主要声明与依赖

| 模块 | 用途与主要声明 | 依赖 | 导入 |
| --- | --- | --- | --- |
| `Topos/Denotator` | `Denotator`：以预层/Yoneda 表示坐标对象 | Mathlib CategoryTheory.Yoneda | `Math.Topos.Denotator` |
| `Topos/ModuleAddress` | `ModuleAddress`：模上的半线性仿射地址与变址 | `Denotator`、`Core.Pitch` | `Math.Topos.ModuleAddress` |
| `Topos/EmptyAddress` | `EmptyAddress.Indexed`：带系数环索引的空模、箭头及具名点拉回 | `ModuleAddress` | `Math.Topos.EmptyAddress` |
| `Topos/TimeSite` | 时间开集上的站点和音高赋值层 | `Denotator`、`Core.Pitch` | `Math.Topos.TimeSite` |
| `Topos/Forms` | `Form`、`interpret`：时间窗上的形式与层解释 | `TimeSite` | `Math.Topos.Forms` |
| `Topos/Coordination` | `Family`、`Presentation`、`Identifier.mono_iff`：坐标协调族和标识 | `Forms`、`ModuleAddress` | `Math.Topos.Coordination` |
| `Topos/CoordinationImage` | `SingleLeg` 等：协调图下标识像的恢复条件 | `Coordination` | `Math.Topos.CoordinationImage` |
| `Topos/Diagram` | `Body`、`Entry`、`Program`：形式图、引用条目和求值程序 | `CoordinationImage`、`Power` | `Math.Topos.Diagram` |
| `Topos/Power` | 内部幂对象与指数对象比较 | `Denotator`、Mathlib topos/monoidal closed | `Math.Topos.Power` |
| `Topos/TerminalPower` | 终端幂/sheaf 上的逐点构造性质 | `Forms` | `Math.Topos.TerminalPower` |
| `Topos/Descent` | `Transition`、`descent`、`unique_class`：局部坐标相容及粘合 | `Forms` | `Math.Topos.Descent` |
| `Topos/AddressWindows` | `simple_pair`、`comparison_iso`：固定地址后的时间窗积比较 | `Diagram` | `Math.Topos.AddressWindows` |
| `Topos/OrbitDescent` | `CoordinateAction`、`different_orbits`：交叠同轨、严格代表与全局轨道 | `Descent` | `Math.Topos.OrbitDescent` |
| `Topos/Recursion` | `Program.wellFounded_unique`、`Sequence.terminal`、`Duet`：依赖递归及流的终余代数 | `Diagram`、Mathlib endofunctor algebra/limits | `Math.Topos.Recursion` |
| `Topos/Basic` | 基础对象与原著定义的有限模型对照 | `Coordination` | `Math.Topos.Basic` |

表中依赖是本库直接 imports；Mathlib 依赖仅在说明核心数学基础处列出。每个单模块路径均可直接导入，源码目录和总入口见[Math 模块索引](../README.md#认知预测与局部作品)。

固定地址时，先用[标识与协调图](Coordination.lean)检查逐坐标相容，再用[标识像](CoordinationImage.lean)判断能否恢复对象。改用时间窗覆盖时，另核重叠处坐标是否一致。原文到声明的对应关系见[定义与证明对照](../../Services/Formalization/README.md#音乐拓扑斯的定义与证明)。

在 49.3 和 49.6 的对象上，阶段 53 增加两种库内构造。[AddressWindows](AddressWindows.lean) 先在小范畴的地址 `A` 取值，再取各开窗到 `F(A)` 的所有函数。`simple_pair` 比较常值预层和简单形式，`comparison_iso` 对任意两个预层成立。[OrbitDescent](OrbitDescent.lean) 允许与限制交换的群作用。二窗交叠处同轨即可选择严格相容的代表；将右窗代表固定后，左窗的两种选择能否由右窗稳定子联系，恰好决定粘合结果是否全局同轨。`different_orbits` 取全部十二音级置换为作用群。

给一段旋律换名称、换观察地址或换窗口，改变的是不同对象。49.2 核对地址映射，49.3 核对形式与标识，49.5 给出递归所需的依赖条件，49.6 讨论局部读数能否确定作品。各版本原文与声明逐条对读见[专著定义表](../../Services/Formalization/README.md#音乐拓扑斯的定义与证明)。

Mazzola，[《Mathematical Music Theory—Status Quo 2000》](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/42.htm)，收入 2004 年论文集，第 42–77 页。[稿本](http://repmus.ircam.fr/_media/mamux/documents/mazzola-status-2001.pdf) §2.2（13–15 页）给出形式空间、标识与协调图，§2.4（17–18 页）把名称、地址、形式和坐标合为具名对象。[版本对照](../../Services/Formalization/README.md#音乐拓扑斯的定义与证明)与 [Basic.lean](Basic.lean) 说明原文定义以及小地址范畴的选择。

## 按环区分的空模（49.2）

已核 [Mazzola 2002 专著《The Topos of Music》](https://doi.org/10.1007/978-3-0348-8141-8)附录 E.3 印刷第 1090–1091 页。Definition 140 给出平移与半线性映射的合成，Sorite 13 (i)–(ii) 给出由零点还原平移量与复合。第 1091 页首段在 E.3.1 之前写明 “an additional object ∅ᵣ for each ring R”，接着规定从空模 ∅ᵣ 到 S-模 N 的态射与 Hom(R,S) 双射，非空 N 到 ∅ᵣ 的态射集为空。

[EmptyAddress.Indexed](EmptyAddress.lean) 用 `Mod.empty R` 记录系数环，`fromEmpty` 同时适用于普通及空目标；`no_incoming` 排除从普通模到空模的态射。空源复合 `fromEmpty_comp` 按标量同态复合，恒等箭头取环的恒等同态。`Indexed.initial` 取初环 ℤ；`Indexed.distinct` 取 ℤ×ℤ 的两个投影，同一空点函数有两条箭头。`named_pull` 与 `forget` 描述具名点函数预层，因此保留名字、丢失点值；可表预层仍能记录标量同态。原 `Extended` 单初对象只作比较，`functorial_iff` 说明在该模型指定空值集合 E 后，普通预层 F 的限制族 F(A) → E 须与每条普通变址相容。蓝图 `thm:p4-indexed-empty`。

[第 6 章](https://doi.org/10.1007/978-3-0348-8141-8_6) §6.2.1 第 62 页脚注 19 列出整数零模选点的双射。`zeroData` 将一般零模的箭头分解为标量同态与目标点，`zeroEquiv` 由整数环的初性去掉标量选择。第 63 页图 6.9 区分升 F 与降 G，`enharmonic` 以 MIDI 编号 65 和 67 为起点，用两个仿射函数在参数 1 处得到同一 66。

## 形式版本与标识（49.3）

2002 年专著 §6.2.2 印刷第 63–64 页 Definition 3 (i)–(iv) 列出五类符号、非空名、标识及协调图。第 64 页 (iii) 给出标识方向；(iv) 的 Simple 项列单顶点可表预层，本库据此选取可表框架。[2004 年后记第 81 页](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/81.htm)使用四类，[第 82 页 Remark 2](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/82.htm)指出单点图可用于改名。[Diagram](Diagram.lean) 的 `Body.revise` 仅替换 Syn；`Entry.recover` 与 `Entry.image_iff` 沿框架同构保持原标识及其像，包括非满标识。`Program.revise_resolves` 处理已经求值的条目，保留各前驱引用与空间。`Form.interpret` 的时间窗层采用另一组构造。蓝图 `thm:p4-revision`。

## 良基递归与函子不动点（49.5）

`Program.ObjectAt` 使用 `solve` 求出的条目空间。给定同一依赖关系上构造具名对象的函数，`objects_unique` 在每个固定地址给出唯一对象族。`Named.Element` 则在每个地址上以名称和该名称对应的坐标组成依赖和，`transport_name`、`transport_natural` 逐分量使用 [restrict_naturality](Coordination.lean)。形式空间不随名称变化时，`constantEquiv` 与 [Denotator](Denotator.lean) 一一对应，`constant_name` 与 `constant_readdress` 分别给出名称和变址的相容性。

[Recursion.lean](Recursion.lean) 沿用 [Diagram.lean](Diagram.lean) 的 `Program`。`needs j i` 表示条目 `i` 需要 `j`。索引集属于 `Type 0`，允许无限；每个 `build` 对所有合法前驱输入有定义。`Program.wellFounded_unique` 用 `WellFounded.fix` 递归，`solve_resolves` 从 `checked` 得到已解引用的空间一致性。`Named.wellFounded_unique` 在固定名称的具名对象子类型上求解，地址和形式空间逐名指定。蓝图 `thm:p4-well-founded`。

Jiří Adámek，[《Free algebras and automata realizations in the language of categories》](https://dml.cz/bitstream/handle/10338.dmlcz/105583/CommentatMathUnivCarol_015-1974-4_2.pdf)，*Commentationes Mathematicae Universitatis Carolinae* 15(4)，1974，589–602，研究自由代数的构造及其收敛。这里采用可数链版本。任意范畴的对象和态射分别属于 `Type u` 与 `Type v`。`initialAlgebra` 以初对象、其迭代链的余极限余锥以及自函子保持该余极限为输入。`terminalCoalgebra` 在对偶范畴中要求相应条件。`initialIso`、`terminalIso` 在代数和余代数范畴中给出同构，结构箭头的可逆性复用 Mathlib 的 [Endofunctor.Algebra](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Endofunctor/Algebra.lean)。蓝图 `thm:p4-recursion`。

小地址范畴 `D : Type u` 对应的形式空间为 `Dᵒᵖ ⥤ Type u`。`Named.byName` 对 `String` 索引的预层族使用 [Functor.pi](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Pi/Basic.lean)，每个输出分量只依赖同名输入。`Named.initial`、`Named.terminal` 逐分量组装已有的泛性质。库内反例 `SelfReference.no_solution` 与 `multiple_solutions` 固定同一名称，在二元常值预层上直接求坐标等式；交换两值时无解，恒等时两个值都是解。此处比较单个坐标的等式解，前述泛性质比较带结构的对象。蓝图 `thm:p4-named-recursion`。

2002 年专著 §6.5 印刷第 86 页以 `Limit(Pitch,PitchSequence)` 给出单向无穷音列，指出无穷乘积满足该方程；该页另用有限或无限音列讨论不同解。[Sequence](Recursion.lean) 将纯乘积问题推广到任意索引 I、后继函数 σ 和形式空间族 P。自函子 `(FX)ᵢ = Pᵢ × X_{σ(i)}` 在预层族范畴中允许名称互相引用。`Sequence.terminal` 直接证明依赖流的终余代数泛性质，`trace_natural` 给出与变址的交换。`Duet` 用两个布尔索引交替发声，证明从任一声部开始均以两拍为周期。终性与谱例是库内推导。蓝图 `thm:p4-streams`。

## 局部作品的下降（49.6）

三拍例中两个窗口重叠一拍，第二窗的记谱整体升高半音。若直接比较，交叠音不同。先用过渡映射校正，才可以在共同坐标下比较。

`Transition` 在所有交窗上直接给出双射及其限制相容性。`Family` 记录同一窗口中各局部坐标系内与限制、过渡相容的全部读数。`cocycle_iff` 从局部读数的满射性反推三重交条件；`localEquiv` 在该条件下从任一局部坐标唯一恢复读数族。`global_iff` 的对象仅记录给定窗族覆盖部分，`realize` 另用开覆盖与公共坐标系把结论转回原层。上述两种粘合分别见 `wrong_key` 与 `corrected`。蓝图 `thm:p4-transition`。

`retitle_iff` 以字符串全体的置换给出可逆改名。给定同坐标的两件作品，交换它们的名称即可；任何置换也都保留坐标。`retitle_readdress` 说明改名与限制交换，`fits_iff_retitle` 允许对每个局部窗口独立选择置换。

[Stacks Project，Definition 6.7.1](https://stacks.math.columbia.edu/tag/006S) 给出开覆盖上截面的相容与唯一粘合。[Descent.lean](Descent.lean) 固定 [Forms.lean](Forms.lean) 解释出的时间窗层。每个局部坐标系到公共坐标系的双射在所有子窗上给定且与限制交换。`change_cut` 和 `cocycle` 由这些双射推得，`compatible_iff` 把过渡等式化成同一层里的截面相容。任意覆盖下的 `descent` 对每个整体名给出存在唯一判据。`exact_names` 另查局部名称是否都与整体名一致。`unique_class` 的等价关系只允许改名并保持坐标相同。三拍 C–E、E–G 为库内例，`inconsistent_titles` 表示两个不同的局部名无法同时作为同一作品限制后的名称。蓝图 `thm:p4-descent`。
