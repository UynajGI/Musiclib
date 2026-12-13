# 递归形式与开窗上的局部作品

Mazzola，[《Mathematical Music Theory—Status Quo 2000》](https://www.epos.uni-osnabrueck.de/books/m/ma_nl004/pages/42.htm)，收入 2004 年论文集，第 42–77 页。[稿本](http://repmus.ircam.fr/_media/mamux/documents/mazzola-status-2001.pdf) §2.2（13–15 页）给出形式空间、标识与协调图，§2.4（17–18 页）把名称、地址、形式和坐标合为具名对象。[版本对照](../../Services/Formalization/README.md#音乐拓扑斯的定义与证明)与 [Basic.lean](Basic.lean) 说明原文定义以及小地址范畴的选择。

## 良基递归与函子不动点（49.5）

`Program.ObjectAt` 使用 `solve` 求出的条目空间。给定同一依赖关系上构造具名对象的函数，`objects_unique` 在每个固定地址给出唯一对象族。`Named.Element` 则在每个地址上以名称和该名称对应的坐标组成依赖和，`transport_name`、`transport_natural` 逐分量使用 [restrict_naturality](Coordination.lean)。形式空间不随名称变化时，`constantEquiv` 与 [Denotator](Denotator.lean) 一一对应，`constant_name` 与 `constant_readdress` 分别给出名称和变址的相容性。

[Recursion.lean](Recursion.lean) 沿用 [Diagram.lean](Diagram.lean) 的 `Program`。`needs j i` 表示条目 `i` 需要 `j`。索引集属于 `Type 0`，允许无限；每个 `build` 对所有合法前驱输入有定义。`Program.wellFounded_unique` 用 `WellFounded.fix` 递归，`solve_resolves` 从 `checked` 得到已解引用的空间一致性。`Named.wellFounded_unique` 在固定名称的具名对象子类型上求解，地址和形式空间逐名指定。蓝图 `thm:p4-well-founded`。

Jiří Adámek，[《Free algebras and automata realizations in the language of categories》](https://dml.cz/bitstream/handle/10338.dmlcz/105583/CommentatMathUnivCarol_015-1974-4_2.pdf)，*Commentationes Mathematicae Universitatis Carolinae* 15(4)，1974，589–602，研究自由代数的构造及其收敛。这里采用可数链版本。任意范畴的对象和态射分别属于 `Type u` 与 `Type v`。`initialAlgebra` 以初对象、其迭代链的余极限余锥以及自函子保持该余极限为输入。`terminalCoalgebra` 在对偶范畴中要求相应条件。`initialIso`、`terminalIso` 在代数和余代数范畴中给出同构，结构箭头的可逆性复用 Mathlib 的 [Endofunctor.Algebra](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Endofunctor/Algebra.lean)。蓝图 `thm:p4-recursion`。

小地址范畴 `D : Type u` 对应的形式空间为 `Dᵒᵖ ⥤ Type u`。`Named.byName` 对 `String` 索引的预层族使用 [Functor.pi](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/CategoryTheory/Pi/Basic.lean)，每个输出分量只依赖同名输入。`Named.initial`、`Named.terminal` 逐分量组装已有的泛性质。库内反例 `SelfReference.no_solution` 与 `multiple_solutions` 固定同一名称，在二元常值预层上直接求坐标等式；交换两值时无解，恒等时两个值都是解。此处比较单个坐标的等式解，前述泛性质比较带结构的对象。蓝图 `thm:p4-named-recursion`。

## 局部作品的下降（49.6）

`retitle_iff` 以字符串全体的置换给出可逆改名。给定同坐标的两件作品，交换它们的名称即可；任何置换也都保留坐标。`retitle_readdress` 说明改名与限制交换，`fits_iff_retitle` 允许对每个局部窗口独立选择置换。

[Stacks Project，Definition 6.7.1](https://stacks.math.columbia.edu/tag/006S) 给出开覆盖上截面的相容与唯一粘合。[Descent.lean](Descent.lean) 固定 [Forms.lean](Forms.lean) 解释出的时间窗层。每个局部坐标系到公共坐标系的双射在所有子窗上给定且与限制交换。`change_cut` 和 `cocycle` 由这些双射推得，`compatible_iff` 把过渡等式化成同一层里的截面相容。任意覆盖下的 `descent` 对每个整体名给出存在唯一判据。`exact_names` 另查局部名称是否都与整体名一致。`unique_class` 的等价关系只允许改名并保持坐标相同。三拍 C–E、E–G 为库内例，`inconsistent_titles` 表示两个不同的局部名无法同时作为同一作品限制后的名称。蓝图 `thm:p4-descent`。
