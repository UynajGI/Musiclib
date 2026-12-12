import Math.Topos.Coordination

/-!
# Mazzola 的有址坐标与时间片上的音级层

## 文献中的地址与形式

Guerino Mazzola 在 *Mathematical Music Theory—Status Quo 2000*（2001 年 10 月 15 日稿）
§2.2 以模为地址，以 diaffine 映射为态射。该节 Definition 1 为形式指定名称、类型、
identifier 和 coordinator，并用 `fun(F)` 表示其预层空间。§2.4 将具名 denotator 的坐标
写作 `c ∈ A@fun(F)`，并用 Yoneda 引理将其识别为 `@A ⟶ fun(F)`。
[原文 §§2.2、2.4](https://recherche.ircam.fr/equipes/repmus/mamux/documents/status.pdf) ·
[专著 *The Topos of Music* 第 6 章 *Denotators*（2002）](https://doi.org/10.1007/978-3-0348-8141-8_6)

[合著论文](https://doi.org/10.1080/17459730601137716)第 20 页以 `A` 为地址，
逐顶点取 `A@ψ(x)`。下文 `Family` 在固定地址逐顶点取坐标，另以每条边检查相容性。
2001 年稿的物理页序、原标识方向和各类形式的完整条件待逐页核对。

`Denotator.lean` 抽取这一坐标层。给定小范畴 `C`、地址 `A : C` 和预层 `F : FormSpace C`，
`Denotator F A` 记录名字与 `F(A)` 中的坐标；`coordinateEquiv` 给出上述 Yoneda 对应。
`Denotator.readdress_yoneda` 把沿 `B ⟶ A` 的变址与可表预层态射的预合成联系起来。
这里以预层空间为形式参数。`Forms.lean` 和 `Coordination.lean` 分别处理组合构造、
标识和协调图，形式名称与具名对象的名称分开。

`ModuleAddress.lean` 沿用上述模地址，取环同态、相应半线性部分和平移量。
模上的具名函数按预合成变址，证明恒等律、复合律及平移量在差分中消去。
整数到十二音级的例子先取模并移高两个半音，再按七半音的常数项作倒影。
`Coordination.lean` 将协调图解释为小范畴到预层范畴的函子。`Family` 在每个节点
取坐标，要求每条边的自然变换把起点坐标送到终点。`Identifier` 采用逐地址单射
的自然变换，`lift_iff` 刻画有唯一原像的条件。两者均可沿地址态射限制。
`Presentation` 处理带相容投影的情形。`observe` 先经标识再沿各投影取得具名坐标族。
`natural` 证明先变址与先取坐标族相容。由 `unique`，在各投影联合区分坐标的附加条件下，
相同的具名坐标族来自至多一个具名对象。`exists_iff` 给出存在的充要条件，即标识的像中有
能投影成给定族的坐标。`realizable_restrict` 证明此条件在变址下保持。
`existsUnique_iff` 在投影联合区分的前提下把它提升到唯一存在。
积的两个投影、余积的两支注入与幂的层化单位分别由自然性保持。`ModuleAddress.sample`
要求采样映射与地址变化构成交换方块，`opening` 在首两拍用移高两半音核对。

## 本库选择的 site

`TimeSite.lean` 以拓扑时间空间 `X` 的开集为地址，以包含为态射。一个筛覆盖 `U`，
当且仅当 `U` 的每个时刻都属于筛中某个箭头的定义域（`time_cover_iff`）。
`timeTopology` 复用 Mathlib 的 `Opens.grothendieckTopology`，包含极大筛、拉回稳定性
和传递性的证明。这个 site 是为乐句时间片选择的模型，与原文 §2.2 的模地址范畴不同。

在窗口 `U` 上取所有 `U → PitchClass12`。`pitchForm_isSheaf` 以 Grothendieck 拓扑表述层条件，
`existsUnique_pitch_gluing` 给出可直接使用的版本：对 `V` 的任意开覆盖，若局部音级赋值在
每个交叠时刻相等，则恰有一个 `V` 上的赋值限制到所有给定局部赋值。名字是 denotator 的
元数据，粘合的对象是音级坐标。`ThreeBeats.unique_melody` 证明 C–E 与 E–G 在共享的第二拍
上相容并唯一确定三拍的音级赋值。开覆盖的粘合条件见
[Stacks Project, Definition 6.7.1](https://stacks.math.columbia.edu/tag/006S)。
-/
