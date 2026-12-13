import Math.Topos.Coordination

/-!
# Mazzola 的有址坐标与时间窗口上的音级层

## 形式、标识与协调图

定义依据 Guerino Mazzola，*Mathematical Music Theory—Status Quo 2000*，
署期 2001 年 10 月 15 日，以下按稿本印刷页码引用。
[IRCAM 原文](http://repmus.ircam.fr/_media/mamux/documents/mazzola-status-2001.pdf) ·
[同文](http://recherche.ircam.fr/equipes/repmus/mamux/documents/status.pdf)

§2.2 第 13 页以模为地址。`Mod` 的对象是有单位结合环上的左模，脚注 4 另纳入空模。
`M@N` 是从 `R` 上的 `M` 到 `S` 上的 `N` 的 diaffine 态射集。给定环同态 `R → S`，
相应的半线性映射后接 `N` 上的平移。`Mod@` 为集合值预层范畴，`@M = Hom(−, M)`，
`A@F = F(A)`。幂对象 `Ω^F` 在地址 `A` 的值为子对象集 `Sub(@A × F)`。

第 13–14 页的 `Names` 是 Unicode 字母表上的自由幺半群。协调图以有限有向多重图为底图，
顶点具名并取值于预层，边取值于自然变换。第 14–15 页 Definition 1 规定
`FORMS ⊂ Names` 排除空词，形式为 `(F, sem)`，其中 `F ∈ FORMS`。语义映射
`sem : FORMS → Types × Mono(Mod@) × Dia(Names/Mod@)` 指定类型、标识和协调图。
第 14 页写明 “domain(id(F)) = fun(F)” 和 “codomain(id(F)) = frame(F)”。
标识是从形式空间到框架的预层单态射。一般形式态射是形式空间间的自然变换，允许非单态射。

除 Simple 的空词顶点外，各顶点以已有形式名 `X` 标记，取值 `fun(X)`。
第 15 页 Definition 1 (iv) 按类型规定协调图和框架的条件。

* Simple 的唯一顶点为空词，赋可表预层 `@M`。第 18 页的 `[M]` 例子以 `@M` 为框架。
* Syn 恰有一个顶点 `G` 且无箭头，框架为 `fun(G)`。
* Power 恰有一个顶点 `G` 且无箭头，框架为 `Ω^{fun(G)}`。
* Limit 的框架为协调图的极限，投影从框架指向各顶点。离散图给出积。
* Colimit 的框架为协调图的余极限，余锥的箭头从各顶点指向框架。离散图给出余积。

§2.4 第 17–18 页的 denotator 为四元组 `(名称, A, F, c)`，依次为 Unicode 名称、
地址、形式和坐标 `c ∈ A@fun(F)`。Yoneda 对应仅作用于坐标，给出 `@A ⟶ fun(F)`。
沿 `B ⟶ A` 变址对应于用 `@B ⟶ @A` 预合成。

2002 年专著 *The Topos of Music* 仅用于章节定位。Springer 所列
[第 6 章 *Denotators*](https://doi.org/10.1007/978-3-0348-8141-8_6) 为第 47–102 页。
据[目录](http://autodidactproject.org/quote/category_theory_music_mazzola.html)，
§6.2.1、§6.2.2、§6.2.3、§6.3.1 分别起于第 61、63、66、67 页。

## 预层坐标与恢复条件

`Denotator.lean` 取小地址范畴 `C`，`FormSpace C` 为 `Cᵒᵖ ⥤ Type u`。
下文 Lean 参数 `F` 表示形式空间，`G` 表示框架。`Denotator F A` 在类型中固定空间和地址，
字段为对象名与 `Coordinate F A` 中的坐标。`coordinateEquiv` 给出 Yoneda 对应，
`Denotator.readdress_yoneda` 证明变址与预合成相符，变址保留对象名。

`ModuleAddress.Change` 记录环同态、半线性映射与平移量。通常的 `Module` 含零元，
这里未纳入空模。另设 `ModuleAddress.Named M α` 保存名称和函数 `M → α`。
`pull` 按预合成变址，满足恒等律和复合律。`differences` 证明平移量在差分中消去。
`order_matters` 在十二音级上比较移高两半音和倒影的两种次序。

`Coordination.lean` 用小范畴 `J` 索引预层图 `D : J ⥤ FormSpace C`。有限有向多重图可取
其自由范畴为 `J`。`D` 直接给出对象与态射，未要求以形式名标记顶点。
`Identifier F G` 取自然变换 `embed : F ⟶ G` 及逐地址单射条件。`Identifier.mono_iff`
证明该条件等价于 `Mono embed`，`Identifier.mono` 给出标识的单态射性质。
`Identifier.lift_iff` 证明给定框架坐标有唯一原像，当且仅当它属于该地址上的标识像。

Mazzola 与 Andreatta（2007），
[Diagrams, gestures and formulae in music](https://doi.org/10.1080/17459730601137716)，
*Journal of Mathematics and Music* 1(1)，23–46，印刷第 40 页 Fact 7.5 及前一段，
在地址模 `A` 上对各顶点的可表函子 `@ψ(x)` 求值，沿边取 `A@ψ(a)`，将集合图极限的元素
定义为该地址上的解，并将局部网络识别为这样的解。`Family.evaluated` 对任意预层图在
固定地址 `A` 上求值。`Family.sectionsEquiv` 和 `Family.limitEquiv` 把逐边相容的具名族
对应到名称与集合图极限元素。`Family.limitEquiv_π` 还原各坐标，`Family.restrict_limitEquiv_π`
证明变址后各投影给出对应坐标的限制。`Family.restrict` 满足恒等律与复合律。

`Presentation F G D` 只要求 `G` 有相容锥腿 `G ⟶ D.obj j`，未要求锥为极限锥。
`observe` 保留 denotator 的对象名，先用标识再沿锥腿取坐标，未使用形式名 `formName`。
`natural` 证明这一操作与变址交换。由 `exists_iff`，给定族有来源当且仅当存在
`y ∈ G(A)` 属于标识在 `A` 的像且各锥腿把 `y` 送到该族的相应坐标。
`realizable_restrict` 证明该条件在变址下保持。由 `unique` 和 `existsUnique_iff`，
各锥腿在整个 `G(A)` 上联合单射是保证来源至多一个的充分条件，此时上述条件刻画唯一存在。

## 时间窗口特例

`TimeSite.lean` 自选 `TimeWindow X = Opens X` 为地址范畴，以包含为态射。
`timeTopology` 采用 `Opens.grothendieckTopology`。由 `time_cover_iff`，一个筛覆盖开窗 `V`
当且仅当 `V` 中每个时刻都属于筛中某个箭头的定义域。`pitchForm_isSheaf` 与
`existsUnique_pitch_gluing` 给出音级层和粘合定理。任意目标开窗 `V` 的开覆盖上，
局部音级赋值在所有交叠时刻一致，便唯一确定 `V → PitchClass12` 的一个截面。参见
[Stacks Project, Definition 6.7.1](https://stacks.math.columbia.edu/tag/006S)。

`Forms.lean` 的 `Form` 有四个构造子，未编码形式名、标识、协调图或 Syn。
`Form.interpret` 把 `simple A` 解释为在窗口 `U` 上取全部函数 `U → A` 的层，单个赋值是截面。
`limit` 和 `colimit` 分别取层范畴的二元积、余积。`limitForm` 和 `colimitForm` 另处理
一般小图。`power` 先用 `rawPower` 逐窗取截面集的幂集，沿限制取直接像，再层化。
此构造记录局部备选截面，原文的 `Ω^F` 按预层子对象定义。对于 `pitchForm`，
`rawSum_not_sheaf` 和 `rawPower_not_sheaf` 分别用空窗的两个标签、空集与单元素集
说明空覆盖的粘合失去唯一性。积的投影、余积的注入和层化单位都与限制交换。

`unique_work` 在给定全局名称下只粘合坐标。`ThreeBeats.unique_melody` 和 `gluedPhrase`
将 C–E 与 E–G 粘合为 C–E–G，局部名称可不同。对每个局部片段，`doubledWork` 经对角映射
得到同度二重奏，`choiceWork` 把二重奏经左注入送入余积，`powerWork` 把原片段坐标组成的
单元素集经层化单位送入备选旋律层。`ModuleAddress.sample` 要求采样与模地址变换构成
交换方块，`opening` 在首两拍用移高两半音核对。`overlap_conflict` 排除 C–E 与 F–G 的粘合。
-/
