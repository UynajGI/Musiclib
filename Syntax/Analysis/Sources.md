# 层次分析与音乐符号学的文献和约定

## 调性音乐生成理论

Fred Lerdahl 与 Ray Jackendoff，[*A Generative Theory of Tonal Music*](https://direct.mit.edu/books/monograph/4673/A-Generative-Theory-of-Tonal-Music)，MIT Press，1983。规则编号按[原书索引](https://doi.org/10.7551/mitpress/12513.003.0016)。规则内容对照 Hirata、Tojo 与 Hamanaka 的 [ISMIR 2007 教程](https://gttm.jp/hamanaka/wp-content/uploads/2015/12/ISMIR2007Tutorial_Slide.pdf) 及 Nicola Kietz 所录[分组和节拍规则](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/112.htm)。

- `Grouping` 模块中的 `GTTM.Group` 把 GWFR 1–5 限于二分的底层分组。每个末端块至少有一个音，内部节点把两个相邻子组完整拼接。`Group.contiguous` 给出每个子组前后的谱面片段。未处理分组重叠和省略。
- `Matches` 按四分音符的有理数倍指定最小脉冲。两个声部同起同止，允许在和弦之间休止。两条 `timeline` 分别核对起音、时值与拼写，根音取分析者提供的十二平均律音级。`BoundaryCue` 按四音窗口记录 GPR 2a、2b、3a、3d 的局部证据。谱例中第二、第三个和弦之间有一拍休止。
- `Meter` 取零相位、固定层数、每层全段等距的二分或三分网格，覆盖 MWFR 1–4 的规则节拍情形。`strong_iff` 给出最高层拍点与步长整除的等价关系。`StressedLonger` 是 MPR 5a 的两音比较。分组和强拍偏好可相互冲突，模型保留各自的判断。

`Reduction` 模块对照 [Kietz 第 113 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/113.htm)、[第 114 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/114.htm)、[第 115 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/115.htm) 和[第 116 页](https://www.epos.uni-osnabrueck.de/books/k/kien_00/pages/116.htm)。

- `segments` 保留每一个组，在末端块内按各层拍点切分半开区间，只记落在区间内的起音。`TimeSpan` 要求每个得到的非空片段在树中出现，允许二叉细分。这个约定选取 TSSR 1 和 2 的常规则，不处理跨拍的增广时间跨度。`MusicTree` 实现 TSRWFR 1、2、3a 的单事件普通归约。`PrefersMeter` 把 TSRPR 1 单独应用到每个子树，要求选中的主音达到该段最强拍级。
- `branches` 从另一棵树导出依附边。`head_and_children` 证明根与各边从属音恰好重排原事件。`connection` 依 PRWFR 2 按根音、低声部与旋律的相同程度区分强延长、弱延长和进行。`Projective` 逐边检查 PRWFR 4 对内部事件父节点的约束。`Branch.stability` 只取 PRPR 3 的分支方向排序。`importance` 统计事件在时间跨度树中担当主音的节点数，`PrefersSpan` 用这一计数具体化 PRPR 1，数值由模型约定。
- 同一休止谱例的两棵树保留相同的原音符和首尾次序。延长树让 G–D 直接依附起始 C–E，时间跨度树让 G–D 与末尾 C–C 组成一组。交换树的用途会漏掉这一组。

文中未标出处的短谱例均为自拟例。形式证明检验给定分析及规则的推论，听者的判断分布需要独立的实验数据。
