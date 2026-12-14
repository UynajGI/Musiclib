# Musiclib 阶段 6–11 目标与实现对照

本稿按本地原案 `PLAN2.md` 的六个研究方向，分别记录原问题、现有结论和适用条件。原案中的目录、类型草图和拟用定理名属于设计记录。以下链接指向仓库现有模块。验收范围以各项证据为准，未另算完成比例。

| 查询内容 | 入口 |
| --- | --- |
| 共同记谱对象与前期成果 | [阶段 0–5](PLAN.md) · [Core](Core.lean) |
| 正式证明和音乐实例 | [蓝图第 7–12 章](Blueprint/README.md#声音变换与演奏) · [Math](Math.lean) · [Syntax](Syntax.lean) |
| 后来的整谱分析与原件核对 | [阶段 12–22](PLAN3.md) · [服务手册](Services/README.md) |

## 6　频谱与粗糙度

原案以 Plomp、Levelt 和 Sethares 的研究为背景，要求从分音关系说明粗糙度曲线的极小值。模型以正频率、正振幅的分音为输入，对两谱分音逐对累加。[粗糙度](Math/Acoustics/Roughness.lean)给出非负性和交换两谱时的对称性。

[谐波比定理](Math/Acoustics/Sethares.lean)要求有限非空谐波谱和充分窄的频带。给定谱内的谐波序号 i、j，频率比 i/j 是严格局部极小点。前五个谐波可同时覆盖 2、3/2 和 5/4。单分音反例说明为何需要检查谱内序号。拉伸谱的极小位置还取决于拉伸指数。[频谱变换](Math/Acoustics/Spectralism.lean)另列调制与音分量化误差。

## 7　变换、序列与爵士

| 原问题 | 判据与结果 |
| --- | --- |
| Lewin 的音程如何确定目标？ | [GIS](Math/Transformational/GIS.lean)把给定起点和音程时的唯一终点与单传递右作用联系起来。[K-net](Math/Transformational/KNet.lean)沿有向路径复合边标签，两次负同构复合得到正同构。 |
| 有非零移调周期的音集有多少？ | [有限移位](Math/Transformational/Messiaen.lean)在十二音级子集上得到 17 个移调类，去掉空集与全集余 15 类。梅西安七种调式各占一类。音列的次序另由[十二音序列](Math/Transformational/Serialism.lean)处理。 |
| 三全音替代保留哪些音？ | G7 的 B 和 F 在 D♭7 中交换三音与七音的角色。其余旋律音须重新检查。[爵士规则](Syntax/Jazz.lean)和[实际和弦标签](Syntax/Styles/ModernJazz.lean)各有自己的输入。 |

## 8　赋格、奏鸣曲与四声部归约

[赋格](Syntax/Counterpoint/Fugue.lean)按给定主题检查守音或守调答题，并以进入时间核对密接和应。可逆对位的判据须保留原谱合规等前提。[奏鸣曲](Syntax/Form/Sonata.lean)读取段落次序、调性和终止，再核对副题的实际音高与时值。只改调名无法通过移调检查。

[四声部归约](Syntax/SATB.lean)要求每个结构时刻在四个声部中都能找到同时发声的原事件。[巴赫谱例](Syntax/BachSATB.lean)保留具体位置。涉及整部作品的入口与分段争议见[四重奏与赋格](Services/Corpus/README.md#乐章与赋格)。

## 9　律制与旋法的版本条件

- [中国律学](Math/Global/Chinese.lean)按折回八度的五度连生求频率比。朱载堉应钟倍律所用的 25 位有效数字见[原数与位权](PLAN4-Zhu.md)。
- [印度音级与节拍](Math/Global/Indian.lean)选用一张 22 格音级表。Tihai 的末音落在某轮首拍与恰落在下一轮首拍，分别对应同余和等式。[拉格](Syntax/Global/Raga.lean)另写上行与下行的约束。
- [音列拼接](Math/Global/Maqam.lean)区分 24 格和 53 格近似。[旋法行进](Syntax/Global/Sayr.lean)还要求转调边和枢纽音。
- [甘美兰](Math/Global/Gamelan.lean)把实测音分序列与按掩码分声的逐拍互补分开。原表、版本与数值选择见[资料说明](Math/Global/Sources.md)。

## 10　从谱时到实奏时间

[速度模型](Math/Performance/Tempo.lean)用导数为正的可微时间变换表示演奏。若总时长保持且区间内有一点的延迟不同于起点，就能在这段演奏中分别找到加速和减速。恒等变换解释了为何需要第二项条件。

[摇摆](Math/Performance/Groove.lean)按拍分段，比例 2∶1 时原半拍移到 2/3 拍。若渐强按当前起音计算，先变换时间会影响力度。[演奏变换](Math/Performance/VectorField.lean)另列独立力度变换、运音法及其可交换条件。

## 11　调性距离与预期

[调性音高空间](Math/Cognition/TPS.lean)选十二个大调，每调七个自然三和弦。距离在这 84 个带调性语境的状态上满足三角不等式。换用其他和弦词汇时，状态集和分层规则都会变化。

[信息论](Math/Cognition/InfoTheory.lean)从有限历史估计后继事件概率。零概率事件的惊奇度为正无穷，熵贡献为零。预测模型漏掉真实分布中有正概率的事件时，交叉熵与 KL 散度为正无穷。[听者与作品留出](Services/Corpus/README.md#听者刺激和作品留出)另给实际数据和评估单位。

## 原案中的四类服务

| 服务 | 可以复核的对象 | 证据范围 |
| --- | --- | --- |
| [Audio](Services/Audio/README.md) | 分音、起音与演奏曲线 | Lean 约束请求参数，音频测量另查 WAV。 |
| [Corpus](Services/Corpus/audit/world/README.md) | WJD、Saraga 与曲牌 | 各自按标注版本、样本单位与缺件报告。 |
| [Synthesis](Services/Synthesis/README.md) | 赋格、爵士配音与 Tihai | 外部搜索返回候选，形式证书检查给定问题。 |
| [Formalization](Services/Formalization/README.md#七例独立审阅) | 论文原文、目标与证明 | 七例独立审阅保持 `pending`。 |
