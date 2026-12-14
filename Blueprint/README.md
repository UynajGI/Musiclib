# Musiclib 证明蓝图导读

[在线蓝图](https://uynajgi.github.io/Musiclib/)按定义、定理与证明依赖组织，章号从 1 开始。[正文](src/content.tex)第 1–6 章对应[阶段 0–5](../PLAN.md)，第 7–12 章对应[阶段 6–11](../PLAN2-Review.md)。第 13–17 章按谱例和问题组织，跨越[整谱与实验](../PLAN3.md)和[后续理论研究](../PLAN4.md)，章节与任务编号没有逐项对应关系。

| 查阅目的 | 入口 |
| --- | --- |
| 逐章读定理与实例 | [记谱与结构](#记谱与结构) · [声音变换与演奏](#声音变换与演奏) · [整谱与观察](#整谱与观察) |
| 从网页返回声明所在的源码 | [记谱](../Core/README.md) · [数学模型](../Math/README.md) · [句法与作品](../Syntax/README.md) |
| 对照原著版本、附加假设及反例 | [全库来源](../THEORY.md#来源与证据) · [模型条件](../THEORY.md#模型条件) · [反例](../THEORY.md#已知反例) |
| 查询阶段 23–54 的原任务 | [第四版任务编号](../PLAN4-Index.md) · [第四版文献](../PLAN4-Sources.md#本版清单) · [第五版判据与证明状态](../PLAN5.md) · [第六版命题与验收](../PLAN6.md) |
| 检查网页和声明 | [本地构建](#本地构建) · [依赖与公理](#读一个条目核对一个证明) |

## 记谱与结构

| 章 | 从哪个问题读起 |
| --- | --- |
| 1　从音高和节拍写成一张谱 | 从 440 Hz 量八度和音分，从谱上读字母、升降号与音程。三个三连音怎样占满一拍，两段多声部谱怎样按轨接续，都有相应定理。章节末尾从 Lean 乐谱转到真实的刻谱和发声。[交换与渲染](../Services/IO/README.md) |
| 2　十二音集合与三和弦之间的变换 | 移调、倒影怎样把 4096 个集合分成 224 类？六音集合与补集、两列的前六音，各自满足哪种互补条件？随后把大小三和弦画成三角面，沿边读 P、L、R，并证明整个音网拼成环面。[集合论](../Math/SetTheory) · [三和弦与音网](../Math/NeoRiemannian) |
| 3　律制、音阶与循环节奏 | 比较纯律五声音阶与它在 19 等分律中的位置，再从音阶的最大均匀性读到 Bjorklund 分组。节奏卡农从 72 个时隙的具体例子开始。排除 1–71 用到差值的最大公约数和有限证书。对任意 `n > 1`，六族被排除，其余各阶均能构造节奏与进入时刻都无非零周期的卡农。[纯律音阶](../Math/Tuning/JustScale.lean) · [Bjorklund](../Math/Rhythm/Bjorklund.lean) · [全阶分类](../Math/Rhythm/Classification.lean) · [证书生成器](../scripts/vuza_certificates.py) |
| 4　和弦之间的距离与局部旋律的拼接 | 为和弦的声部找移动最短的匹配。两音空间的边界由同音组成，整个空间是一条莫比乌斯带；有限多个声部都有相容的局部图。后半章讲有址坐标，以及同一拍写得一致的两段旋律如何拼接。[二音空间](../Math/Geometry/Dyad.lean) · [局部图册](../Math/Geometry/Atlas.lean) · [时间窗模型与文献](../Math/Topos/Basic.lean) |
| 5　检查对位、分析声部与配写旋律 | 读五类对位练习、两套自由节奏规则，再比较功能树的中心和弦与申克归约留下的结构音。双声部的 3–2–1 和 I–V–I 还要核对实际发声时间。有限模板作曲给出可核查的最低罚分或无解证明。[功能语法](../Syntax/Functional.lean) · [单声部归约](../Syntax/Schenker.lean) · [双声部归约](../Syntax/TonalReduction.lean) · [校验](../Services/Validation/README.md) · [作曲](../Services/Synthesis/README.md) |
| 6　回到巴赫的原谱与论文的原文 | 371 个编号对应 350 份源谱、2,230 对人声。R003 的平行五度能指回小节位置，三张 CSV 可重算。四音集合与阶段 6–11 的论文实例共七项，独立审阅均为 `pending`。[审计结果](../Services/Corpus/audit/README.md) · [七份论文出处与审阅](../Services/Formalization/README.md) |

## 声音、变换与演奏

| 章 | 对象、条件与例证 |
| --- | --- |
| 7　分音相遇时的粗糙度 | 两分音重合为什么能在充分窄的频带上产生严格局部极小？取正振幅的前五个谐波，同时得到八度、纯五度、纯大三度。二分音拉伸谱另给出伪八度 4 的例子。[粗糙度函数](../Math/Acoustics/Roughness.lean) · [窄带定理](../Math/Acoustics/Sethares.lean) · [合成 WAV](../Services/Audio/README.md) |
| 8　音程、网络与对称变换 | 从 GIS 还原右作用，沿 K-net 的有向路径复合标签。十二音中带非零周期的音集有 17 个移调类，梅西安七种调式各占一类。再看序列矩阵和三全音替代。[变换](../Math/Transformational) · [爵士规则](../Syntax/Jazz.lean) |
| 9　从赋格答题到四声部归约 | 在原对位合规且附加条件保持时检查五度处理。比较守音与守调答题、再现部副题的实际移调，再用两个巴赫片段核对四行的事件号和发声窗口。[赋格](../Syntax/Counterpoint/Fugue.lean) · [奏鸣曲](../Syntax/Form/Sonata.lean) · [实谱](../Syntax/BachSATB.lean) |
| 10　各地的律制、乐句与循环 | 三分损益与新法密率、Bhimpalasi 的上下行、Tihai 末音的位置、Sayr 的枢纽音、Kotekan 两部逐拍互补，各有不同的输入条件。[数据选择](../Math/Global/Sources.md) · [有向语法](../Syntax/Global) · [三库审计](../Services/Corpus/audit/world/README.md) |
| 11　把谱面时间变成演奏时间 | 总时长固定且延迟非常数时，Rubato 同时包含加速和减速段。二比一 Swing 把半拍送到 2/3 拍，起音相关的渐强与它不交换。[时间形变](../Math/Performance/Tempo.lean) · [渐强流](../Math/Performance/VectorField.lean) |
| 12　调性距离和下一音的预期 | 在 84 个大调三和弦语境上核对五层音高空间的三角不等式。再用有限分布区分零概率事件的惊奇度和熵贡献。[调性距离](../Math/Cognition/TPS.lean) · [熵与交叉熵](../Math/Cognition/InfoTheory.lean) |

## 整谱与观察

| 章 | 谱例与观察范围 |
| --- | --- |
| 13　同一个终止，四条声部 | 两份外声部相同的配谱，为什么只有一份通过？接着从实际发音时间核对动机、弱起与双重赋格，再比较两棵归约树。[和声题](../Syntax/EnsembleChecks.lean) · [节拍](../Math/Meter/Sources.md) · [层次分析](../Syntax/Analysis/Sources.md) |
| 14　从总谱到听到的声音 | 从单簧管的移调、钢琴的手指跨度和踏板，读到缺失基频、掩蔽与混响时间。用截断的脉冲响应说明何时应当报告缺测。[配器](../Syntax/Instruments/Sources.md) · [声学](../Math/Sound/Sources.md) |
| 15　谱字、节奏型与风格 | 工尺谱的同一个字为什么会相差八度？三对二的两层脉冲加上钟型后，哪一拍能同时听到三声？再看行走低音、反复段落和配乐同步。[东亚](../Syntax/EastAsia/Sources.md) · [旋法与节奏](../Syntax/Traditions/Sources.md) · [风格](../Syntax/Styles/Sources.md) |
| 16　材料的排列、观察与选择 | 四个音乐参数怎样分别重排？一个动机出现于几首作品，指定时间窗内又有多少次起音？给有限候选赋予概率后，能从自由能和最低罚分两个角度刻画选择。[跨作品计数](../Syntax/StyleProfile.lean) · [声群与期待](../Math/Expectation/Sources.md) · [整谱与概率](../Syntax/TheorySources.md) |
| 17　从乐谱和观察值恢复结构 | 同一键号有哪些拼写？怎样从和弦列恢复全部功能树？怎样由各坐标恢复同一地址上的原对象？[来源与命题](../PLAN4-Sources.md) · [功能树](../Syntax/Language.lean) · [观察与恢复](../Math/Observation.lean) |

第 17 章在主文件中依次引入 34 份分册。若关注同一谱例的多种读法，可从[中心形成](src/p4headformation.tex)和[偏好顺序](src/p4spanpreference.tex)对读。若关注史料的计量单位，可比较[应钟表值](src/p4zhumeasure.tex)、[音分转换](src/p4zhucents.tex)与[半行计量](src/p4waiata.tex)。[跨理论比较](src/p4cross.tex)讨论哪些属性可从结果恢复。[阶段 53](src/p5.tex)补充回跳、音阶、群上的相关和铺砌、时间窗、乐句及演奏判据。[阶段 54](src/p6.tex)从功能和声和复调进入中断与偏好次序，再比较具名旋法、周期落音和音节内的旋律变化。

## 本地构建

[排版入口](src/web.tex)载入正文，再由正文载入各分册。先在仓库根运行 `lake build`。准备 Python 3.12 和 Graphviz。Ubuntu 可用 `sudo apt-get install graphviz libgraphviz-dev` 安装 Graphviz 和开发文件。激活 Python 虚拟环境，在仓库根运行：

```sh
python -m pip install -r Blueprint/requirements.txt
cd Blueprint/src
plastex -c plastex.cfg web.tex
cd ../..
lake env lean --run scripts/check_blueprint.lean
```

plasTeX 用 leanblueprint 插件生成 `Blueprint/web/index.html` 和依赖图。在仓库根运行 `python -m http.server --directory Blueprint/web`，然后打开 `http://localhost:8000/`。

## 读一个条目，核对一个证明

以第 3 章的节奏卡农为例。先在[定义和实例](../Math/Rhythm/Vuza.lean)核对两个因子和非周期条件，再查[最小阶](../Math/Rhythm/Minimum.lean)和[全阶分类](../Math/Rhythm/Classification.lean)。最小阶的有限排除证书与一般阶数的分类定理分别有自己的依赖。证明所用中间结果按[构造和排除](../Math/README.md#节奏与节拍)列出。

第 6 章的语料统计则从[巴赫审计](../Services/Corpus/audit/README.md)按源谱和时刻返回输入。第 13 章的四部终止可直接运行[首页示例](../README.md#从一段四部终止开始)，也可读[整谱题目](../Syntax/EnsembleChecks.lean)中两份谱的具体定义。两种核查需要的外部材料不同。

`\lean{...}` 给出 `import Musiclib` 后可查询的完整名字，`\uses{...}` 指向蓝图中的定义或定理，`\leanok` 标记已形式化的条目。CLI 输出、语料计数和人工审阅各自连回服务说明，那里有产生结果的命令和输入。

渲染正文时会生成 `Blueprint/lean_decls`。检查器在公共导入中逐个查名，再用 `Lean.collectAxioms` 找出每条声明间接依赖的公理。清单为空、名字不存在或依赖 `sorryAx` 都会报错。正文和分册有些条目绑定了声明，条目内未写 `\leanok`。判断证明状态时查声明及其公理；适用范围见[模型条件](../THEORY.md#模型条件)。

CI 另查全部稳定模块的声明，直接导入 `exists_vuza_iff_not_goodShape`、`least_vuza_order`，核对分类两侧的例子。最后重放 `python scripts/vuza_certificates.py`，要求生成的 `Math/Rhythm/Minimum.lean` 与提交的一致。[声明检查器](../scripts/check_blueprint.lean) · [CI 工作流](../.github/workflows/ci.yml)

[阶段验收](../PLAN4.md#第二十五批与文献验收)采用提交 `0a37669` 的源码与蓝图。2026-12-14 在 218 的独立目录重新渲染修订稿，使用该版已构建的模块核查 3,099 处声明引用。检查通过，生成的声明清单与验收版逐字一致。[首页四部终止示例](../README.md#从一段四部终止开始)在同一环境输出 `true`、`false`。

[阶段 53](../PLAN5.md) 的验收提交 `04a4383` 在 218 重新渲染后通过 3,191 条声明引用检查。[第五版蓝图](src/p5.tex)分别给出三阶配对、测试代数上的卷积比较和紧群三阶相关重构的证明。

[阶段 54](../PLAN6.md#验收记录) 的验收提交 `e9de2ce` 在 218 重新渲染后，全库 3,329 条 Lean 声明引用均通过检查，其中包括[第六版蓝图](src/p6.tex)的全部 138 条引用。
