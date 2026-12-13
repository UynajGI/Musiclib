# 读 Musiclib 的定理蓝图

打开网页里的「拼写与音高类」，可以先读 C♯4、D♭4 为什么对应同一个音级，再点 Lean 声明查看定义。依赖图上的连线表示某个结果用到了哪些前面的条目。全书十七章，前十二章对应研究阶段 0–11，接着四章从谱例出发，讨论四部写作、发声与听觉、各地谱例与风格、音乐材料的排列与概率。末章讨论从乐谱和观察值恢复结构的条件。源文件是 `src/content.tex`，网页从 `src/web.tex` 渲染。[在线阅读](https://uynajgi.github.io/Musiclib/) · [研究计划](../PLAN.md)

| 章 | 从哪个问题读起 |
| --- | --- |
| 0　音高、节拍和乐谱 | 从 440 Hz 量八度和音分，从谱上读字母、升降号与音程。三个三连音怎样占满一拍，两段多声部谱怎样按轨接续，都有相应定理。章节末尾从 Lean 乐谱转到真实的刻谱和发声。[交换与渲染](../Services/IO/README.md) |
| 1　十二音集合与三和弦 | 移调、倒影怎样把 4096 个集合分成 224 类？六音集合与补集、两列的前六音，各自满足哪种互补条件？随后把大小三和弦画成三角面，沿边读 P、L、R，并证明整个音网拼成环面。[集合论](../Math/SetTheory) · [三和弦与音网](../Math/NeoRiemannian) |
| 2　律制、音阶和节奏 | 比较纯律五声音阶与它在 19 等分律中的位置，再从音阶的最大均匀性读到 Bjorklund 分组。节奏卡农从 72 个时隙的具体例子开始。排除 1–71 用到差值的最大公约数和有限证书。对任意 `n > 1`，六族被排除，其余各阶均能构造节奏与进入时刻都无非零周期的卡农。[纯律音阶](../Math/Tuning/JustScale.lean) · [Bjorklund](../Math/Rhythm/Bjorklund.lean) · [全阶分类](../Math/Rhythm/Classification.lean) · [证书生成器](../scripts/vuza_certificates.py) |
| 3　和弦空间与局部旋律 | 为和弦的声部找移动最短的匹配。两音空间的边界由同音组成，整个空间是一条莫比乌斯带；有限多个声部都有相容的局部图。后半章讲有址坐标，以及同一拍写得一致的两段旋律如何拼接。[局部图册](../Math/Geometry/Atlas.lean) · [时间窗模型与文献](../Math/Topos/Basic.lean) |
| 4　对位、语法、归约和作曲 | 读五类对位练习、两套自由节奏规则，再比较功能树的中心和弦与申克归约留下的结构音。双声部的 3–2–1 和 I–V–I 还要核对实际发声时间。有限模板作曲给出可核查的最低罚分或无解证明。[功能语法](../Syntax/Functional.lean) · [双声部归约](../Syntax/TonalReduction.lean) · [校验](../Services/Validation/README.md) · [作曲](../Services/Synthesis/README.md) |
| 5　巴赫语料与论文实例 | 371 个编号对应 350 份源谱、2,230 对人声。R003 的平行五度能指回小节位置，三张 CSV 可重算。四音集合与第 6–11 章的七份论文候选均保留 `pending` 人工审阅表。[审计结果](../Services/Corpus/audit/README.md) · [七份论文出处与审阅](../Services/Formalization/README.md) |
| 6　频谱与粗糙度 | 两分音重合为什么能在充分窄的频带上产生严格局部极小？取正振幅的前五个谐波，同时得到八度、纯五度、纯大三度。二分音拉伸谱另给出伪八度 4 的例子。[窄带定理](../Math/Acoustics/Sethares.lean) · [合成 WAV](../Services/Audio/README.md) |
| 7　变换与爵士 | 从 GIS 还原右作用，沿 K-net 的有向路径复合标签。十二音中带非零周期的音集有 17 个移调类，梅西安七种调式各占一类。再看序列矩阵和三全音替代。[变换](../Math/Transformational) · [爵士规则](../Syntax/Jazz.lean) |
| 8　对位、曲式与四声部 | 在原对位合规且附加条件保持时检查五度处理。比较守音与守调答题、再现部副题的实际移调，再用两个巴赫片段核对四行的事件号和发声窗口。[赋格](../Syntax/Counterpoint/Fugue.lean) · [奏鸣曲](../Syntax/Form/Sonata.lean) · [实谱](../Syntax/BachSATB.lean) |
| 9　律制与乐句 | 三分损益与新法密率、Bhimpalasi 的上下行、Tihai 末音的位置、Sayr 的枢纽音、Kotekan 两部逐拍互补，各有不同的输入条件。[数据选择](../Math/Global/Sources.md) · [有向语法](../Syntax/Global) · [三库审计](../Services/Corpus/audit/world/README.md) |
| 10　演奏时间与力度 | 总时长固定且延迟非常数时，Rubato 同时包含加速和减速段。二比一 Swing 把半拍送到 2/3 拍，起音相关的渐强与它不交换。[时间形变](../Math/Performance/Tempo.lean) · [渐强流](../Math/Performance/VectorField.lean) |
| 11　距离与预期 | 在 84 个大调三和弦语境上核对五层音高空间的三角不等式。再用有限分布区分零概率事件的惊奇度和熵贡献。[调性距离](../Math/Cognition/TPS.lean) · [熵与交叉熵](../Math/Cognition/InfoTheory.lean) |
| 12　同一个终止，四条声部 | 两份外声部相同的配谱，为什么只有一份通过？接着从实际发音时间核对动机、弱起与双重赋格，再比较两棵归约树。[和声题](../Syntax/EnsembleChecks.lean) · [节拍](../Math/Meter/Sources.md) · [层次分析](../Syntax/Analysis/Sources.md) |
| 13　从总谱到听到的声音 | 从单簧管的移调、钢琴的手指跨度和踏板，读到缺失基频、掩蔽与混响时间。用截断的脉冲响应说明何时应当报告缺测。[配器](../Syntax/Instruments/Sources.md) · [声学](../Math/Sound/Sources.md) |
| 14　谱字、节奏型与风格 | 工尺谱的同一个字为什么会相差八度？三对二的两层脉冲加上钟型后，哪一拍能同时听到三声？再看行走低音、反复段落和配乐同步。[东亚](../Syntax/EastAsia/Sources.md) · [旋法与节奏](../Syntax/Traditions/Sources.md) · [风格](../Syntax/Styles/Sources.md) |
| 15　材料的排列、观察与选择 | 四个音乐参数怎样分别重排？怎样按曲数动机、按时间窗数起音？给有限候选赋予概率后，能从自由能和最低罚分两个角度刻画选择。[声群与期待](../Math/Expectation/Sources.md) · [整谱与概率](../Syntax/TheorySources.md) |
| 16　从乐谱和观察值恢复结构 | 同一键号有哪些拼写？怎样从和弦列恢复全部功能树？怎样由各坐标恢复同一地址上的原对象？[来源与命题](../PLAN4-Sources.md) · [功能树](../Syntax/Language.lean) · [观察与恢复](../Math/Observation.lean) |

## 本地构建

先在仓库根运行 `lake build`。准备 Python 3.12 和 Graphviz。Ubuntu 可用 `sudo apt-get install graphviz libgraphviz-dev` 安装 Graphviz 和开发文件。激活 Python 虚拟环境，在仓库根运行：

```sh
python -m pip install -r Blueprint/requirements.txt
cd Blueprint/src
plastex -c plastex.cfg web.tex
cd ../..
lake env lean --run scripts/check_blueprint.lean
```

plasTeX 用 leanblueprint 插件生成 `Blueprint/web/index.html` 和依赖图。在仓库根运行 `python -m http.server --directory Blueprint/web`，然后打开 `http://localhost:8000/`。

## 读一个条目，核对一个证明

`\lean{...}` 给出 `import Musiclib` 后可查询的完整名字，`\uses{...}` 指向蓝图中的定义或定理，`\leanok` 标记已形式化的条目。CLI 输出、语料计数和人工审阅各自连回服务说明，那里有产生结果的命令和输入。

渲染正文时会生成 `Blueprint/lean_decls`。检查器在公共导入中逐个查名，再用 `Lean.collectAxioms` 找出每条声明间接依赖的公理。清单为空、名字不存在或依赖 `sorryAx` 都会报错。CI 另查全部稳定模块的声明，直接导入 `exists_vuza_iff_not_goodShape`、`least_vuza_order`，核对分类两侧的例子。最后重放 `python scripts/vuza_certificates.py`，要求生成的 `Math/Rhythm/Minimum.lean` 与提交的一致。[声明检查器](../scripts/check_blueprint.lean) · [CI 工作流](../.github/workflows/ci.yml)
