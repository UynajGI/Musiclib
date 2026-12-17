# Musiclib 证明蓝图导读

从网页核对一条定理时，先读条目中的输入与假设，再把 `\lean{...}` 中的完整声明名放在 `#check` 后。用 `import Musiclib` 导入公共接口。要查定义和证明，按下表进入 [Core](../Core/README.md)、[Math](../Math/README.md) 或 [Syntax](../Syntax/README.md) 的源码索引。原文版本、页码和验收记录见各阶段计划。

[在线蓝图](https://uynajgi.github.io/Musiclib/) · [LaTeX 正文](src/content.tex) · [阶段 53](src/p5.tex) · [阶段 54](src/p6.tex) · [主页](../README.md) · [理论手册](../THEORY.md)

| 查阅任务 | 入口 |
| --- | --- |
| 从主题进入蓝图章节 | [记谱与结构](#记谱与结构) · [声音变换与演奏](#声音变换与演奏) · [整谱与观察](#整谱与观察) |
| 从蓝图声明定位当前源码 | [Core 手册](../Core/README.md) · [Math 手册](../Math/README.md) · [Syntax 手册](../Syntax/README.md) |
| 查历史任务、原著和验收 | [阶段 0–5](../PHASE1.md#v1) · [6–11](../PHASE1.md#v2) · [12–22](../PHASE1.md#v3) · [23–52 索引](../PHASE1.md#v4-index) · [53](../PHASE1.md#v5) · [54](../PHASE1.md#v6) |
| 查文献版本、假设和反例 | [来源与证据](../THEORY.md#来源与证据) · [模型条件](../THEORY.md#模型条件) · [已知反例](../THEORY.md#已知反例) · [第四版来源总表](../PHASE1.md#v4-sources) |
| 构建网页并核查声明 | [本地构建](#本地构建) · [读一个条目，核对一个证明](#读一个条目核对一个证明) · [脚本手册](../scripts/README.md) |

## 记谱与结构

| 章 | 内容和条件 | 当前入口 |
| --- | --- | --- |
| 1 | 频率、书写音高、音程、有理时值、声部与谱树；交换文件和刻谱见服务文档。 | [Core](../Core/README.md) · [IO](../Services/IO/README.md) |
| 2 | 十二音级集合按移调和倒影分类，三和弦变换及音网；分类依赖群作用和等价关系。 | [集合与变换](../Math/README.md#集合与变换) · [Forte](../Math/SetTheory/Forte.lean) · [新里曼](../Math/NeoRiemannian/Duality.lean) |
| 3 | 纯律、等分律、音阶、节奏和卡农；Vuza 最小阶为 72，对任意 `n > 1` 的存在判据见分类定理。 | [律制与音阶](../Math/README.md#律制与音阶) · [节奏与节拍](../Math/README.md#节奏与节拍) · [证书脚本](../scripts/vuza_certificates.py) |
| 4 | 和弦距离、声部匹配、循环嵌入、时间窗和局部作品粘合。 | [几何](../Math/README.md#和弦空间) · [时间窗与局部作品](../Math/Topos/Basic.lean) |
| 5 | 对位、和声树、旋律归约、发声时刻与有限候选配写。 | [句法](../Syntax/README.md) · [Validation](../Services/Validation/README.md) · [Synthesis](../Services/Synthesis/README.md) |
| 6 | 巴赫原谱审计、固定语料和论文命题复核；规则命中、来源版本与人工审阅分别记录。 | [Corpus](../Services/Corpus/README.md) · [Formalization](../Services/Formalization/README.md) |

这些章节对应[阶段 0–5](../PHASE1.md#v1)。蓝图例证的有限输入与全称定理应分别阅读，源码声明的当前范围见 [THEORY.md](../THEORY.md)。

## 声音变换与演奏

| 章 | 内容和条件 | 当前入口 |
| --- | --- | --- |
| 7 | 指定粗糙度核和窄带条件下的局部极小，并列出单分音、宽带和未对齐反例。 | [声学](../Math/README.md#声学与听觉) · [音频](../Services/Audio/README.md) |
| 8 | 广义音程系统、网络、有限移位分类、十二音列和爵士规则。 | [变换与集合](../Math/README.md#集合与变换) · [风格](../Syntax/README.md#风格与媒体) |
| 9 | 赋格、奏鸣曲、四部事件读回与归约；实际谱面的结论依赖声部身份和原事件。 | [复调](../Syntax/README.md#对位与复调) · [曲式](../Syntax/README.md#旋律与曲式) |
| 10 | 各地律制、旋法行进、周期节奏和版本对读。 | [律制](../Math/README.md#各地律制) · [传统](../Syntax/README.md#历史记谱与各地传统) |
| 11 | 拍位到演奏时间的变换、速度变化和摆动；谱面拍、秒与媒体帧使用不同单位。 | [演奏与信号](../Math/README.md#演奏与信号) · [媒体](../Services/Media/README.md) |
| 12 | 调性距离、有限分布、熵、预期和声群统计；分布支持集、评分函数和独立性按命题给定。 | [认知与概率](../Math/README.md#认知与概率) · [语料留出](../Services/Corpus/README.md) |

章节对应[阶段 6–11](../PHASE1.md#v2)。该计划保留原问题和当时模型；后续实现及条件见模块手册。

## 整谱与观察

| 章 | 内容和条件 | 当前入口 |
| --- | --- | --- |
| 13 | 四部终止、节拍、复调和多种归约；同一外声部不决定内声部规则判定。 | [整谱判据](../Syntax/EnsembleChecks.lean) · [层级分析](../Syntax/README.md#归约与分组) |
| 14 | 乐器、频谱、掩蔽和房间响应；物理量与测量条件需逐项指定。 | [乐器与配器](../Syntax/README.md#乐器与配器) · [声学资料](../Math/Sound/Sources.md) |
| 15 | 历史谱字、各地传统、风格与媒体同步；版本、调弦和时间单位各自固定。 | [传统](../Syntax/README.md#历史记谱与各地传统) · [风格与媒体](../Syntax/README.md#风格与媒体) |
| 16 | 参数重排、声群统计和有限分布下的候选选择。 | [Math](../Math/README.md) · [跨作品材料](../Syntax/StyleProfile.lean) |
| 17 | 从音级、和弦列或观察值恢复结构；唯一恢复由观察纤维上属性恒定等条件刻画。 | [观察与恢复](../Math/Observation.lean) · [功能语法](../Syntax/Language.lean) |

第 13–17 章按主题收录[阶段 12–22](../PHASE1.md#v3)与[阶段 23–52](../PHASE1.md#v4)的结果。第 17 章的分册按专题展开：[中心形成](src/p4headformation.tex)与[偏好顺序](src/p4spanpreference.tex)比较不同读法，[应钟表值](src/p4zhumeasure.tex)、[音分转换](src/p4zhucents.tex)与[半行计量](src/p4waiata.tex)说明计量单位，[跨理论比较](src/p4cross.tex)研究观察保留的属性。文献版本见[第四版清单](../PHASE1.md#本版清单)。[阶段 53](src/p5.tex)补充回跳、音阶、群上的相关与铺砌、时间窗和演奏判据；[阶段 54](src/p6.tex)补充功能和声、复调、层级分析、具名旋法及音节内装饰。

## 章节源码与资料

| 章节 | 直接核对的模块和原始资料 |
| --- | --- |
| 2–3 | [集合论](../Math/SetTheory) · [三和弦与音网](../Math/NeoRiemannian) · [纯律音阶](../Math/Tuning/JustScale.lean) · [Bjorklund 分组](../Math/Rhythm/Bjorklund.lean) |
| 4–5 | [二音空间](../Math/Geometry/Dyad.lean) · [局部图册](../Math/Geometry/Atlas.lean) · [功能语法](../Syntax/Functional.lean) · [单声部归约](../Syntax/Schenker.lean) · [双声部归约](../Syntax/TonalReduction.lean) |
| 7–8 | [粗糙度函数](../Math/Acoustics/Roughness.lean) · [窄带定理](../Math/Acoustics/Sethares.lean) · [变换网络](../Math/Transformational) · [爵士规则](../Syntax/Jazz.lean) |
| 9–10 | [赋格](../Syntax/Counterpoint/Fugue.lean) · [奏鸣曲](../Syntax/Form/Sonata.lean) · [巴赫四声部](../Syntax/BachSATB.lean) · [各地律表](../Math/Global/Sources.md) · [旋法规则](../Syntax/Global) · [原谱和录音](../Services/Corpus/audit/world/README.md) |
| 11–12 | [时间形变](../Math/Performance/Tempo.lean) · [渐强流](../Math/Performance/VectorField.lean) · [调性距离](../Math/Cognition/TPS.lean) · [熵与交叉熵](../Math/Cognition/InfoTheory.lean) |
| 13–14 | [节拍](../Math/Meter/Sources.md) · [层级分析](../Syntax/Analysis/Sources.md) · [配器](../Syntax/Instruments/Sources.md) |
| 15–16 | [东亚谱本](../Syntax/EastAsia/Sources.md) · [旋法与节奏](../Syntax/Traditions/Sources.md) · [风格](../Syntax/Styles/Sources.md) · [声群与期待](../Math/Expectation/Sources.md) · [整谱与概率](../Syntax/TheorySources.md) |

## 本地构建

[web.tex](src/web.tex) 载入[正文](src/content.tex)，正文依次引入各分册。[requirements.txt](requirements.txt) 固定 Python 依赖版本，[plastex.cfg](src/plastex.cfg) 配置网页与依赖图插件，[lean-toolchain](../lean-toolchain) 固定 Lean 版本。

使用与 [CI](../.github/workflows/ci.yml) 一致的 Python 3.12、Graphviz 和开发文件。Ubuntu 可执行 `sudo apt-get install graphviz libgraphviz-dev`。激活 Python 虚拟环境，从仓库根目录构建库，再渲染网页并核对声明：

```sh
lake build Musiclib
python -m pip install -r Blueprint/requirements.txt
(cd Blueprint/src && plastex -c plastex.cfg web.tex)
test -s Blueprint/web/index.html
lake env lean --run scripts/check_blueprint.lean
```

渲染结果应包括 `Blueprint/web/index.html`。本地预览：

```sh
python -m http.server --directory Blueprint/web
```

随后打开 `http://localhost:8000/`。CI 的发布步骤会将主分支产生的网页上传为 Pages 构件；Pull Request 不执行发布步骤。

## 读一个条目，核对一个证明

以 Vuza 卡农为例：先读 [Vuza 定义](../Math/Rhythm/Vuza.lean)，区分唯一和表示与因子无周期条件；再读[小阶排除及最小阶](../Math/Rhythm/Minimum.lean)和[任意阶分类](../Math/Rhythm/Classification.lean)。有限证书生成方法见[脚本手册](../scripts/README.md#核对节奏卡农证书)。最小阶的有限排除与任意阶存在性是不同命题。

以谱面实例为例，第 13 章终止对应[整谱题目](../Syntax/EnsembleChecks.lean)和[首页示例](../README.md#从一段四部终止开始)。语料中的规则命中则应从[巴赫审计](../Services/Corpus/audit/README.md)沿源谱、声部和时间位置复核。

蓝图中的 `\lean{...}` 是可从 `import Musiclib` 查询的完整声明名，`\uses{...}` 指向本蓝图中的依赖，`\leanok` 表示条目已形式化。它们表达不同信息：声明存在不自动表示原文覆盖或人工解释已审阅。

渲染器生成 `Blueprint/lean_decls`。 [检查器](../scripts/check_blueprint.lean)在 `import Musiclib` 的环境中验证清单非空、声明存在且不依赖 `sorryAx`。公理传递依赖的全库审计由 [audit_axioms.lean](../scripts/audit_axioms.lean) 按 Git 跟踪模块另行执行，允许公理为 `propext`、`Classical.choice`、`Quot.sound`。命令和 CI 范围见[脚本手册](../scripts/README.md#检查定理用了哪些公理)及[工作流](../.github/workflows/ci.yml)。

## 历次验收记录

| 阶段 | 验收版本与结果 |
| --- | --- |
| 23–52 | [提交 `0a37669`](../PHASE1.md#第二十五批与文献验收)；2026-12-14 在 218 的独立目录中重新渲染，3,099 条声明引用通过，清单与验收版逐字一致。同期运行[四部终止示例](../README.md#从一段四部终止开始)得到 `true`、`false`。 |
| 53 | [提交 `04a4383`](../PHASE1.md#v5)；2026-12-14 重渲染后 3,191 条声明引用通过。[p5](src/p5.tex)包含阶段证明。 |
| 54 | [提交 `e9de2ce`](../PHASE1.md#验收记录)；重渲染后全库 3,329 条引用通过，其中 [p6](src/p6.tex) 的 138 条引用全部通过。 |

各阶段统计口径和源码审计数据见对应计划。历史数字记录各次验收状态，不是当前源码的实时构建报告。
