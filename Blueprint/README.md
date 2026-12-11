# Musiclib 蓝图

`src/content.tex` 按 `PLAN.md` 的 Stage 0–5 分为六章。`src/web.tex` 为网页入口，plasTeX 使用 leanblueprint 插件生成 HTML 和依赖图。[在线阅读](https://uynajgi.github.io/Musiclib/)

| 章节 | 陈述与证据 |
| --- | --- |
| 0 · 核心语义与谱面交换 | 频率、音分、拼写、节拍树及多声部乐谱，附谱面交换与实际渲染的入口。[IO](../Services/IO/README.md) |
| 1 · 十二音集合与新黎曼理论 | 224 个 T/I 集合类、音程向量、六音互补与音列组合性。PLR 与 T/I 互为中央化子，Tonnetz 的三角形粘合实现同胚于环面。[集合论](../Math/SetTheory) · [新黎曼理论](../Math/NeoRiemannian) |
| 2 · 律制、音阶与节奏 | 素指数音程群、有序纯律音阶及其 19-EDO 映像，最大均匀性与五声、七声分类。经典 Bjorklund 分组证明涉及原始字的循环相位。Vuza 最小正阶 72 由显式例子、互素伸缩、差值 gcd 类与 1–71 阶有限证书合得。六种算术形状覆盖所有排除阶，其他 `n > 1` 均可构造两个非平凡无周期因子。[全阶双向分类](../Math/Rhythm/Classification.lean) · [JustScale](../Math/Tuning/JustScale.lean) · [Bjorklund](../Math/Rhythm/Bjorklund.lean) · [证书生成器](../scripts/vuza_certificates.py) |
| 3 · 和弦几何与音乐拓扑斯 | 匹配距离、测地线、莫比乌斯带与 `Atlas.chord_atlas` 的相容开图册。有址 denotator 的 Yoneda 对应及音级层在时间窗口上的唯一粘合。[开图册](../Math/Geometry/Atlas.lean) · [Topos](../Math/Topos/Basic.lean) |
| 4 · 对位、结构语法与可证作曲 | 五类练习和两种自由定时剖面的硬约束与软罚分，固定大调功能派生的中心和弦，单旋律申克归约保持结构音与音序。服务提供独立校验和 Z3 第一类合成证书。[功能语法](../Syntax/Functional.lean) · [申克归约](../Syntax/Schenker.lean) · [校验](../Services/Validation/README.md) · [合成](../Services/Synthesis/README.md) |
| 5 · 固定语料审计与论文形式化 | 固定版本的 371 个编号、350 份源谱与 2,230 对人声。硬软性质取决于所选谓词和语料，三张 CSV 与六处谱面定位可复验。四音集合论文示例保存独立的内核核验与人工语义记录，人工状态为 `pending`。[审计](../Services/Corpus/audit/README.md) · [论文工作流](../Services/Formalization/README.md) |

## 本地构建

从仓库根目录运行 `lake build`。准备 Python 3.12 和 Graphviz。Ubuntu 可用 `sudo apt-get install graphviz libgraphviz-dev` 安装 Graphviz 及其开发文件。激活 Python 虚拟环境后，在仓库根目录执行以下命令。

```sh
python -m pip install -r Blueprint/requirements.txt
cd Blueprint/src
plastex -c plastex.cfg web.tex
cd ../..
lake env lean --run scripts/check_blueprint.lean
```

网页入口在 `Blueprint/web/index.html`。在仓库根目录运行 `python -m http.server --directory Blueprint/web` 后，可在浏览器打开 `http://localhost:8000/`。

## 声明与引用

数学陈述用 `\lean{...}` 列出 `import Musiclib` 可见的完整声明名，用 `\uses{...}` 引用蓝图标签，用 `\leanok` 标记形式化条目。服务的 CLI、CSV、论文候选及人工语义记录以复验入口链接给出。

每次渲染都会从正文生成 `Blueprint/lean_decls`。`scripts/check_blueprint.lean` 从公共导入逐项查名，并用 `Lean.collectAxioms` 遍历传递依赖。未知名称、空清单或 `sorryAx` 依赖均会使检查失败。CI 还从 `import Musiclib` 显式查询 `exists_vuza_iff_not_goodShape` 与 `least_vuza_order`，核对分类两侧的实例，并检查所有稳定模块声明的传递公理，运行 `python scripts/vuza_certificates.py` 后要求 `Math/Rhythm/Minimum.lean` 没有差异。[声明检查器](../scripts/check_blueprint.lean) · [CI 工作流](../.github/workflows/ci.yml)
