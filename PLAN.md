# 《Musiclib 3.0：严谨且雄心勃勃的终极实施计划》

**核心定位**：构建一套**具有严格数学语义、可组合、可验证的音乐理论形式系统**（而非松散的乐理百科）。

## 一、 总体架构：星型解耦（取代线性依赖塔）

将整个工程拆分为**数学内核**、**五大独立理论模块**与**外围工程服务**，确保纯数学证明完全不依赖外部 IO 或 AI 框架：

Plaintext

```
                        [ 外围服务层（不阻塞数学证明） ]
       Validation (验证器) | Synthesis (SMT作曲机) | Corpus (语料审计) | IO (MusicXML/MIDI/Widget)
                                       ▲
                                       │ 调用
       ┌───────────────┬───────────────┼───────────────┬───────────────┐
       ▼               ▼               ▼               ▼               ▼
  [Tuning & Scale] [Rhythm & Tiling] [Harmony & Set] [Music Geometry] [Counterpoint & Syntax]
   律制数论与音阶      节奏与群铺砌      集合论与新黎曼     轨形与拓扑斯       参数化对位与语法
       └───────────────┴───────────────┼───────────────┴───────────────┘
                                       ▼
                        [ Core：音乐数学核心语义层 ]
             Frequency · Pitch · SpelledPitch · Interval · Time · Score IR
```

## 二、 六大阶段实施路线图

### Stage 0：核心语义层与并行基建（Core & Blueprint）

- **数学核心对象**：
  - 严格分离物理频率 $(\mathbb{R}_{>0}, \times)$、对数音高 $(\mathbb{R}, +)$、音高类 $\mathbb{Z}_n$ 与独立记谱拼写 `SpelledPitch`（精确区分 $C\sharp$ 与 $D\flat$）。
  - 基于 $\mathbb{Q}_{\ge 0}$ 构建时间轴与嵌套节拍树，采用代数数据类型定义多声部 `Score`。
- **工程与蓝图规范**：
  - 采用正确的 `leanblueprint` 工作流：在 Lean 中先落核心定义与定理声明，通过 `\lean{...}`、`\uses{...}`、`\leanok` 维护依赖图，并用 CI 自动检查声明一致性与 `sorry` 状态。
- **独立 IO 管线（并行推进）**：
  - 遵循 `CertifiedScore → Score Data → {MusicXML, MIDI, LilyPond} → 外部合成器` 的清晰分层，双向支持导出发声与外部大师乐谱导入。

### Stage 1：破冰旗舰——十二音集合论与新黎曼代数（首战立旗）

**战略意图**：以 Mathlib4 群论基础设施最成熟的领域切入，快速交付一批无可挑剔的硬核定理，验证整套架构。

1. **十二音集合论（Pitch-Class Set Theory）**：
   - 定义二面体群 $D_{12}$（明确 $\vert{}D_{12}\vert{} = 24$）在 $\mathcal{P}(\mathbb{Z}_{12})$ 上的群作用。
   - **验收定理**：
     - `ForteClassCount`：用 Burnside 引理证明 4096 个子集（含空集与全集）在 $T/I$ 作用下恰好有 224 个轨道。
     - `IntervalVectorInvariant`：证明音程向量在 $T/I$ 作用下不变。
     - `ZRelationExists`：证明存在非 $T/I$ 等价但音程向量相同的集合类。
     - `HexachordComplementTheorem`：严格证明对任意 $\vert{}A\vert{}=6$，有 $IV(A) = IV(A^c)$；并独立建立十二音序列的 `HexachordalCombinatoriality` 模块。
2. **新黎曼理论与 Tonnetz**：
   - 在 24 个大小三和弦上定义 $P, L, R$ 对合操作，证明 $\langle P, L, R \rangle \cong D_{12}$，且与 $T/I$ 群互为**单纯传递对偶群（中心化子）**。
   - **Tonnetz 构造**：分步推进——先定义顶点、边与三角形的组合单纯复形结构，明确三条边对应的 $P/L/R$ 翻转，再在十二平均律商化下构造其几何实现并证明其同胚于环面 $T^2$。

### Stage 2：数论与组合深水区——律制、音阶与 Vuza 卡农

1. **律制数论与音差群**：
   - 严格定义 $p$-limit 纯律乘法群 $J_p \cong \mathbb{Z}^{\pi(p)}$，区分“音程群”、“纯律音阶”与“调律方案”。
   - 以 $3^m \neq 2^n$ 为底层引理，将毕达哥拉斯音差 $\kappa_P = 3^{12}/2^{19}$、普通音差 $\kappa_S = 81/80$ 及 Schisma $\kappa_P / \kappa_S = 32805/32768$ 定义为频率比群元素。
   - **最优平均律逼近**：显式定义加权误差目标 $E_n = w_5 \vert{}\epsilon_5(n)\vert{}^2 + w_3 \vert{}\epsilon_3(n)\vert{}^2$，结合 Mathlib 连分数理论，在给定权重区间下严格证明 12、31、53 等平均律的局部最优性（并刻画 19-TET 在中全音律体系中的代数地位）。
2. **音阶组合学（Clough-Myerson 理论）**：
   - 拆分并依次证明：最大均匀性（ME）定义 → Myhill 性质定义 → 非退化 ME 音阶蕴含 Myhill 性质 → Well-formed scales 刻画 → 在明确等价关系（移调/倒影）下的自然大调与五声音阶分类定理。
3. **节奏组合数学与 Vuza 卡农**：
   - 定义欧几里得节奏集合 $E(k, n) \subseteq \mathbb{Z}_n$，独立证明 Bjorklund 算法输出满足最大均匀性，从而建立节奏与音阶的精确数学对应。
   - **Vuza 节奏卡农**：形式化有限循环群的**集合铺砌** $A \oplus B = \mathbb{Z}_n$（唯一表示且 $A, B$ 均无非平凡平移周期子群），结合 Hajós/Sands 群分解理论，证明最小 Vuza 卡农存在于 $n = 72$。

### Stage 3：几何与拓扑高峰——Tymoczko 轨形与远期探索

- **Tymoczko 音乐几何（高阶原创核心）**：
  - 由于 Mathlib4 尚无成熟 Orbifold 库，本模块将**自主构建** $\mathbb{T}^n / S_n$ 的轨形结构：显式刻画固定点、稳定子群、奇异边界与局部模型（如双音和弦空间的莫比乌斯带结构）。
  - 严格定义基于 $L^1 / L^2$ 范数的声部进行度量 $d(X, Y) = \min_{\sigma \in S_n, k \in \mathbb{Z}^n} \Vert{}x - \sigma(y + 12k)\Vert{}$，分离“最优声部匹配”、“商空间测地线”与“音乐审美评价”。
- **远期研究轨道（Mazzola 音乐拓扑斯）**：
  - 作为独立的前沿研究分支保留，专门攻克 Denotators 的范畴论定义、Grothendieck 拓扑构造与层粘合条件，不阻塞主线进度。

### Stage 4：参数化对位、结构语法与可证作曲

1. **参数化对位规则引擎**：
   - 定义 `structure CounterpointRuleSet` 与 `ValidCounterpoint (rules : CounterpointRuleSet) (cf cp : Voice) : Prop`，支持 Fux 五类对位法、帕莱斯特里纳风格及自定义规则集，并引入软约束惩罚函数 $\operatorname{Score}(cp) = \sum w_i \operatorname{Violation}_i(cp)$。
2. **多层次音乐语法与申克分析**：
   - 不局限于纯 CFG，采用 **音乐 AST + 递归功能语法（Rohrmeier/GTTM）+ 属性约束 + 申克树重写系统**，将乐段的和声与延展分析表示为可类型检查的归约证明项。
3. **验证与合成彻底分离**：
   - `Validation`：纯内核可验证的规则检查器。
   - `Synthesis`：对接外部 SMT/Z3 求解器搜索解空间，回传 Lean 内核构造 `structure CertifiedScore (rules : RuleSet)`，实现真正携带数学证明的作曲机。

### Stage 5：实证音乐学审计与 AI 协同生态

1. **巴赫 371 首众赞歌经验性审计**：
   - 定位为**形式化规则体系的实证压力测试**。批量导入 MusicXML，精确统计巴赫在不同 `CounterpointRuleSet` 下的违规分布与反例，反向迭代出区分“绝对硬约束”与“巴赫风格软偏好”的完备公理集。
2. **AI 辅助形式化（AI-Assisted Formalization）**：
   - 搭建 LLM + Lean 4 协同工作流，辅助提取 *Journal of Mathematics and Music* 经典论文的定义与证明草图，由人类与 Lean 内核共同把关语义等价性与证明完备性。

## 三、 更新后的仓库目录结构

Plaintext

```
Musiclib/
├── Blueprint/                  -- leanblueprint 依赖图与 LaTeX 蓝图
├── Core/                       -- Core 仅依赖 Mathlib4，不依赖其他学科 Library、IO、AI 或外围工程服务。
│   ├── Frequency.lean          -- 物理频率与对数音高
│   ├── Pitch.lean              -- PitchClass (ZMod n) 与 SpelledPitch
│   ├── Time.lean               -- 有理时值、节拍树与代数 Score IR
├── Math/                       -- 五大独立数学理论模块
│   ├── SetTheory/              -- [Stage 1] Forte 224、Z-relation、六音互补
│   ├── NeoRiemannian/          -- [Stage 1] PLR 群、T/I 对偶、Tonnetz
│   ├── Tuning/                 -- [Stage 2] p-limit 群、音差、最优平均律、ME 音阶
│   ├── Rhythm/                 -- [Stage 2] 欧几里得节奏、集合铺砌与 Vuza 卡农
│   ├── Geometry/               -- [Stage 3] Tymoczko 轨形、奇异边界与声部进行度量
│   └── Topos/                  -- [探索轨道] Mazzola Denotators 与层理论
├── Syntax/                     -- [Stage 4] 参数化对位与结构分析
│   ├── RuleSet.lean            -- CounterpointRuleSet 与硬/软约束抽象
│   ├── Species.lean            -- Fux 五类对位法实例化
│   ├── Functional.lean         -- 音乐 AST + 调性功能递归语法
│   └── Schenker.lean           -- 申克延展与树重写归约
├── Services/                   -- 外围工程服务（可随时替换，不影响 Math）
│   ├── Validation/             -- 规则校验器
│   ├── Synthesis/              -- CertifiedScore 与 SMT/Z3 作曲求解器
│   ├── Corpus/                 -- 巴赫 371 首众赞歌经验性审计
│   └── IO/                     -- MusicXML / MIDI / LilyPond 编解码与 DSL
```

