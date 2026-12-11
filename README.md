# Musiclib

音乐理论的**形式化**工程：把乐理中的结构写成 Lean 4 定义，把可证的命题写成定理。
目标不是乐理百科，而是有严格数学语义、可组合、可验证的形式系统。

Stage 0 已定义正频率与对数音高的群同构、音分、音高拼写、有理时值、节拍树和多声部乐谱，并证明音分与音程的相加性质。谱面交换工具可从 Lean 乐谱导出 MusicXML、MIDI 和 LilyPond，并回读文档列出的子集。[谱面交换与示例](Services/IO/README.md) · [后续阶段](PLAN.md)

## 目录

```
Musiclib/
├── Core/                 音乐数学核心语义（Lean 与 Mathlib）
│   ├── Frequency.lean    物理频率、对数音高、音分
│   ├── Pitch.lean        PitchClass (ZMod n)、SpelledPitch、Interval
│   └── Time.lean         有理时值、节拍树、Score IR
├── Math/                 五大独立理论模块
│   ├── SetTheory/        [Stage 1] 十二音集合论：Forte 224、Z-relation、六音互补
│   ├── NeoRiemannian/    [Stage 1] PLR 群、T/I 对偶、Tonnetz
│   ├── Tuning/           [Stage 2] p-limit 群、音差、最优平均律、ME 音阶
│   ├── Rhythm/           [Stage 2] 欧几里得节奏、集合铺砌、Vuza 卡农
│   ├── Geometry/         [Stage 3] Tymoczko 轨形、声部进行度量
│   └── Topos/            [探索]   Mazzola Denotators（不阻塞主线）
├── Syntax/               [Stage 4] 参数化对位、功能语法、申克分析
├── Services/             外围工程（可替换，不被数学层导入）
│   ├── Validation/       规则校验器
│   ├── Synthesis/        CertifiedScore 与 SMT/Z3 求解
│   ├── Corpus/           巴赫 371 首众赞歌审计
│   └── IO/               MusicXML / MIDI / LilyPond
├── Blueprint/            leanblueprint 蓝图源文件与网页入口
├── scripts/              本机环境脚本（共享 Mathlib 缓存）
└── Musiclib.lean         聚合导入入口
```

模块名即相对路径：`Core/Frequency.lean` 对应 `import Core.Frequency`，
命名空间为 `Musiclib.Core`。

## 构建

安装 elan 后，在仓库根目录运行 `lake build`。Lake 按 `lean-toolchain` 使用 Lean `v4.34.0`，并按 `lake-manifest.json` 获取固定版本的依赖。下游 Lean 文件可用 `import Musiclib` 导入整库。项目模块中的 `sorry` 和 `admit` 会导致构建失败。

`Core/*` 使用 Mathlib `v4.34.0` 的实对数、有限循环群和非负有理数。首次构建前可运行 `lake exe cache get Mathlib.Algebra.Order.Positive.Field Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Data.ZMod.Basic Mathlib.Data.NNRat.Defs Mathlib.GroupTheory.SpecificGroups.Dihedral Mathlib.Algebra.Group.Action.Pointwise.Finset Mathlib.Data.Fintype.Powerset Mathlib.GroupTheory.GroupAction.Quotient Mathlib.GroupTheory.Subgroup.Centralizer Mathlib.AlgebraicTopology.SimplicialComplex.Basic Mathlib.Topology.Homeomorph.Quotient Mathlib.Analysis.SpecialFunctions.Complex.Circle Mathlib.NumberTheory.Padics.PadicVal.Basic Mathlib.NumberTheory.DiophantineApproximation.Basic Mathlib.Data.Nat.Periodic Mathlib.GroupTheory.Complement Mathlib.Algebra.MonoidAlgebra.Basic Mathlib.Algebra.CharP.Algebra Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.Field.ZMod Mathlib.Data.Nat.Factorization.Induction Mathlib.Data.ZMod.Units` 下载所需编译缓存。Windows 上已有同版本共享包缓存时可运行链接脚本。[本机缓存说明](scripts/README.md)

每个 PR、`main` 推送和手动运行都会构建默认库，在独立 Lean 进程中检查 `import Musiclib`，生成蓝图网页并核对其中引用的 Lean 声明。`main` 上的检查全部通过后，GitHub Actions 将网页部署到 GitHub Pages。[在线蓝图](https://uynajgi.github.io/Musiclib/) · [蓝图构建说明](Blueprint/README.md)

## 约定

* `Services/` 只能单向依赖 `Core` / `Math` / `Syntax`；数学层不得导入服务层。
* 蓝图中的陈述必须指向真实存在的 Lean 声明；没有声明的段落标记为未完成。
* `PLAN.md` 是路线图，实现进度以本仓库代码和蓝图为准。
