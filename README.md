# Musiclib

音乐理论的**形式化**工程：把乐理中的结构写成 Lean 4 定义，把可证的命题写成定理。
目标不是乐理百科，而是有严格数学语义、可组合、可验证的形式系统。

完整路线图见 [PLAN.md](PLAN.md)。本仓库目前只有 Stage 0 的骨架，尚无实质定义与定理。

## 目录

```
Musiclib/
├── Core/                 音乐数学核心语义（零 Mathlib 依赖）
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
├── Blueprint/            leanblueprint 蓝图（待接入）
├── scripts/              本机环境脚本（共享 Mathlib 缓存）
└── Musiclib.lean         聚合导入入口
```

模块名即相对路径：`Core/Frequency.lean` 对应 `import Core.Frequency`，
命名空间为 `Musiclib.Core`。

## 构建

需要 Lean `v4.34.0`（由 `lean-toolchain` 固定，elan 会自动匹配）。

```powershell
# 一次性：复用本机已有的 Mathlib 构建缓存
pwsh -File scripts/link_cache.ps1

lake build
```

`Math/*` 与 `Syntax/*` 依赖 Mathlib；`Core/*` 刻意不依赖任何外部库，
保证核心语义在 Mathlib 升级时不受影响。

若不做链接，`lake` 会按 `lake-manifest.json` 从 GitHub 拉取依赖并本地编译，
首次耗时很长。共享缓存的细节见 [scripts/README.md](scripts/README.md)。

## 约定

* `Services/` 只能单向依赖 `Core` / `Math` / `Syntax`；数学层不得导入服务层。
* 蓝图中的陈述必须指向真实存在的 Lean 声明；没有声明的段落标记为未完成。
* `PLAN.md` 是路线图，实现进度以本仓库代码和蓝图为准。
