# Musiclib

Musiclib 是用 Lean 4 编写的音乐理论库。你可以用带拼写的音高和有理时值表示乐谱，在具体谱例上运行和声、对位等判据，也可以直接引用音级集合分类、律制、节奏卡农和声学等定理。每条定理的类型、量词和假设限定了它适用的谱面和模型。

[理论范围与模型条件](THEORY.md) · [阶段 54 验收](PHASE1.md#验收记录) · [蓝图导读](Blueprint/README.md) · [在线蓝图](https://uynajgi.github.io/Musiclib/) · [服务手册](Services/README.md)

[Musiclib Composer](Services/Composer/README.md) 提供 Python SDK 和命令行工具，可从主题生成乐谱、改写指定段落、查询音符来源并导出 Lean 证书。参阅[第二阶段总体规划](PHASE2.md)和[公理设计说明](Services/Composer/DESIGN.md)。

## 快速开始

工具链由 [lean-toolchain](lean-toolchain) 固定为 `leanprover/lean4:v4.34.0`。依赖和目标由 [lakefile.toml](lakefile.toml) 声明，Mathlib 固定为 `v4.34.0`。在仓库根目录准备 elan、Lean 和 Lake 后：

```sh
lake build
```

`lake build` 默认构建 `Musiclib`。首次构建可先[按导入列表获取 Mathlib 缓存](scripts/README.md#按导入列表获取-mathlib-缓存)，[提取脚本](scripts/mathlib_imports.py)从 Git 跟踪的源码中读取导入名。

在项目中的 Lean 文件里用 `import Musiclib` 导入[总入口](Musiclib.lean)，或按路径导入具体模块。模块名决定加载哪个文件，`open` 决定可以省略哪个命名空间前缀。例如：

```lean
import Core.Pitch
open Musiclib.Core

#check SpelledPitch
#check Interval.between
```

这里 `Core.Pitch` 对应 [Core/Pitch.lean](Core/Pitch.lean)。同理，`import Math.Tuning.Myhill` 导入[循环音阶定理](Math/Tuning/Myhill.lean)。

服务中的 Lean 代码另有四个构建目标，按需构建：

```sh
lake build ScoreIO ScoreValidation FiniteSynthesis ScoreTemplates
```

服务的 Python、外部程序和输入材料见[服务手册](Services/README.md)。

## 验证声明与蓝图

库的默认构建启用 `--error=hasSorry`。声明公理审计由 [scripts/audit_axioms.lean](scripts/audit_axioms.lean) 执行；输入是 Lean 模块名：

```sh
lake env lean --run scripts/audit_axioms.lean Core.Pitch Core.Time
```

这条命令检查 `Core.Pitch` 和 `Core.Time` 两个模块内的公开及私有声明，追踪传递依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。要审计整库，按 [CI 工作流](.github/workflows/ci.yml)从 Git 跟踪的文件生成 `Core`、`Math`、`Syntax` 和 `Musiclib` 的完整模块列表。CI 还单独审计服务模块 `Services.Synthesis.Templates`。

蓝图先按 [Blueprint/README.md#本地构建](Blueprint/README.md#本地构建)生成 `Blueprint/lean_decls`，再执行：

```sh
lake env lean --run scripts/check_blueprint.lean
```

审计脚本、Mathlib 缓存和证书生成的写入范围见 [scripts/README.md](scripts/README.md)。

## 模块地图

| 模块 | 入口 | 内容 | 继续阅读 |
| --- | --- | --- | --- |
| Core | [Core.lean](Core.lean) | 正频率、带拼写音高、音程、有理时值、拍树、事件、声部、总谱、延音、重奏、有限跳转规则 | [Core 手册](Core/README.md) |
| Math | [Math.lean](Math.lean) | 有限群与集合、变换网络、律制与音阶、节奏与卡农、几何与匹配、音乐拓扑斯、声学、信号、各地律制、认知与概率 | [Math 手册](Math/README.md) |
| Syntax | [Syntax.lean](Syntax.lean) | 和声语法与配音、对位与复调、旋律与曲式、申克与 GTTM 归约、历史记谱、各地传统、乐器、风格与媒体 | [Syntax 手册](Syntax/README.md) |
| Services | [lakefile.toml](lakefile.toml) 中的独立目标 | MusicXML/JSON 交换、规则校验、有限域配写、音频与媒体、固定语料、形式化论文审阅 | [Services 手册](Services/README.md) |

`import Musiclib` 导入前三组模块。服务库的导入路径按源码文件确定，例如 `ScoreIO` 的根模块为 `Services.IO.ScoreData`。

## 从一段四部终止开始

两份[四部谱](Syntax/Harmony/Score.lean)的女高音都是 B4 → C5，男低音都是 G2 → C3。只看外声部，两份谱都符合示例的完全正格终止判据。内声部有两处差异：

| 谱例 | 女低音 | 男高音 |
| --- | --- | --- |
| `authentic` | F4 → E4 | D4 → C4 |
| `wrongSeventh` | F4 → G4 | D4 → E4 |

在仓库根目录用以下内容建立 `Example.lean`，构建后运行 `lake env lean Example.lean`：

```lean
import Musiclib
open Musiclib.Syntax.Harmony Musiclib.Syntax.Harmony.Examples

#eval cadenceTask.accepts authentic
#eval cadenceTask.accepts wrongSeventh
#check inner_parts_matter
#check seventh_diagnosis
```

结果为 `true`、`false`。`inner_parts_matter` 证明外声部相同的两份谱可以有不同的整谱判定；`seventh_diagnosis` 把错误定位到女低音的 F4 → G4。具体对象在 [Syntax/EnsembleChecks.lean](Syntax/EnsembleChecks.lean) 和 [Syntax/Harmony/Score.lean](Syntax/Harmony/Score.lean)，规则来源见 [Syntax/Harmony/Sources.md](Syntax/Harmony/Sources.md)。

## 文档入口

| 查阅内容 | 入口 |
| --- | --- |
| 定理的前提与适用范围 | [按领域查结论](THEORY.md#按领域查结论) · [模型条件](THEORY.md#模型条件) · [已知反例](THEORY.md#已知反例) |
| 声明、证明步骤与文献 | [蓝图正文](Blueprint/src/content.tex) · [声明核对方法](Blueprint/README.md#读一个条目核对一个证明) · [公理审计](scripts/README.md#检查定理用了哪些公理) · [来源与证据](THEORY.md#来源与证据) |
| 谱例处理 | [交换与刻谱](Services/IO/README.md) · [对位检查](Services/Validation/README.md) · [有限域配写](Services/Synthesis/README.md) |
| 测量与复核 | [音频](Services/Audio/README.md) · [演奏视频](Services/Media/README.md) · [固定语料](Services/Corpus/README.md) · [论文命题](Services/Formalization/README.md) |
| [第一阶段研究与验收记录](PHASE1.md) | [阶段 0–5](PHASE1.md#v1) · [6–11](PHASE1.md#v2) · [12–22](PHASE1.md#v3) · [23–52](PHASE1.md#v4) · [53](PHASE1.md#v5) · [54](PHASE1.md#v6) |
| 阶段计划 | [第一阶段乐理形式化](PHASE1.md) · [第二阶段程序化作曲](PHASE2.md) · [第三阶段音乐生成 AI 训练与测评](PHASE3.md) |
