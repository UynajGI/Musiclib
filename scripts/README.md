# 构建缓存、证明审计与证书生成

[库入口与导入示例](../README.md) · [理论手册](../THEORY.md) · [证明蓝图](../Blueprint/README.md) · [CI 工作流](../.github/workflows/ci.yml)

以下命令从仓库根目录执行。编译和审计使用匹配 [Lean 工具链](../lean-toolchain) 与 [Mathlib 版本](../lakefile.toml)的构建环境。工作流先获取缓存并构建 `Musiclib`，再审计模块、验证证书和渲染蓝图。

## 选择检查范围

| 需要核对的结果 | 操作 | 通过条件 |
| --- | --- | --- |
| 声明依赖的公理 | [按定义所在模块审计](#检查定理用了哪些公理) | 所有选中声明的传递公理依赖均在允许列表中。 |
| 网页的 Lean 引用 | [重新渲染并检查声明清单](#蓝图引用检查) | 清单非空，声明可从 `import Musiclib` 查询且无 `sorryAx` 依赖。 |
| Vuza 最小阶的有限枚举 | [重建证书](#核对节奏卡农证书) | 生成文件与提交一致，最小阶定理由 Lean 验证。 |
| 原谱、求解器输出或论文审阅 | [各项服务的复核步骤](../Services/README.md) | 按服务手册准备对应版本的原件、依赖和输入。 |

## 脚本与写入范围

| 脚本 | 输入 | 输出与副作用 |
| --- | --- | --- |
| [mathlib_imports.py](mathlib_imports.py) | Git 跟踪的 Lean 源文件 | 在标准输出逐行列出排序、去重后的直接 Mathlib 导入。后续缓存命令写入依赖和构建目录。 |
| [audit_axioms.lean](audit_axioms.lean) | 一个或多个已构建的模块名 | 输出声明数和模块数；遇到禁用公理时报出模块、声明及公理名。 |
| [check_blueprint.lean](check_blueprint.lean) | `Blueprint/lean_decls` 和 `Musiclib` 的导入环境 | 输出引用数或首个检查错误。 |
| [vuza_certificates.py](vuza_certificates.py) | 1–71 阶的枚举条件 | **覆盖**已跟踪的 [Math/Rhythm/Minimum.lean](../Math/Rhythm/Minimum.lean)。 |
| [link_cache.ps1](link_cache.ps1) | Windows 上已有的共享依赖目录 | 在当前检出目录建立 `.lake/packages` 目录联接。 |

## 按导入列表获取 Mathlib 缓存

[导入提取器](mathlib_imports.py) 用 `git ls-files -z '*.lean'` 枚举受跟踪的源文件，再读取工作区内容。它匹配单行 `import Mathlib.…` 和 `public import Mathlib.…`，允许行尾 `--` 注释。未跟踪文件和单独的 `import Mathlib` 不进入清单。若出现 `no Mathlib imports found`，先检查文件是否受 Git 跟踪以及导入写法。

在 Bash 4 或更高版本中运行。子 shell 将错误处理和临时文件清理限制在本次调用中。

```bash
(
  set -e
  imports=$(mktemp)
  trap 'rm -f "$imports"' EXIT
  python3 scripts/mathlib_imports.py > "$imports"
  mapfile -t modules < "$imports"
  lake exe cache get "${modules[@]}"
  lake build
)
```

缓存命令会获取指定模块及其传递依赖。也可以直接执行 `lake build`；缺少缓存的依赖由构建过程从源码编译。默认目标 `Musiclib` 包含 `Core`、`Math`、`Syntax`。服务目标另见 [Lake 配置](../lakefile.toml)。

## 检查定理用了哪些公理

构建后，将声明所在的模块名作为参数。以下命令只检查 `Core.Pitch` 与 `Core.Time` 中的声明，包括私有声明：

```sh
lake env lean --run scripts/audit_axioms.lean Core.Pitch Core.Time
```

检查器调用 `Lean.collectAxioms` 追踪每条声明的传递依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。`Musiclib.lean` 只做聚合导入，整库审计须列出定义所在的模块。

| 输出 | 含义与处理 |
| --- | --- |
| `Checked N declarations in M modules.` | `N` 是选中的声明数，`M` 是传入的模块数。 |
| `supply at least one module to audit` | 缺少模块参数，检查生成的模块列表。 |
| `no declarations found` | 所选模块合计没有声明，检查是否只传入了聚合入口。 |
| `… depends on forbidden axiom …` | 按输出中的模块、声明和公理名追查证明依赖。 |

以下 Bash 命令与 [CI 的模块选择](../.github/workflows/ci.yml)一致，覆盖 Git 跟踪的三组库源码及四个根入口：

```bash
mapfile -t modules < <(git ls-files '*.lean' | python3 -c 'import sys
from pathlib import PurePosixPath as P
for line in sys.stdin:
    p = P(line.strip())
    if p.parts[0].split(".")[0] in {"Musiclib", "Core", "Math", "Syntax"}:
        print(".".join(p.with_suffix("").parts))')
lake env lean --run scripts/audit_axioms.lean "${modules[@]}"
```

CI 的负对照中，私有定理 `hiddenDependency` 经另一个模块的 `importedDependency` 依赖 `foreignAssumption`。审计须失败且输出包含 `hiddenDependency depends on forbidden axiom foreignAssumption`。服务模块 `Services.Synthesis.Templates` 在构建服务目标后另行审计。

## 蓝图引用检查

[蓝图正文](../Blueprint/src/content.tex)和分册中的 `\lean{...}` 由渲染器写入声明清单。更新正文或分册后，先按[蓝图构建步骤](../Blueprint/README.md#本地构建)重新渲染，再在仓库根目录运行：

```sh
lake env lean --run scripts/check_blueprint.lean
```

`empty Lean declaration list` 表示清单为空；`unknown Lean declaration` 时检查完整命名空间和聚合导入；`depends on sorryAx` 时追溯该声明的证明依赖。报告统计的是蓝图列出的引用，整库声明数由[模块审计](#检查定理用了哪些公理)给出。

## 核对节奏卡农证书

[生成器](vuza_certificates.py)选择要搜索的因子和待检查的平移，生成 1–71 阶的排除证书。请在目标文件没有本地改动的独立检出目录中执行。第一条命令检查已暂存及未暂存的变动；若有输出，先保留原改动，换用干净的检出目录。

```sh
git status --short -- Math/Rhythm/Minimum.lean
```

```sh
python3 scripts/vuza_certificates.py
git diff --exit-code HEAD -- Math/Rhythm/Minimum.lean
```

文件比较检查生成结果是否可复现。Lean 验证各批证书和枚举覆盖范围，得到 [least_vuza_order](../Math/Rhythm/Minimum.lean)。任意 `n > 1` 的存在性由[分类定理](../Math/Rhythm/Classification.lean)给出，证明关系见[蓝图导读](../Blueprint/README.md#读一个条目核对一个证明)。

## Windows 上复用已经构建的 Mathlib

[link_cache.ps1](link_cache.ps1) 用 Windows 目录联接复用已有的 `.lake/packages`。默认共享目录位于仓库的父目录下。工作树布局不同时，用 `-Shared` 指定已存在且与工具链、依赖清单匹配的目录。两种调用任选其一。

```powershell
pwsh -File scripts/link_cache.ps1
pwsh -File scripts/link_cache.ps1 -Shared 'D:\Musiclib\.lake\packages'
```

脚本保留已有链接；若当前包目录为空则替换为联接，若为非空普通目录则停止。建立联接后，后续对包目录的写入会作用于共享目标。`.lake/` 由 Git 忽略，联接只在当前检出目录生效。
