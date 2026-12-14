# 构建缓存、证明审计与证书生成

从仓库根执行命令。需要 Lean、Lake 或编译缓存的步骤在构建环境执行。只读[全库手册](../THEORY.md)和查找源码时无需生成缓存。

## 选择检查范围

| 问题 | 检查对象 | 结果如何解释 |
| --- | --- | --- |
| 一条声明用了哪些公理？ | 输入定义该声明的模块名，见[公理审计](#检查定理用了哪些公理)。 | 参数只选了两个模块时，报告覆盖这两个模块中的声明及其传递公理依赖。 |
| 蓝图里的名字是否可用？ | 先从[蓝图正文](../Blueprint/src/content.tex)渲染出声明清单，再查 `import Musiclib` 后的环境。 | 缺失名称或 `sorryAx` 会使检查失败。未在网页引用的模块另由整库审计覆盖。 |
| 排除小阶 Vuza 卡农的枚举能否重建？ | 生成后比较 [Minimum.lean](../Math/Rhythm/Minimum.lean)，再核对该模块的证明。 | 文件一致性、证明正确性和[任意阶分类](../Math/Rhythm/Classification.lean)分别核查。 |
| 原谱、外部求解或论文审阅是否可复现？ | 按[服务手册](../Services/README.md)准备输入文件与指定版本。 | 语料、音频、原件和人工意见有各自的检查步骤。 |

## 脚本与写入范围

| 目的 | 输入与结果 | 写入范围 |
| --- | --- | --- |
| [获取 Mathlib 缓存](mathlib_imports.py) | 从已跟踪源码提取直接导入，交由缓存命令获取传递依赖 | 构建与依赖目录 |
| [审计声明](audit_axioms.lean) | 指定模块名，追踪公开及私有声明的传递公理依赖 | 输出检查结果 |
| [核查蓝图](check_blueprint.lean) | 按渲染生成的 `Blueprint/lean_decls` 查公共入口 | 先按[蓝图手册](../Blueprint/README.md#本地构建)生成清单 |
| [重建 Vuza 证书](vuza_certificates.py) | 生成 1–71 阶的排除证书 | 改写 `Math/Rhythm/Minimum.lean` |
| [复用 Windows 依赖目录](link_cache.ps1) | 指向已有的共享包目录 | 当前检出的 `.lake/packages` 联接 |

## 按导入列表获取 Mathlib 缓存

首次在 Git 工作树构建时，`mathlib_imports.py` 从 Git 跟踪的 Lean 文件提取直接引用的 Mathlib 模块，排序并去重。下面的命令适用于 Bash 4 或更新版本，下载对应版本的模块和传递依赖。缺失缓存的模块在构建时从源码编译。

```bash
mapfile -t modules < <(python3 scripts/mathlib_imports.py)
lake exe cache get "${modules[@]}"
lake build
```

## 检查定理用了哪些公理

在仓库根运行 `lake build` 后，可以用下面的命令检查一个或多个模块。参数是用空格隔开的 Lean 模块名。

```sh
lake env lean --run scripts/audit_axioms.lean Core.Pitch Core.Time
```

检查器从每条声明追到它间接使用的公理，私有声明也算。允许的只有 `propext`、`Classical.choice`、`Quot.sound`。CI 对版本库里的 `Core`、`Math`、`Syntax` 和 `Musiclib` 全部模块做这项检查。它还编译一个间接使用额外公理的私有定理，核对报告能否同时指出定理名和公理名。[检查器](audit_axioms.lean) · [CI 中的完整命令](../.github/workflows/ci.yml)

## 核对节奏卡农证书

生成器会改写已跟踪的 `Math/Rhythm/Minimum.lean`。先查看该文件是否有需要保留的本地改动，再在无本地改动的检出目录运行。最后一行比较工作区与暂存区中的版本。

```sh
python scripts/vuza_certificates.py
git diff --exit-code -- Math/Rhythm/Minimum.lean
```

Python 为枚举选择因子和待检查的平移，Lean 负责验证各批结果，并证明枚举覆盖了所有可能的铺砌。[蓝图检查方法](../Blueprint/README.md) · [证书生成器](vuza_certificates.py)

## Windows 上复用已经构建的 Mathlib

若本机已有与 `lean-toolchain` 和依赖清单匹配的包目录，可让新检出目录的 `.lake/packages` 指向它，省去再次下载和编译。这是一条 Windows 目录联接（junction）。默认共享路径是仓库父目录下的 `.lake/packages`；在另一个工作树或其他目录布局中，可用 `-Shared` 指定现有包目录。

```powershell
pwsh -File scripts/link_cache.ps1
# 或显式指定共享目录
pwsh -File scripts/link_cache.ps1 -Shared 'D:\Musiclib\.lake\packages'
```

脚本保留已有链接，遇到空的普通包目录会用联接替换，遇到非空普通目录会停下并提示先移走。共享目标中的文件保持原样。`.lake/` 已被 Git 忽略，联接只在这次检出中有效。也可以直接运行 `lake build`，由 Lake 获取依赖。elan 按 `lean-toolchain` 选择 `v4.34.0`。[联接脚本](link_cache.ps1) · [构建说明](../README.md)
