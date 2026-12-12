# 构建时用到的脚本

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

蓝图和节奏卡农另有两个脚本。渲染蓝图后，`check_blueprint.lean` 从公共导入查找正文点名的声明及其公理依赖。`vuza_certificates.py` 生成排除 1–71 阶 Vuza 卡农的分批证书，运行时会重新写入 `Math/Rhythm/Minimum.lean`。要核对生成结果，可执行：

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
pwsh -File scripts/link_cache.ps1 -Shared 'C:\Users\UynajGI\数学物理\.lake\packages'
```

脚本保留已有链接，遇到空的普通包目录会用联接替换，遇到非空普通目录会停下并提示先移走。共享目标中的文件保持原样。`.lake/` 已被 Git 忽略，联接只在这次检出中有效。也可以直接运行 `lake build`，由 Lake 获取依赖。elan 按 `lean-toolchain` 选择 `v4.34.0`。[联接脚本](link_cache.ps1) · [构建说明](../README.md)
