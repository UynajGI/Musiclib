# 稳定模块的公理审计

CI 从版本库读取 `Core`、`Math`、`Syntax` 和 `Musiclib` 的全部 Lean 模块，逐一检查它们拥有的声明，包括私有声明与传递依赖。`audit_axioms.lean` 接受以空格分隔的模块名，白名单为 `propext`、`Classical.choice` 与 `Quot.sound`。CI 还编译一个使用外部公理的私有定理，并核对审计报告中的定理名和公理名。

# 共享 Mathlib 构建缓存

本脚本把 `Musiclib/.lake/packages` 链接到同级 `非数学物理/.lake/packages`
（后者再指向 `数学物理/.lake/packages`）。这样 `Mathlib` 及其依赖只在本机保存和编译一次，
`lake build` 直接复用已有 `.olean`，不需要联网拉取。

## 用法

```powershell
pwsh -File scripts/link_cache.ps1
# 或显式指定共享目录
pwsh -File scripts/link_cache.ps1 -Shared 'C:\Users\UynajGI\数学物理\.lake\packages'
```

脚本只会创建目录 junction，不会删除或改写共享目录里的任何文件。
若 `.lake/packages` 已存在但不是 junction，脚本会停下来并提示，需先自行移走。

## 边界

* `.lake/` 已被 `.gitignore` 忽略，junction 不会进入版本库；
* 新克隆仓库后需要重新运行一次本脚本（或让 `lake` 自己联网拉取，见 README）；
* 本机 Lean 工具链由 elan 管理，版本由 `lean-toolchain` 固定为 `v4.34.0`。
