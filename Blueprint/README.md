# Blueprint — leanblueprint 蓝图

`PLAN.md` Stage 0 要求使用标准 leanblueprint 工作流：在 Lean 里先落定义与定理声明，
用 `\lean{...}`、`\uses{...}`、`\leanok` 维护依赖图，并由 CI 检查声明一致性与 `sorry`。

## 当前状态

只有正文骨架，尚未接入 leanblueprint 工具链。接入时需要补齐：

```
Blueprint/
├── src/
│   ├── web.tex        # 网页版入口
│   ├── print.tex      # PDF 版入口
│   ├── content.tex    # 正文（当前已有骨架）
│   ├── macros/
│   │   ├── common.tex
│   │   ├── web.tex
│   │   └── print.tex
│   └── plastex.cfg
└── blueprint/         # 生成物（已在 .gitignore 中）
```

## 规则

* 正文中的每个数学陈述都应指向具体的 Lean 声明；没有对应声明的段落标 `\notready`。
* `\leanok` 只在声明编译通过且无 `sorry` 时添加。
* 蓝图与 `Core/`、`Math/`、`Syntax/` 的模块一一对应，模块改名时同步修改 `\lean{}`。
