# Musiclib 蓝图

[在线阅读](https://uynajgi.github.io/Musiclib/)

`src/content.tex` 收录五章中文蓝图。核心语义章给出频率、音分、拼写、节拍树和多声部乐谱的声明与已证性质。十二音集合论章给出 224 个集合类的 Burnside 计数、音程向量、Z 关系、六音互补与音列的六音组合性。新黎曼理论章给出 P/L/R 对合、与 T/I 的单纯传递对偶及 Tonnetz 的三角面和邻接关系。`src/web.tex` 是网页入口，plasTeX 使用 leanblueprint 插件生成 HTML 和依赖图。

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

每个已有形式化对应物的数学陈述用 `\lean{...}` 列出完整 Lean 声明名，多个名称用逗号分隔。用 `\uses{...}` 引用蓝图标签，声明编译通过且无 `sorry` 后可添加 `\leanok`。尚待形式化的陈述可用 `\notready` 标记。

每次渲染都会从正文生成 `Blueprint/lean_decls`。检查脚本在 `import Musiclib` 可见的环境中逐项查名，检查脚本还会用 `Lean.collectAxioms` 遍历每项声明的公理依赖。未知名称、空清单以及直接或间接依赖 `sorryAx` 的声明都会使构建失败。
