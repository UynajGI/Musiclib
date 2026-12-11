# 论文命题的 LLM 与 Lean 协作

`workflow.py` 把有出处的音乐数学命题、固定的 Lean 目标和外部模型的候选证明串成一次可重放的文件往返。`check` 同时给出证明结果 `kernel` 和独立的语义审阅记录 `semantic_review`。运行需要 Python 3.9+、Elan 及仓库 `lean-toolchain` 指定的工具链。示例仅使用 Lean 标准库，可离线验证。

## 先运行四音集合实例

以下命令在本目录执行。

```sh
python workflow.py prepare examples/tetrachords -o request.json
python workflow.py check examples/tetrachords examples/tetrachords/candidate.json
python -m unittest discover -s . -p 'test_workflow.py' -v
```

Mandereau、Ghisi、Amiot、Andreatta 和 Agon 在 *Journal of Mathematics and Music* 5(2), 83–98 (2011) 的第 1 节定义有向音程计数，并在图 1 附近给出 `{0,1,4,6}` 与 `{0,1,3,7}` 的共同向量。示例的 `source.json` 记录出版版本、页码、一句图注和数据释义。[论文 DOI](https://doi.org/10.1080/17459737.2011.608819) · [作者机构保存的出版版本](http://recherche.ircam.fr/equipes/repmus/moreno/AndreattaJMM2011.pdf)

`Target.lean` 用 `Fin 12` 表示音高类。对每个增量 `k`，它遍历十二个起点 `s`，统计 `s` 和 `s+k` 同属给定集合的情形。对角线贡献使第 0 项为 4，三全音的两个方向使第 6 项为 2，其余十项各为 1。两个集合的十二项都由 `decide +kernel` 检查。此目标覆盖图 1 的有向向量相等。两集合的移调／倒影轨道以及论文的分布理论另有命题。[来源记录](examples/tetrachords/source.json) · [目标](examples/tetrachords/Target.lean) · [候选证明](examples/tetrachords/candidate.json)

随附候选可直接重放。在项目的 Lean 4.34.0 上，结果为 `kernel.status = verified`、`kernel.axioms = ["propext"]`、`semantic_review.status = pending`。

## 与外部模型往返

1. 复制示例目录。维护者在 `source.json` 写明正式引文、链接、核对的版本与页码／定理号、至多 320 个字符的摘录，以及自己的命题释义。只需相应段落的定位与有限引文。`Target.lean` 是维护者控制的可执行文件，须导入 `Lean`，在根命名空间提供 `PaperClaim : Prop`，并保留 `MusiclibPaperCertificate` 给检查器使用。
2. 执行 `prepare` 生成 `request.json`，把文件交给选定的模型。请求内有出处、目标、允许的证明步骤和 JSON 回包样板。模型在 `model` 明确模型与边界，在 `quantifiers` 交代固定对象、量词和次序，在 `translation_notes` 说明解释差异，在 `proof_sketch` 写候选推理，在 `proof` 给出可执行步骤。将回包原样保存为 `response.json`。整个流程通过文件传递，无需 API 密钥。
3. 执行 `python workflow.py check examples/tetrachords response.json -o result.json`。返回码 `0` 表示 Lean 已核验且公理审计通过，`1` 表示 Lean 或公理检查拒绝，`2` 表示输入、审阅记录或执行环境有误。返修证明时可把 `kernel.diagnostics` 和 `kernel.forbidden` 交回模型。若论文释义或 `Target.lean` 需修订，维护者修改后重新 `prepare`；旧回包会因 `case_sha256` 不符被拒。
4. 审阅人逐项对照原文中的对象、量词、差值方向、边界以及结论，记录哪些是额外假设或仅覆盖子命题。运行下列命令生成空白记录。审阅人填入 `accepted` 或 `rejected`、署名 `reviewer`、ISO 日期 `date` 以及具体理由 `rationale`，并保留 `subject_sha256`。第二条命令同时显示两份结果。

```sh
python workflow.py review-template examples/tetrachords response.json -o review.json
python workflow.py check examples/tetrachords response.json --review review.json -o result.json
```

审阅记录默认 `pending`。`subject_sha256` 绑定来源、工具链、目标和本次回包，修改其中任何一项都需重新审阅。`accepted` 是指定记录提供者的署名声明，系统无法认证填写人的身份。候选回包不能携带审阅字段。审阅人可以否决已经通过 Lean 的解释。需要同时采信两项结果的调用者应读取 `kernel.status == "verified"` 和 `semantic_review.status == "accepted"`。

## 证明检查的范围

- 每次检查从仓库根的 `lean-toolchain` 取固定版本，通过 `elan run` 执行。`environment: "toolchain"` 使用该版本自带的库，`"lake"` 通过项目的 `lake env lean` 读取已构建的仓库模块和锁定依赖。在后者模式下先在该 checkout 构建目标要导入的模块。Lake 配置与依赖清单进入回包摘要。使用项目模块时应在同一可信的代码版本上重放，摘要不包含每个已编译导入的内容。
- 候选文件只提供数据。可执行部分支持 `rfl`、`assumption`、`constructor`、`decide +kernel`、`intro 名字`、`exact 名字` 和 `apply 名字`，最多 100 步。名字使用 ASCII 标识符，`exact` 和 `apply` 可引用有命名空间的本地引理。需要更复杂的证明时可由维护者在可信目标或项目模块编写辅助引理，再由候选引用。不要把未经检查的模型文本复制为可执行的 `Target.lean` 或导入模块。
- 服务为固定 `PaperClaim` 生成定理，开启 `--error=hasSorry`，并用 `Lean.collectAxioms` 遍历该定理（含类型与证明）的传递依赖。允许 `propext`、`Classical.choice`、`Quot.sound`。包括 `sorryAx` 在内的其他任意公理都会进入 `forbidden`。只有 Lean 成功退出且给出唯一、通过的审计结果才返回 `verified`。
- 回归测试会把三全音计数误改为 1，验证内核拒绝错误的向量。另一测试先编译含辅助定理的临时 Lake 模块，再分别引用正常定理、间接依赖 `sorryAx` 的定理和间接依赖自定义公理的定理。其余用例覆盖过长摘录、越界回包以及修改后失效的语义审阅记录。[测试](test_workflow.py)
