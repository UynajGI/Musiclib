# Formalization：论文命题回放与审阅记录

本目录将论文来源、固定 Lean 目标、候选证明步骤和人工语义审阅分开保存。`workflow.py` 负责单个案例的请求、候选校验和 Lean 检查；`replay.py` 重放内置案例并比较版本记录；`reviews.py` 导出/收集独立意见；`pdf_draft.py` 从 PDF 文本层生成带页码和摘要的待审草稿。

七个内置案例位于 `examples/`：tetrachords、sethares、gis、higgs、comma、swing、shannon。案例目录含 `source.json`、`Target.lean`、`candidate.json`、`review.json`。源文件将七份人工审阅状态写为 pending；内核证明状态与人工判断是两个独立字段。

## 单例准备与检查

仓库根执行：

```sh
python Services/Formalization/workflow.py prepare Services/Formalization/examples/tetrachords \
  -o _scratch/request.json
python Services/Formalization/workflow.py check \
  Services/Formalization/examples/tetrachords \
  Services/Formalization/examples/tetrachords/candidate.json \
  --review Services/Formalization/examples/tetrachords/review.json \
  -o _scratch/result.json
```

`prepare CASE` 读取 `source.json` 和 `Target.lean`，绑定仓库 `lean-toolchain`；`environment=lake` 时还把 `lakefile.toml` 与 `lake-manifest.json` 摘要纳入 case。输出请求包含出处、目标、模型指令、证明 DSL 和 `case_sha256`。`check CASE CANDIDATE` 要求候选 JSON 字段精确为 `case_sha256`、`model`、`quantifiers`、`translation_notes`、`proof_sketch`、`proof`，并且摘要匹配当前 case。

候选证明仅接受源码白名单步骤（`rfl`、`assumption`、`constructor`、`decide +kernel`、以及受限名字形式的 `intro`/`exact`/`apply`），最多 100 步。程序通过固定 elan 工具链调用 Lean，可选经 `lake env` 加载项目模块；设置 `--error=hasSorry` 和 `-DautoImplicit=false`，收集 `MusiclibPaperCertificate` 的传递公理，允许 `propext`、`Classical.choice`、`Quot.sound`。`kernel.status=verified` 仅表示当前 Lean 目标和公理审计成功，不表示论文命题与目标语义一致。

`--review` 读独立 JSON，必须绑定 `subject_sha256`；有效意见需有 `accepted` 或 `rejected`、署名、ISO 日期与理由。空白/过期意见不会被当成接受。一般输入/Lean 环境错误返回 2；Lean 拒绝返回 1；审阅记录无效使状态为 2。

## 内置案例回放与版本核对

```sh
lake build
python Services/Formalization/replay.py
python Services/Formalization/replay.py gis swing
python Services/Formalization/replay.py --register _scratch/register.json
python Services/Formalization/replay.py --compare _scratch/register.json
```

可选位置参数限定案例名。默认七例全部处理。`--register` 以独占创建方式写入 JSON；`--compare` 对当前源、引用、目标、候选、量词/范围说明和可选 PDF 页文本与登记版本比较，变化会显示 `recheck` 并返回 2。`--papers DIR` 与 `--register` 或 `--compare` 同用时，按案例名读取同名 PDF，写整份文件和每页提取文本 SHA-256。PDF 页码从物理页 1 起；无文本页保留空摘要。该过程不能检查图片中的公式或确认印刷页号对应关系。

## 人工审阅表

```sh
python Services/Formalization/reviews.py --export _scratch/review-blanks
python Services/Formalization/reviews.py --collect _scratch/review-blanks \
  --output _scratch/review-summary.json --responses REVIEW1.json REVIEW2.json
python -m unittest discover -s Services/Formalization -p test_reviews.py -v
```

`--export` 新建目录并写七个空白表；`--collect` 读取原表和 `--responses` 指定的独立回件，生成汇总。至少保留相同版本 `binding`，回件中的 `independent` 必须为 true，审阅状态及署名、理由、日期需有效。程序检查撤回与原意见摘要、同人重复、跨版本和变更字段，并逐对比较有效审阅者。汇总状态可以是 `pending`、`single`、`agreement`、`disagreement` 或 `withdrawn`。摘要只能绑定内容，不能认证署名者身份。

## PDF 待审草稿

```sh
python Services/Formalization/pdf_draft.py paper.pdf --out _scratch/paper-draft
python -m unittest discover -s Services/Formalization -p test_pdf_draft.py -v
```

需要 Poppler `pdftotext`。输出目录不得已存在。`draft.tex` 按页提取文本层中以中英文“定义/定理/命题/引理/推论/证明”开头的段落，每段最多 320 字符，标为待审；`manifest.json` 保存 PDF 摘要、页文本摘要、段落摘要、页码及截断标记。它不做 OCR，也不验证数学内容；跨页、多栏、公式和扫描页需人工对照原件。

## 验证范围

```sh
python -m unittest discover -s Services/Formalization -p test_workflow.py -v
python -m unittest discover -s Services/Formalization -p test_reviews.py -v
python -m unittest discover -s Services/Formalization -p test_pdf_draft.py -v
```

测试源码覆盖篡改目标、候选字段、传递 `sorryAx`/自定义公理、回件绑定、PDF 文本页码与失败条件。测试可能启动 Lean/Lake 或依赖 `pdftotext`。本轮未运行这些命令；仓库内的既有 `review.json` 和历史输出不是本轮的测试证据。
