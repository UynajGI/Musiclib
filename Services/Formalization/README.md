# 从论文子命题到可核验证书

在仓库根先 `lake build`，再用 `python Services/Formalization/replay.py` 重放全部七例。也可在命令末尾写 `gis swing` 等名称只重放指定例子。每例单独调用工具链，输出内核判定、传递依赖公理和人工审阅状态。六个新增例子的 `excerpt` 是明确标出的中文释义。每个目录都附出处、固定 `Target.lean`、候选和留空的 `review.json`。当前七例均待人工审阅。

| 例子 | 原文定位 | 人工对照时重点看什么 |
| --- | --- | --- |
| [tetrachords](examples/tetrachords) | Mandereau 等，§1 图 1 附近 | 起点到终点数有向差。0 计入四个自身配对，6 计两个方向。仅证两个实例的向量，尚未比较变换轨道。 |
| [sethares](examples/sethares) | [Sethares](https://doi.org/10.1121/1.408175)，p. 1218 图 1 前 | 两个纯音同频时核为零。复合音的异频分音配对仍可能贡献粗糙度。 |
| [gis](examples/gis) | [Fiore、Noll、Satyendra](https://doi.org/10.1080/17459737.2013.785724)，§2 定义 2.1 前 | 右作用先 i 后 j 得 ij。写成左作用时使用相反群。目标只比较结构的存在性。 |
| [higgs](examples/higgs) | [Higgs](https://doi.org/10.1093/jrma/3.1.45)，p. 49 图 4 后 | 守音答题取上行纯五度，字母级距 4、半音差 7。只核对逐音变换。原定位勘误见下表。 |
| [comma](examples/comma) | [Nyhoff、Aarskog、Holm](https://doi.org/10.1007/s00283-022-10260-4)，式 (3) | 十二个纯五度除以七个八度，所得比值大于 1。与三分损益管长倒数的比较是本库另加的命题。 |
| [swing](examples/swing) | [Nelias 等](https://doi.org/10.1038/s42005-022-00995-z)，Introduction | 长短时值之比取 2∶1，可推出第二音在 2/3 拍处进入。强拍延迟与听感实验另需数据。 |
| [shannon](examples/shannon) | [Shannon](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x)，§6 图 7 后第 1、2 条 | 有限非空字母表上熵非负，均匀分布达到 log₂ n。零概率项贡献零。等号情形唯一性未列为目标。 |

## 逐项版本核对

用 `python Services/Formalization/replay.py --register 出处.json` 导出七例的文献版本、原页或节号、原文与命题、假设、公式、量词、完整目标、范围和审阅状态。用 `python Services/Formalization/replay.py --compare 出处.json` 比较已保存的登记表。出处、命题、目标、候选、审阅对象和库内对照说明分别计算摘要。`fingerprints.scope` 覆盖假设、公式、相关声明、目标位置、量词 `quantifiers` 和范围说明 `scope`。旧版登记表缺少后两项的摘要，升级后须复查。变化项输出 `recheck` 并以状态 2 退出。审阅对象或候选所指版本过期时单列 `stale`，其他记录按工作流校验候选和审阅字段。

原件可用时，登记与比较命令均加 `--papers 本地目录`。程序按例名读取对应的 `tetrachords.pdf` 等文件。可在命令开头的 `replay.py` 后指定已有原件的例名。保存 PDF 全件 SHA-256 与从 1 起的各物理页文本 SHA-256，比较时另列文本发生变化的页码。空白和无文本层的页占位为 `null`。更换扫描图像由全件摘要识别。丢失原件、移除已登记的原件选项或更换提取结果需要复查。物理页与印刷页的对应、跨页公式及无文本层内容需对照原件。

`reference` 列出逐例核对依据，PDF 页序从 1 起。登记表保存此项的独立摘要。下表六例指定 `--papers` 时若与所列原件不同，即使首次登记也输出 `edition` 并返回 2。新表保留实际读入的摘要和待复核的版本。未指定 `--papers` 时只核对登记资料。比较时也从旧表的实际字段重算摘要，以识别改写的出处、命题、目标、量词、范围、审阅对象和原件信息。

`tetrachords` 的 [2011 年期刊版](https://doi.org/10.1080/17459737.2011.608819)印刷第 83 页定义有向计数，第 84 页图 1 附近列出两组音级及共同向量。SCIverse 记录 `a071d4efdb6ab5333b1fc34bdbb909eb86db41cee4da2537cb069fb672646aac` 的内部 `page_no=3`，图注偏移 5418，正文偏移 6240。`reference.sciverse` 单独保留这些检索位置。原件物理页序和全件摘要待补，`sha256` 为空。提供本地 PDF 时以首次登记版本为此后比较的依据。

| 案例 | 版本与原页 | 原件 SHA-256 |
| --- | --- | --- |
| `sethares` | [Wisconsin 馆藏本](https://minds.wisconsin.edu/bitstream/1793/9496/1/file_1.pdf)第 1 页（印刷 1218 页）从纯音同度开始解释零不协和度，第 2 页（印刷 1219 页）图 1 | `e087826a9daa9baedca01e89848e24c43500ecb9ae9ff50f360a0cbc1759a5cb` |
| `gis` | [2013-02-15 作者版](https://arxiv.org/pdf/1204.5531v2)第 5 页末给出映射 `S × S → IVLS`，第 6 页 (i) 目标唯一，(ii) `int(s,t)int(t,u)=int(s,u)`，印刷页码相同 | `e8e70aa0226ac76236bad6c4ae221af908d08e140ca0498c0e928ae87ff6cc4c` |
| `higgs` | [Routledge 扫描本](https://zenodo.org/records/1631005/files/article.pdf)，[OpenAlex W2060753091](https://openalex.org/W2060753091)。第 6 页（印刷 48 页）图 1–3，第 7 页（印刷 49 页）图 4 后为答题说明 | `c2bfc12543706d62163c271c70fc55a027be74119d9ff70df74686888f14e157` |
| `comma` | 出版方 PDF 第 2 页（印刷 26 页）式 (3)，另核第 5 页（印刷 29 页） | `0618a3c8b8b4519a687f90c9e470e5cf274e748a2a8bfeb1eb7deb2945739f32` |
| `swing` | 出版方 PDF 第 3 页图 1 和讨论，第 7 页式 (2)。2∶1 为库内给定的比值 | `248a479c203ba602083960b54d5c97f8882463d27b1c5e03a51be3703fee9113` |
| `shannon` | [Harvard 订正重印本](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf)第 11 页 §6 图 7 后第 1、2 条 | `6e4e3411984f3edf99dbfe8b941cb5e8a321379ff0cae6ae5c1f592ad8882ca8` |

Higgs 原 `source.json` 将图 4 后的说明定位到第 48 页。重审时按 `reference.correction` 查第 49 页。原文写作 “usually its 5th above or 4th below”，图 2 为守调答题。守音答题采用精确移调，库内只处理上行纯五度。扫描件本地按 `higgs.pdf` 命名。GIS 第 6 页随后以左作用表述唯一的 `g` 满足 `gs=t`，库内将右作用改写为左作用时须取相反群。以上勘误与对照说明纳入独立的 `reference` 摘要。原待审对象和审阅状态保留。

[四音集合证明](../../Math/SetTheory/Basic.lean)的 `directed_tetrachords` 将上述图 1 的十二个有向计数与不在同一移调、倒影轨道的判据合在同一命题。后者是库内补充。`comma` 的管长倒数也单独列为库内推论。`sethares` 的同频结论只涉及一对分音，局部极小值要另查频带和频谱条件。对称音集的覆盖按 [Messiaen](../../Math/Transformational/Messiaen.lean) 的有限分类核对，七种调式外的反例保留。七个审阅文件与论文目标均保持原版本。

## 七例独立审阅

[审阅程序](reviews.py)使用同一登记表和候选校验。每个例子导出一份空白 JSON，`binding` 包含来源、版次、页码和勘误、原文定位、命题、假设、量词、公式、完整 Lean 目标、候选、工具链与摘要。`version` 对整个 `binding` 计算摘要。可在导出与回读时都指定 `--papers "$papers"`，对目录中存在的同名 PDF 另核全件及各页文本摘要。未附原件时使用登记表已有的版本信息，四音集合的全件摘要仍为空。

```sh
python Services/Formalization/reviews.py --export "$work/blanks"
python Services/Formalization/reviews.py --collect "$work/blanks" --output "$work/pending.json"
python -m unittest discover -s Services/Formalization -p test_reviews.py -v
```

分发空表的副本，保留原导出目录。收到真实意见后，在第二条命令改用新的输出文件名，并加 `--responses` 和各份来件路径。每位审阅人独立填写 `independent` 为 `true`，在 `review` 里填写 `reviewer`、ISO 日期 `date`、具体理由 `rationale` 及 `status`（`accepted` 或 `rejected`），保留 `subject_sha256`。同一版本、同一署名只接受一份意见。报告逐对列出结论及是否相同。单人意见标 `single`，多人结论相同标 `agreement`，有分歧标 `disagreement`，无人提交标 `pending`。

撤回时保留原意见，再提交一份该意见的副本，把 `withdraws` 改为含 `opinion`、`reviewer`、`date`、`rationale` 的对象。`opinion` 取上次报告 `opinions` 中该署名下的意见摘要。重放时同时提供原件与撤回件。核对署名、意见摘要及日期顺序后，原意见保留在历史记录中，退出有效意见的逐对比较。全部撤回时标 `withdrawn`。

版本变更在 `changes` 列出影响字段和 PDF 页码，标 `recheck` 并以状态 2 退出。重审须重新导出空表。程序拒绝跨版本意见、修改绑定内容、重复意见和无对应原意见的撤回。摘要核对内容，署名与独立性由来件声明。上述命令均不写入七例的 `review.json` 或 Lean 目标。

## 论文覆盖核对

按[计划 21.2](../../PLAN3.md)对照上表所列原页，区分论文命题、库内推论与实测结果。七例的 `PaperClaim` 均保持原样，人工审阅仍为 `pending`。

| 阶段与材料 | 原文命题或核对对象 | 库内声明、条件与证据范围 |
| --- | --- | --- |
| 6 声学 · [sethares](examples/sethares/Target.lean) | 同频纯音的不协和度为零。 | [`roughness_unison`](../../Math/Acoustics/Roughness.lean#L67) 适用于一对分音。频带充分窄且正振幅谐波谱含所选两项时，[`harmonic_ratio_minimum`](../../Math/Acoustics/Sethares.lean#L195) 给出相应频率比处的严格局部极小。相同窄带条件下，[基频、振幅均为 1 的单分音谱](../../Math/Acoustics/Sethares.lean#L267)在八度处无局部极小（`single_partial_counterexample`）。 |
| 7 变换 · [gis](examples/gis/Target.lean) | 给定起点和音程，终点唯一，连续两段的音程按序相乘。 | [`gis_iff_simply_transitive`](../../Math/Transformational/GIS.lean#L84) 比较 GIS 和单传递右作用的存在性。转为左作用须取相反群。 |
| 7 变换 · [tetrachords](examples/tetrachords/Target.lean) | 图 1 两个四音集合的有向音程计数相同。 | [`directed_tetrachords`](../../Math/SetTheory/Basic.lean#L137) 本轮另证两集无法经移调或倒影互换。原件物理页序与全件摘要待补。 |
| 7 变换 · Messiaen | 检验七种历史调式是否穷尽具有非零移调对称性的十二音音集。 | [`nontrivial_count`](../../Math/Transformational/Messiaen.lean#L121) 给出去掉空集、全集后的 15 个移调轨道。[`omitted_mode`](../../Math/Transformational/Messiaen.lean#L128) 给出七种以外的反例 `{0,1,6,7}`。 |
| 8 复调 · [higgs](examples/higgs/Target.lean) | 答题通常上行五度或下行四度。 | [`real_exact`](../../Syntax/Counterpoint/Fugue.lean#L174) 只取守音答题逐音上行纯五度。本轮的 [`sixths_to_fifths`](../../Syntax/Counterpoint/Fugue.lean#L148) 另示十度交换后逐列合规仍可出现平行五度。 |
| 9 世界乐理 · [comma](examples/comma/Target.lean) | 式 (3) 的十二个纯五度与七个八度之比为 531441/524288，大于 1。 | [`zhonglu_comma`](../../Math/Global/Chinese.lean#L54) 按三分损益模型另把该音差与第十二步管长的倒数相联。 |
| 10 演奏 · [swing](examples/swing/Target.lean) | 原文讨论长短时值比与强拍延迟。 | [`triplet_offbeat`](../../Math/Performance/Groove.lean#L99) 给定 2∶1，半拍移至 2/3 拍。强拍延迟及听感效应另需演奏和听者记录。 |
| 11 认知 · [shannon](examples/shannon/Target.lean) | 订正本 PDF 第 11 页 §6 图 7 后第 1 条给出零熵充要条件，第 2 条指出均匀分布达到最大值。 | 固定目标用 [`entropy_nonneg_and_bounded`](../../Math/Cognition/InfoTheory.lean#L104) 和 [`uniform_value`](examples/shannon/Target.lean#L10) 核对有限非空字母表上的上下界及均匀值 log₂ n。第 1 条的等号条件见下文。 |
| 本轮数学 · 15、16、18 | 节拍回归、协调图、方向辐射均按库内模型推导。 | [`joint_advance`](../../Math/Meter/Layers.lean#L50) 从共同拍点推算回归。[`Family.limitEquiv`](../../Math/Topos/Coordination.lean#L83) 对照 Mazzola 与 Andreatta（2007）第 40 页的固定地址图极限。[`Presentation.existsUnique_iff`](../../Math/Topos/Coordination.lean#L156) 要求投影联合区分坐标，标识态射方向与原著定义页码待核。[`Radiation.farther`](../../Math/Sound/Scene.lean#L71) 固定方向响应，距离加倍时声强减至四分之一。 |
| 本轮乐理 · 13–15 | BWV 436 归约、末句低音支撑及曲式树的原谱索引。 | [`reduction_endpoints`](../../Syntax/Analysis/Hierarchy.lean#L108) 保留首尾音高，[`first_pitch_obstruction`](../../Syntax/Analysis/FullScore.lean#L153) 排除 E3 为主音时以 E4 起唱的三种基本线。[`octave_descent`](../../Syntax/Harmony/Bach.lean#L193) 的末句虽下行八度，首低音缺主音支撑。[`Tree.locate`](../../Syntax/Phrase/Coverage.lean#L28) 要求树展开后与原谱一致。 |
| 本轮乐理 · 19 | 工尺谱读法、散调段号和尺八谱字。 | [`shared_readings`](../../Syntax/EastAsia/Gongche.lean) 在「上」相同且昆曲和粤曲两表都能译出字串时证明音级序列相同，音高序列相同恰好要求没有「乙」。[`origins_iff`](../../Syntax/EastAsia/Editions.lean#L139) 刻画任意散调段落表中展开段与原段号的对应。[`origins_expand`](../../Syntax/EastAsia/Editions.lean#L149) 证明删去段号得到逐段展开再拼接的序列。[`compare_outlines`](../../Syntax/EastAsia/Editions.lean#L159) 比较所列两种划段。[`alignment_iff`](../../Syntax/EastAsia/Editions.lean#L194) 证明尺八谱字逐位核对全部通过当且仅当两列谱字来自同一开孔数序列，含两列皆空的情形。音色与口传装饰待核。 |
| 本轮乐理 · 19、20 | 击点变化和音画同步。 | [`changed_attacks`](../../Syntax/Traditions/Performance.lean#L157) 只比较所列实例。[`two_readings`](../../Syntax/Analysis/Narrative.lean#L129) 保留两种解释。[`displayed_order`](../../Syntax/Styles/Media.lean#L95) 要求两次出现都满足 `Displayed` 且时间变换单调。按原刻度排序时，秒数和帧号均不递减。[实际回调和频峰](../Media/README.md)逐次测量。 |
| 本轮语料与实测 · 12–20 | [原谱边界](../Corpus/audit/README.md#原谱边界索引)、[爵士与各地曲谱](../Corpus/audit/world/README.md)、[听者与作品留出](../Corpus/README.md#听者刺激和作品留出)、[房间响应](../Audio/README.md)、[浏览器实播](../../Syntax/Styles/Sources.md#浏览器实播)。 | [Berg 第 402 页表 2、3](../Audio/README.md#前向后向和联合掩蔽)的前向、后向及联合掩蔽阈值按两位听者交替留出复算。终止人工抽查、听者实际呈现顺序、流派传本及独立音画标注待补。 |

本轮按 [Shannon 订正本第 11 页](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf#page=11)第 1 条补证 [`entropy_eq_zero_iff`](../../Math/Cognition/InfoTheory.lean#L135)。`H = 0` 当且仅当一项概率为 1，其余全为 0。[`entropy_pos_of_two`](../../Math/Cognition/InfoTheory.lean#L120) 证明两个不同结果的概率均为正时 `H > 0`。[三个实例](../../Math/Cognition/InfoTheory.lean#L160-L170)分别核对 `Unit` 上的均匀分布、`Bool` 上一项为零的分布和 `Bool` 上两项均为正的均匀分布，前两例熵为零，第三例熵为正。

### 音乐拓扑斯的定义与证明

[文献定位](../../Math/Topos/Basic.lean#L8-L23)沿用 Mazzola 2001 年 10 月 15 日稿 §2.2、§2.4 的术语。固定地址上的求值图另据 Mazzola 与 Andreatta（2007）[第 40 页 Fact 7.5 及前一段](https://doi.org/10.1080/17459730601137716)。下表中的箭头均按 Lean 声明书写。2001 年稿和 2002 年[专著第 6 章](https://doi.org/10.1007/978-3-0348-8141-8_6)的定义页码、标识方向和各类形式的完整定义仍待原页核对。

| 对象 | Lean 中的类型或映射 | 已证性质与适用条件 |
| --- | --- | --- |
| 模地址 | [`Change`](../../Math/Topos/ModuleAddress.lean#L10) 给出环同态 `R →+* S`、半线性映射 `M → N` 和平移量。 | [变址](../../Math/Topos/ModuleAddress.lean#L53-L62)把 `N → α` 预合成为 `M → α`，保持恒等和复合。 |
| 形式空间与具名对象 | [`FormSpace`](../../Math/Topos/Denotator.lean#L18) 为预层 `Cᵒᵖ ⥤ Type u`。`Denotator F A` 包含名称和 `F(A)` 中的坐标。 | [`coordinateEquiv`](../../Math/Topos/Denotator.lean#L31) 给出自然变换 `yoneda.obj A ⟶ F` 与坐标之间的双射。沿 `B ⟶ A` 变址时名称不变，坐标按 `F(A) → F(B)` 限制。 |
| 标识 | [`Identifier`](../../Math/Topos/Coordination.lean#L17) 取逐地址单射的自然变换 `F ⟶ G`。 | [`Identifier.lift_iff`](../../Math/Topos/Coordination.lean#L23) 给出唯一原像的条件，即给定坐标属于该地址上标识映射的像。 |
| 协调图 | `D : J ⥤ FormSpace C`。[`Family.limitEquiv`](../../Math/Topos/Coordination.lean#L83) 将固定地址上的具名相容族对应到名称和集合图的极限元素。 | [投影](../../Math/Topos/Coordination.lean#L88-L96)还原各节点坐标，并与变址相容。这里允许任意预层图，原文所引段落处理可表函子。 |
| 从坐标族恢复对象 | [`Presentation`](../../Math/Topos/Coordination.lean#L100) 先用标识 `F ⟶ G`，再沿各投影 `G ⟶ D.obj j` 取坐标。 | [存在性](../../Math/Topos/Coordination.lean#L142-L149)要求标识的像中有一个坐标能产生给定族。若各投影联合区分坐标，则存在时[唯一](../../Math/Topos/Coordination.lean#L156)。 |
| 时间窗口 | 库内特例以开集为地址，以包含为态射，坐标为 `U → PitchClass12`。 | [唯一粘合](../../Math/Topos/TimeSite.lean#L40)要求窗口覆盖全域，局部音级在所有交叠处一致。[空窗口反例](../../Math/Topos/Forms.lean#L34-L48)说明直接逐窗取和类型或幂集可能破坏层条件。 |

## 从 PDF 准备待审蓝图草稿

安装 Poppler 的 `pdftotext` 后，在仓库根执行以下命令。输出使用新目录。

```sh
python Services/Formalization/pdf_draft.py paper.pdf --out _scratch/paper-draft
python -m unittest discover -s Services/Formalization -p test_pdf_draft.py -v
```

[pdf_draft.py](pdf_draft.py) 读取 PDF 文本层，按物理页从 1 编号。识别中英文定义、定理、命题、引理、推论、证明的段首标记，截取至空行、下一标记或本页结束，最多保留 320 字符。`manifest.json` 记录整份 PDF、各页文本、合并行后的段落与草稿的 SHA-256，并带页号、截短标志和 `pending` 状态。`draft.tex` 对文本逐字符转义，所有段落均标待审。草稿独立存放，七个已登记命题的目标和审阅表均保持原状。

抽取依赖 PDF 的阅读顺序。跨页段落、扫描图像、公式上下标与多栏版面需要人工对照。无文本、无标记、损坏的输入或已有输出目录会使程序退出。审阅后可按下文流程整理出处与目标。测试使用现场生成的多页 PDF，核对页号、哈希、特殊字符、失败退出码和已有目录的保留。

## 四音集合的审阅对照

取 `{0,1,4,6}` 和 `{0,1,3,7}` 两组音级。从每个音出发向上走六个半音，有多少次还落在原集合？两组的答案都是 2，因为相隔三全音的两个音可以彼此作为起点。这个目录把同一个问题问遍 0 到 11 个半音，再用 Lean 检查论文例子给出的十二项答案。

运行需要 Python 3.9+、elan 及仓库 `lean-toolchain` 指定的工具链。这个例子只用 Lean 标准库，装好工具链即可离线核对。`workflow.py` 用文件保存出处、固定目标和模型提供的候选证明。`check` 输出 `kernel`（证明有没有通过）和 `semantic_review`（人对照论文后的意见）。

## 先运行四音集合实例

以下命令在本目录执行。

```sh
python workflow.py prepare examples/tetrachords -o request.json
python workflow.py check examples/tetrachords examples/tetrachords/candidate.json --review examples/tetrachords/review.json
python -m unittest discover -s . -p 'test_workflow.py' -v
```

这个例子来自 Mandereau、Ghisi、Amiot、Andreatta 和 Agon 的论文，刊于 *Journal of Mathematics and Music* 5(2), 83–98 (2011)。第 1 节定义了有向音程计数，图 1 旁的正文给出上述两组音的共同向量。`source.json` 留下正式出处、页码、图注摘录和本例的中文释义。[论文 DOI](https://doi.org/10.1080/17459737.2011.608819) · [作者机构保存的出版版本](http://recherche.ircam.fr/equipes/repmus/moreno/AndreattaJMM2011.pdf)

`Target.lean` 用 `Fin 12` 表示十二个音级。固定增量 `k` 后，遍历十二个起点 `s`，只数 `s` 和 `s+k` 都在集合里的情况。每个音到自己的距离为 0，故第 0 项是 4；第 6 项是 2，其余十项都是 1。`decide +kernel` 对两组音分别核对全部十二项。两集合是否能通过移调或倒影得到彼此，以及论文后面的分布理论，需要另外写命题。[来源记录](examples/tetrachords/source.json) · [Lean 目标](examples/tetrachords/Target.lean) · [原始候选证明](examples/tetrachords/candidate.json)

在 Lean 4.34.0 上重放随附候选，可读到 `kernel.status = verified`、`kernel.axioms = ["propext"]`。人工审阅还没人签署，`semantic_review.status = pending`。

## 与外部模型往返

1. 维护者先复制示例目录，在 `source.json` 记下正式引文、链接、版本、页码或定理号，摘录至多 320 个字符，再用自己的话说明待证结论。把结论写进自己维护的 `Target.lean`：导入 `Lean`，在根命名空间给出 `PaperClaim : Prop`，留下 `MusiclibPaperCertificate` 这个名字供检查器使用。
2. 用 `prepare` 生成 `request.json`，交给所选模型。请求中已列出出处、固定目标、可用证明步骤与 JSON 格式。让模型在 `model` 说明数学对象和范围，在 `quantifiers` 说清哪些量固定、哪些量任取及其次序，在 `translation_notes` 记下原文与目标的差别；`proof_sketch` 写思路，`proof` 写可执行的步骤。将回包原样保存为 `response.json`。文件可以手工传递，无需 API 密钥。
3. 运行 `python workflow.py check examples/tetrachords response.json -o result.json`。退出码 `0` 表示 Lean 证明和公理检查通过，`1` 表示其中一项拒绝，`2` 表示输入、审阅记录或运行环境有误。证明被拒时，可把 `kernel.diagnostics`、`kernel.forbidden` 交给模型返修。若要改论文释义或 `Target.lean`，修改后重新 `prepare`；老回包的 `case_sha256` 就对不上新题目了。
4. 请熟悉这篇论文的专家把原文段落、候选对模型的解释和 `Target.lean` 放在一起，逐项核对对象、量词次序、差的方向、边界和结论。下方第一条命令生成空白审阅表。只有专家确认目标忠实表达了所注明的命题范围，并写下具体理由、姓名和日期后，才把状态签为 `accepted`。若对象或结论有出入，可签为 `rejected` 并指出差异。保留 `subject_sha256`，分别在 `reviewer`、`date`（ISO 日期）、`rationale` 中记录署名、日期和理由，包括额外假设与仅覆盖子命题的地方。第二条命令会同时显示内核结果和这份审阅意见。

```sh
python workflow.py review-template examples/tetrachords response.json -o review.json
python workflow.py check examples/tetrachords response.json --review review.json -o result.json
```

空白审阅的状态是 `pending`。`subject_sha256` 把这份意见绑定到具体出处、工具链、目标和回包，任何一项改动后都要重审。`accepted` 是记录提供者的署名，工作流无法鉴别签署人身份。候选回包不能替人签署。即使 Lean 已证明固定目标，审阅人仍可指出它与原文不符。下游若要求两者都通过，应同时检查 `kernel.status == "verified"` 和 `semantic_review.status == "accepted"`。

## 证明检查的范围

- 每次检查从仓库根的 `lean-toolchain` 取固定版本，通过 `elan run` 执行。`environment: "toolchain"` 使用该版本自带的库，`"lake"` 通过项目的 `lake env lean` 读取已构建的仓库模块和锁定依赖。在后者模式下先在该 checkout 构建目标要导入的模块。Lake 配置与依赖清单进入回包摘要。使用项目模块时应在同一可信的代码版本上重放，摘要不包含每个已编译导入的内容。
- 候选文件只提供数据。可执行部分支持 `rfl`、`assumption`、`constructor`、`decide +kernel`、`intro 名字`、`exact 名字` 和 `apply 名字`，最多 100 步。名字使用 ASCII 标识符，`exact` 和 `apply` 可引用有命名空间的本地引理。需要更复杂的证明时可由维护者在可信目标或项目模块编写辅助引理，再由候选引用。不要把未经检查的模型文本复制为可执行的 `Target.lean` 或导入模块。
- 服务为固定 `PaperClaim` 生成定理，开启 `--error=hasSorry`，并用 `Lean.collectAxioms` 遍历该定理（含类型与证明）的传递依赖。允许 `propext`、`Classical.choice`、`Quot.sound`。包括 `sorryAx` 在内的其他任意公理都会进入 `forbidden`。只有 Lean 成功退出且给出唯一、通过的审计结果才返回 `verified`。
- 回归测试会把三全音计数误改为 1，验证内核拒绝错误的向量。另一测试先编译含辅助定理的临时 Lake 模块，再分别引用正常定理、间接依赖 `sorryAx` 的定理和间接依赖自定义公理的定理。其余用例覆盖过长摘录、越界回包以及修改后失效的语义审阅记录。[测试](test_workflow.py)
