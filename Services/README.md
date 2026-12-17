# Musiclib 服务运行与复核手册

## 从 Lean 调用服务模块

按需运行 `lake build 目标名`，在 Lean 文件中导入表中对应的模块。命令行程序的参数和输出见各服务手册。

| Lake 目标 | Lean 模块 | 用途 |
| --- | --- | --- |
| `ScoreIO` | [`Services.IO.ScoreData`](IO/ScoreData.lean) | 编解码 `Score` 和 `ScoreData`，见[交换格式](IO/README.md) |
| `ScoreValidation` | [`Services.Validation.Check`](Validation/Check.lean) | 按规则集检查两个声部，见[报告字段](Validation/README.md#输入与返回值) |
| `FiniteSynthesis` | [`Services.Synthesis.FiniteTable`](Synthesis/FiniteTable.lean) 和 [`Services.Synthesis.FiniteExample`](Synthesis/FiniteExample.lean) | 在给定候选域中比较代价，见[有限搜索](Synthesis/README.md#多模板加权最优作曲) |
| `ScoreTemplates` | [`Services.Synthesis.Templates`](Synthesis/Templates.lean) | 核对模板生成的整谱，见[整谱证书](Synthesis/README.md#赋格爵士与-tihai-的整谱证书) |

从[理论导读](../THEORY.md)选定要核对的命题，再按下表选择材料。`import Musiclib` 提供[乐谱与事件](../Core/README.md)、[数学模型](../Math/README.md)和[风格规则](../Syntax/README.md)。读写、校验与搜索的构建目标另见 [lakefile.toml](../lakefile.toml)。本页命令均从仓库根目录执行。

首次运行可以只用两个声部。按[第一类对位](Synthesis/README.md#搜索和导出)给 C4、D4、C4 配写一条旋律，保留 `score.json` 和 `Result.lean`。按[校验器的输入格式](Validation/README.md#输入与返回值)用 `first 0 1 score.json` 复查，先读 `accepted`，再读软罚分。最后按[交换示例](IO/README.md#运行示例)把 `score.json` 导出为 MusicXML，读回后比较两个声部的音名与时值。三步分别回答：具体解是否满足题目、哪些规则命中、转换保留了哪些事件。

| 可用材料 | 操作入口 | 核对结果 |
| --- | --- | --- |
| 项目源码与工具链 | [构建与集成测试](#构建与集成测试) | 读写、校验、求解、音频和证明回放 |
| music21 的指定 wheel 与三个 Git 快照 | [固定语料与实谱复核](#固定语料与实谱复核) | 原谱事件、对位命中、数据库行和统计摘要 |
| 独立下载的原件、实验表与谱本 | [本地原件](#本地原件的集成复算) · [谱本与乐句](#各地谱本与乐句标注) | 版本、时间戳、样本单位和缺失数据 |
| 演奏原片或论文 | [实播记录](#演奏视频与实播日志) · [原件与署名意见](#论文原件与独立意见) | 分开记录程序输出和独立判断 |

## 按输入选择服务

校验和搜索都能处理同一张谱，复核时需要保留的材料不同。检查给定声部要记下规则名和声部顺序；比较多个解还要保存候选域及权重。实验与文献则需要原件版本、定位和独立判断的来源。

| 入口 | 输入和结果 | 验证范围 |
| --- | --- | --- |
| [IO](IO/README.md) | 在 `ScoreData`、MusicXML、MIDI 和 LilyPond 间转换，刻谱并合成音频。 | 保留指定 MusicXML 与 LilyPond 子集的拼写、时值和声部。MIDI 回读比较键号与起止 tick。 |
| [Audio](Audio/README.md) | `Spectrum` 与时间曲线经 Swing、Rubato 后渲染为单声道 PCM WAV。另读乐器方向响应、房间测量和听者实验。 | Lean 排除频谱和时钟误配。WAV 测试检查起音、分音与增益。采样率为 8000–192000 Hz，所有分音须低于采样率的一半。实测数据分别留出方向或听者。 |
| [Media](Media/README.md) | 从演奏视频提取音频峰值与主题，记录 Firefox 实播回调。 | 核对主题回归、帧偏差、频峰和双阈值切换。独立标注按事件、指涉和解释规则逐项比较。 |
| [Validation](Validation/README.md) | 从谱中选择两个声部和一套规则，输出违规位置、软罚分及判定。 | `accepted_iff`、`certify_iff` 关联报告与 `ValidCounterpoint`。R003 的同一处平行五度在两套规则下分别触发软、硬违规。 |
| [Benchmark](Benchmark/README.md) | 建立版本化生成任务、独立评分、训练反馈、检查点对照和隐藏测试记录。 | 复用 Composer 最终谱复核和证书审计；按来源组切分并保留原始响应、许可与格式损失。 |
| [Synthesis](Synthesis/README.md) | 用 Z3 为第一类对位、两声部赋格呈示、爵士 ii–V–I 和 Tihai 找可行解，导出谱与 Lean 证书。 | `ScoreTemplates` 在整张谱上复算后三种规则。另有 `FiniteSynthesis` 在可枚举模板域中证明最优罚分或全域无解。 |
| [Corpus](Corpus/README.md) | 从 music21 导入巴赫 371 个编号，按版本读取爵士、东亚和其他传统的谱本、乐句时间戳与听者实验记录。 | 核对逐音定位、终止筛查和全曲归约。[世界语料](Corpus/audit/world/README.md)保留原文、谱面和录音标注各自的依据。听者预测按人、曲目和实验分组。 |
| [Formalization](Formalization/README.md) | 用 `workflow.py` 将文献出处、固定命题和候选步骤绑定，`replay.py` 重放七个子命题。 | 内核检查证明和传递公理。`reviews.py` 单独导出和回读独立意见，保留分歧与版本变更。七份 `review.json` 均为 `pending`。 |

## 构建与集成测试

使用 Git、Python 3.12 和仓库 `lean-toolchain` 指定的工具链。激活 Python 虚拟环境后执行下列命令。音频测试直接读取渲染的 WAV，作曲测试同时检查有效解、无解和被篡改的谱。

```sh
lake build
lake build ScoreIO ScoreValidation FiniteSynthesis ScoreTemplates +ProofWidgets.Component.HtmlDisplay
lake env lean --error=hasSorry Services/IO/ScoreWidget.lean
lake env lean --run scripts/audit_axioms.lean Services.Synthesis.Templates
lake env lean --error=hasSorry Services/Validation/Examples.lean
lake env lean --error=hasSorry Services/Validation/Main.lean
lake env lean --error=hasSorry Services/Synthesis/FirstSpecies.lean
python -m pip install -r Services/Synthesis/requirements.txt -r Services/IO/requirements.txt
python Services/IO/test_score_io.py
lake env python -m unittest discover -s Services/Audio -p 'test_*.py' -v
lake env python -m unittest discover -s Services/Synthesis -p 'test_*.py' -v
python -m unittest discover -s Services/Formalization -p test_workflow.py -v
python -m unittest discover -s Services/Formalization -p test_reviews.py -v
python Services/Formalization/replay.py
```

要检查同一条定旋律在[三族有限模板](Synthesis/README.md#多模板加权最优作曲)中的最低罚分，运行下面两条命令。`search.smt2` 是求解器输入，`Optimal.lean` 从原问题重查五个候选。结果中的 `cost = [1,2]` 表示最低罚分为 1/2，`phrases = [1,2]` 表示两个乐段各含一个、两个事件。要继续刻谱，取结果的 `score` 字段。前面 `Result.lean` 的可行性证明只检查给定解及其音域。

```sh
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
```

## 固定语料与实谱复核

只有巴赫谱本时，可先读[导入步骤](Corpus/README.md#获取和导入)和[R003 的两套规则](Validation/README.md#r003-的两个规则集)。按下方命令导入时，谱在 `"$corpus/scores/R003.json"`。建好 `frames.db` 后，按[原谱边界索引](Corpus/audit/README.md#原谱边界索引)查 `number 3 24`，即可把第 24 拍的命中与四个声部的原始事件对照。下方从 `world.py` 起的命令另取用 WJD、Saraga 和曲谱仓库。

以下 Bash 命令在新临时目录中生成数据。首次运行需要访问 PyPI 和 GitHub。已有离线快照时可直接指定原 wheel 与三个裸仓库的位置，并省去下载和 `--fetch`。WJD 读取使用支持 `sqlite3.Connection.deserialize` 的 Python 构建。

```bash
work=$(mktemp -d)
python -m pip download --no-deps --only-binary=:all: music21==10.5.2 --dest "$work"
wheel="$work/music21-10.5.2-py3-none-any.whl"
python Services/Corpus/test_import_chorales.py --wheel "$wheel" -v
lake env python Services/Corpus/check_bach.py "$wheel"
lake env python Services/Corpus/check_probes.py "$wheel"
python Services/Corpus/import_chorales.py --wheel "$wheel" --out "$work/chorales"
lake env lean --run Services/Corpus/VerifyScores.lean "$work/chorales/scores"
corpus="$work/chorales"
raw="$work/audit.jsonl"
detail="$work/detail"
lake env lean --run Services/Corpus/Audit.lean "$corpus/scores" "$raw" "$work/fux.jsonl"
python Services/Corpus/details.py --corpus "$corpus" --raw "$raw" --fux "$work/fux.jsonl" --out "$detail"
python Services/Corpus/test_audit.py --corpus "$corpus" --raw "$raw" --detail "$detail" -v
python Services/Corpus/boundaries.py "$detail/frames.db" --build "$corpus" "$detail"
python Services/Corpus/roman.py "$wheel" "$detail/frames.db" "$work/marks.json"
python Services/Corpus/reduction.py "$corpus" "$work/reduction.json"
python Services/Corpus/gttm.py "$corpus" "$wheel" "$work/gttm"
python Services/Corpus/test_gttm.py --corpus "$corpus" --wheel "$wheel" -v
python Services/Corpus/expectation.py "$corpus" "$work/expectation"
count=$(python Services/Corpus/masses.py "$work/masses" --wheel "$wheel")
test "$count" -eq 493
lake env lean --run Services/Corpus/Audit.lean "$work/masses" "$work/masses.jsonl" --four "$count"
python Services/Corpus/masses.py "$work/masses" --compare "$corpus" "$raw" "$work/masses.jsonl"
python Services/Corpus/world.py "$work/repos" --fetch --output "$work/world" --report "$work/report"
python Services/Corpus/test_world.py --root "$work/repos" -v
python Services/Corpus/align.py "$work/repos" "$work/aligned.jsonl" --meter "$work/meter.json"
python Services/Corpus/qupu_index.py "$work/repos" "$work/qupu.json"
python Services/Corpus/qupu_lines.py "$work/repos" "$work/qupu-lines.json"
python Services/Corpus/test_qupu_lines.py --root "$work/repos" -v
```

[BWV 436 全曲独立分析](../Syntax/Analysis/Sources.md#bwv-436-全曲独立分析的录入与比较)按 75 个源谱时刻生成空表。收到原始分析后用 `--readings` 逐拍比较。曲谱的[逐行索引](Corpus/audit/world/README.md#御定曲谱逐行句韵与题签)按电子本原行号关联旧引子样本。

## 本地原件的集成复算

下列命令按原件分组。先核对各服务给出的版本与许可，把原件位置和报告输出目录分开。复核结果应注明哪些数据实际参与了测试。

`studies` 指向各自说明中列出的固定版本。目录下分别存放 `ABC`、`bach-wtc-fugues`、`musical-expectation-data`、`openhymnal` 和 [GADC](Corpus/audit/world/README.md#韩国散调片段)、[GuitarSet](Corpus/README.md#吉他实奏伴奏)、[乐器方向响应](Audio/README.md#长笛与大提琴的方向响应)、[双耳响应](Audio/README.md#三个房间的双耳脉冲响应)的压缩包。将 [When in Rome 固定提交的 ZIP](https://codeload.github.com/MarkGotham/When-in-Rome/zip/1c61fe41b8c2910296d7d2bcbf6476c7c1f2fe35) 保存为 `"$studies/source.zip"`，供[全曲乐句标记对照](Corpus/audit/README.md#独立和声文本的乐句标记)使用。从同一压缩包的 `Corpus/Early_Choral/Bach,_Johann_Sebastian/Chorales/278/` 按原字节取 `analysis.txt` 和 `remote.json`，存入 `"$studies/scores278/"`，供[BWV 436 末句核对](../Syntax/Harmony/Sources.md#bwv-436-末句)使用。各命令在输入时先检查文件摘要。含原谱、试次和原始录音的文件仅在本地使用。下列命令沿用上节的临时目录，并按[房间测量](Audio/README.md#三个房间的双耳脉冲响应)配置 NumPy 和 SciPy，另安装 h5py 3.13.0 和 Poppler 的 `pdftotext`。

[终止盲审](Corpus/audit/README.md#按拼写与乐句边界筛查正格终止)与独立乐句标记共用同一 ZIP 和边界库。[双向跨实验预测](Corpus/README.md#两项实验之间的旋律留出)需要完整的 `musical-expectation-data`，包括两项实验的 MIDI。[掩蔽](Audio/README.md#前向后向和联合掩蔽)使用论文表 2、3。[拨弦测量](Audio/README.md#演奏要求与全乐器频带)另需将 TU Berlin 第三版说明书 `0_Documentation.pdf` 与特征表、1a 和 1b 压缩包放在同一目录。

```bash
lake env python Services/Corpus/check_bach.py "$wheel" --analysis "$studies/scores278"
python Services/Corpus/roman.py "$wheel" "$detail/frames.db" "$work/rome.json" --rome "$studies/source.zip"
python Services/Corpus/cadences.py "$wheel" "$detail/frames.db" "$studies/source.zip" "$work/cadences"
python Services/Corpus/test_cadences.py --wheel "$wheel" --database "$detail/frames.db" --rome "$studies/source.zip" -v
python Services/Corpus/works.py "$studies" "$work/structures"
python Services/Corpus/guitarset.py "$studies/annotation.zip" "$work/guitar.jsonl"
python Services/Corpus/gadc.py "$studies/GADC_Zenodo_v1.1.0.zip" "$work/sanjo.json"
python Services/Audio/streaming.py "$studies/data.git" "$work/streaming.json"
python Services/Audio/masking.py "$work/masking.json"
features="$studies/3_Audio_Features.csv"
tones="$studies/1a_DirectivitiesSingleTones_SOFA.zip"
octaves="$studies/1b_Directivities3rdOctave_SOFA.zip"
manual="$studies/0_Documentation.pdf"
python Services/Audio/tones.py "$features" "$work/tones.json" --tones "$tones"
python Services/Audio/plucked.py "$features" "$tones" "$work/plucked.json" --octaves "$octaves" --documentation "$manual" --template "$work/techniques.json"
python Services/Audio/test_plucked.py --features "$features" --tones "$tones" --octaves "$octaves" --documentation "$manual" -v
repo="$studies/musical-expectation-data"
python Services/Corpus/expectation.py "$corpus" "$work/studies" --listeners "$repo" --stimuli
python Services/Corpus/cross_study.py "$repo" "$work/cross-study.json"
python Services/Corpus/test_cross_study.py --repo "$repo" -v
python Services/Corpus/praetorius.py "$work/hymns" --source "$studies/openhymnal"
lake env lean --run Services/Corpus/Audit.lean "$work/hymns" "$work/hymns.jsonl" --four 3
python Services/Corpus/praetorius.py "$work/hymns" --compare "$corpus" "$raw" "$work/hymns.jsonl"
lake env lean --run Services/Audio/Bands.lean > "$work/bands.json"
python Services/Audio/brir.py "$studies/TUI_InEar_BehindEar_BRIR_dataset.zip" "$work/bands.json" "$work/room.json"
python Services/Audio/directivity.py "$studies/1b_Directivities3rdOctave_SOFA.zip" "$work/bands.json" "$work/directions.json" --room "$work/room.json"
```

### 各地谱本与乐句标注

沿用 `work`。把 [Saraga 固定归档](Corpus/audit/world/README.md#saraga-的乐句与周期标注)保存为 `$studies/saraga.zip`。令 `sources` 指向外部原件目录，按[世界语料说明](Corpus/audit/world/README.md)中各节的文件名存放 SymbTr、DiArMaqAr、Shour、DaMuSc、甘美兰、古巴、西非、昆曲、尺八和韩国正乐原件。尺八纸谱另用 `pdftotext`。每项可独立复算。

[文渊阁本对读](Corpus/audit/world/README.md#文渊阁本的页标目录和句读)沿用上节的 `$work/repos/qupu.git`，在 `$sources` 下另备 `wyg.zip`、`images.zip`，使用 Python 3.12 和 ICU 74.2 的 `uconv` 核对正文与图像目录。[古琴谱面和实演标注](Corpus/audit/world/README.md#古琴谱面和实演标注)读取 `$sources/GQ39.zip` 的曲目表、32 份琴谱和 39 份演奏标注。

```sh
python Services/Corpus/saraga.py "$studies/saraga.zip" "$work/saraga"
python Services/Corpus/test_saraga.py --archive "$studies/saraga.zip" -v
python Services/Corpus/modal_paths.py "$sources" "$work/modal"
python Services/Corpus/shour_damusc.py "$sources" "$work/tunings"
python Services/Corpus/rhythm_scores.py "$sources" "$work/rhythm.json"
python Services/Corpus/cercle.py "$sources" "$work/cercle.json"
python Services/Corpus/east_asia.py "$sources" "$work/east-asia.json"
python Services/Corpus/qupu_pages.py "$work/repos" "$sources/wyg.zip" "$sources/images.zip" "$work/qupu-pages"
python Services/Corpus/test_qupu_pages.py --root "$work/repos" --text "$sources/wyg.zip" --images "$sources/images.zip" -v
python Services/Corpus/guqin.py "$sources/GQ39.zip" "$work/guqin.json"
python Services/Corpus/test_guqin.py --archive "$sources/GQ39.zip" -v
python Services/Corpus/jeongganbo.py "$sources" "$work/jeongganbo"
for name in modal_paths shour_damusc rhythm_scores cercle east_asia jeongganbo
do
  python "Services/Corpus/test_${name}.py" --sources "$sources" -v || exit 1
done
```

### 演奏视频与实播日志

按 [Media](Media/README.md) 核对原片版本、解码插件和浏览器。解码依赖 NumPy、GStreamer，实播依赖 Node、Playwright 和 Firefox。日志复验沿用该次播放的摘要，独立标注另从 `--annotations` 读取。

```sh
clip="$sources/piano_furElise01_v4.mp4"
python Services/Media/film.py "$clip" "$work/film"
python Services/Media/test_film.py --source "$clip" --run "$work/film" -v
```

### 论文原件与独立意见

安装 Poppler 的 `pdftotext` 后检查原件摘要、命题变更、目标重放与审阅状态。已有论文原件时另按[逐项版本核对](Formalization/README.md#逐项版本核对)登记。以下命令导出并回读[七例空表](Formalization/README.md#七例独立审阅)，实际意见由 `--responses` 另行读取。

```sh
python -m unittest discover -s Services/Formalization -p 'test_*.py' -v
python Services/Formalization/reviews.py --export "$work/blanks"
python Services/Formalization/reviews.py --collect "$work/blanks" --output "$work/pending.json"
```

[巴赫审计分母和原谱](Corpus/audit/README.md) · [R003 两套校验命令](Validation/README.md#r003-的两个规则集) · [实际刻谱与发声所需工具](IO/README.md) · [CI 全部命令](../.github/workflows/ci.yml)
