# 六个服务的输入与验证

所有命令都从仓库根目录执行。`import Musiclib` 提供乐谱、数学对象和风格规则。下列服务按需构建，输入文件、求解器和音频渲染器均在库外运行。

| 入口 | 输入和结果 | 验证范围 |
| --- | --- | --- |
| [IO](IO/README.md) | 在 `ScoreData`、MusicXML、MIDI 和 LilyPond 间转换，刻谱并合成音频。 | 保留指定 MusicXML 与 LilyPond 子集的拼写、时值和声部。MIDI 回读比较键号与起止 tick。 |
| [Audio](Audio/README.md) | 核对 `Spectrum` 与时间曲线的有理参数表示，先做 Swing，再做 Rubato，输出单声道 PCM WAV。 | Lean 排除频谱和时钟误配，WAV 测试检查帧数、静默段与非整数倍分音。采样率为 8000–192000 Hz，所有分音须低于采样率的一半。Python 使用浮点近似。 |
| [Validation](Validation/README.md) | 从谱中选择两个声部和一套规则，输出违规位置、软罚分及判定。 | `accepted_iff`、`certify_iff` 关联报告与 `ValidCounterpoint`。R003 的同一处平行五度在两套规则下分别触发软、硬违规。 |
| [Synthesis](Synthesis/README.md) | 用 Z3 为第一类对位、两声部赋格呈示、爵士 ii–V–I 和 Tihai 找可行解，导出谱与 Lean 证书。 | `ScoreTemplates` 在整张谱上复算后三种规则。另有 `FiniteSynthesis` 在可枚举模板域中证明最优罚分或全域无解。 |
| [Corpus](Corpus/README.md) | 从固定 music21 发行包导入巴赫 371 个编号，再从三个固定 Git 快照导入爵士独奏与和弦、Saraga 标签和南曲引子题名。 | 核对巴赫逐音定位、四声部片段和全部人声配对。[三库审计](Corpus/audit/world/README.md) 检查字节摘要并重算 CSV 和 JSON，Saraga 仅使用录音元数据。 |
| [Formalization](Formalization/README.md) | 用 `workflow.py` 将文献出处、固定命题和候选步骤绑定，`replay.py` 重放七个子命题。 | 内核检查证明和传递公理。语义审阅另存 `review.json`，七份均为 `pending`。 |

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
python Services/Formalization/replay.py
```

要检查一份独立导出的最优性证书，可运行多模板例子。`search.smt2` 是求解器输入，`Optimal.lean` 中的证明由 Lean 复查。

```sh
lake env python Services/Synthesis/finite_search.py --smt search.smt2 --certificate Optimal.lean
lake env lean --error=hasSorry Optimal.lean
```

## 固定语料与实谱复核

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
python Services/Corpus/boundaries.py "$work/frames.db" --build "$corpus" "$detail"
python Services/Corpus/roman.py "$wheel" "$work/frames.db" "$work/marks.json"
python Services/Corpus/reduction.py "$corpus" "$work/reduction.json"
python Services/Corpus/expectation.py "$corpus" "$work/expectation"
count=$(python Services/Corpus/masses.py "$work/masses" --wheel "$wheel")
test "$count" -eq 493
lake env lean --run Services/Corpus/Audit.lean "$work/masses" "$work/masses.jsonl" --four "$count"
python Services/Corpus/masses.py "$work/masses" --compare "$corpus" "$raw" "$work/masses.jsonl"
python Services/Corpus/world.py "$work/repos" --fetch --output "$work/world" --report "$work/report"
python Services/Corpus/test_world.py --root "$work/repos" -v
python Services/Corpus/align.py "$work/repos" "$work/aligned.jsonl" --meter "$work/meter.json"
python Services/Corpus/qupu_index.py "$work/repos" "$work/qupu.json"
```

## 本地原件的集成复算

`studies` 指向各自说明中列出的固定版本。目录下分别存放 `ABC`、`bach-wtc-fugues`、`musical-expectation-data`、`openhymnal` 和 [GADC](Corpus/audit/world/README.md#韩国散调片段)、[GuitarSet](Corpus/README.md#吉他实奏伴奏)、[乐器方向响应](Audio/README.md#长笛与大提琴的方向响应)、[双耳响应](Audio/README.md#三个房间的双耳脉冲响应)的压缩包。将 [When in Rome 固定提交的 ZIP](https://codeload.github.com/MarkGotham/When-in-Rome/zip/1c61fe41b8c2910296d7d2bcbf6476c7c1f2fe35) 保存为 `"$studies/source.zip"`，供[全曲乐句标记对照](Corpus/audit/README.md#独立和声文本的乐句标记)使用。从同一压缩包的 `Corpus/Early_Choral/Bach,_Johann_Sebastian/Chorales/278/` 按原字节取 `analysis.txt` 和 `remote.json`，存入 `"$studies/scores278/"`，供[BWV 436 末句核对](../Syntax/Harmony/Sources.md#bwv-436-末句)使用。各命令在输入时先检查文件摘要。含原谱、试次和原始录音的文件仅在本地使用。下列命令沿用上节的临时目录，并按[房间测量](Audio/README.md#三个房间的双耳脉冲响应)配置 NumPy 和 SciPy，另安装 h5py 3.13.0。

```bash
lake env python Services/Corpus/check_bach.py "$wheel" --analysis "$studies/scores278"
python Services/Corpus/roman.py "$wheel" "$work/frames.db" "$work/rome.json" --rome "$studies/source.zip"
python Services/Corpus/works.py "$studies" "$work/structures"
python Services/Corpus/guitarset.py "$studies/annotation.zip" "$work/guitar.jsonl"
python Services/Corpus/gadc.py "$studies/GADC_Zenodo_v1.1.0.zip" "$work/sanjo.json"
python Services/Audio/streaming.py "$studies/data.git" "$work/streaming.json"
python Services/Audio/tones.py "$studies/3_Audio_Features.csv" "$work/tones.json" --tones "$studies/1a_DirectivitiesSingleTones_SOFA.zip"
python Services/Corpus/expectation.py "$corpus" "$work/studies" --listeners "$studies/musical-expectation-data" --stimuli
python Services/Corpus/praetorius.py "$work/hymns" --source "$studies/openhymnal"
lake env lean --run Services/Corpus/Audit.lean "$work/hymns" "$work/hymns.jsonl" --four 3
python Services/Corpus/praetorius.py "$work/hymns" --compare "$corpus" "$raw" "$work/hymns.jsonl"
lake env lean --run Services/Audio/Bands.lean > "$work/bands.json"
python Services/Audio/brir.py "$studies/TUI_InEar_BehindEar_BRIR_dataset.zip" "$work/bands.json" "$work/room.json"
python Services/Audio/directivity.py "$studies/1b_Directivities3rdOctave_SOFA.zip" "$work/bands.json" "$work/directions.json" --room "$work/room.json"
```

安装 Poppler 的 `pdftotext` 后，执行 `python -m unittest discover -s Services/Formalization -p 'test_*.py' -v` 检查原件摘要、命题变更、目标重放与审阅状态。已有论文原件时另按[逐项版本核对](Formalization/README.md#逐项版本核对)进行登记和比较。

[巴赫审计分母和原谱](Corpus/audit/README.md) · [R003 两套校验命令](Validation/README.md#r003-的两个规则集) · [实际刻谱与发声所需工具](IO/README.md) · [CI 全部命令](../.github/workflows/ci.yml)
