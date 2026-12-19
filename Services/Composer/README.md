# Musiclib Composer

Composer 用 Python 创建版本化作品工程。`generate` 读取文字规格或结构化规格及材料，生成完整候选并选定一版。`sample` 只读取固定示例。项目的 `versions` 保存父版本、规格、谱面、操作和依赖。事件身份用 `id` 表示，时刻与时值采用以四分音符为单位的 `[分子, 分母]`。声部和拍位从 0 开始，改写窗口左闭右开。

[程序化音乐生成器设计方案](GENERATOR.md)说明从空谱作曲、固定主题配声和局部改写的验收条件。[八小节示例](generator_example.py)使用公开 SDK 依次生成两条旋律、固定其中一条重新配低音，再开放第 16 至 24 拍的低音音高。

## 安装和库外运行

Python 3.10 及以上版本可从仓库根目录安装。`python -m pip install .` 安装纯 Python 生成器。`midi` 安装 MIDI 交换依赖，`solver` 安装可选 Z3 后端，`render` 安装渲染所需的 Python 依赖。音频渲染另需 LilyPond、FluidSynth 和音色库。Lean 审计使用与仓库 `lean-toolchain` 匹配的已构建项目。

```sh
python -m pip install '.[midi]'
cd "$(mktemp -d)"
python - <<'PY'
from pathlib import Path
from Services.Composer import Plan, chord_tone_on_downbeat
p = Plan(key='C major', meter=(2,4), sections=[('A',2)], parts={'x':(60,67)})
p = p.rhythm('x', [[1,1],[2]]).harmony(['I','V']).require(chord_tone_on_downbeat('x'))
Path('plan.json').write_bytes(p.raw)
PY
musiclib-composer solve plan.json work.json --seed 11 --order harmony_first --checkpoint state.json
musiclib-composer verify work.json
musiclib-composer export work.json musicxml work.musicxml
musiclib-composer import musicxml work.musicxml imported.json
musiclib-composer package work.json delivery
musiclib-composer replay-package delivery
```

`solve` 在保存结果前复核选中方案。未找到可行解时返回 3，输出中的 `stop` 区分穷尽、超时和预算中止。断点文件为 `null` 表示已穷尽。恢复使用 `--resume state.json`，保持种子和顺序，增大累计预算 `--nodes` 和 `--solutions`。修改已有工程时将 `Selection.reopen(...)` 的计划写入 JSON，使用 `--parent work.json` 指定对应父版本。Python 的 `save_state=True` 和 `resume=...` 使用同一格式，外部建议函数不支持序列化。

## 程序化生成器

库外程序 [composer_sections.py](../../examples/composer_sections.py) 只导入公开 SDK。`run(seed)` 展开 A、B、A 回归和尾声四段，在 B 段转到 G 大调，在尾声回到 C 大调并要求完全正格终止。三个声部分别由小提琴、中提琴和大提琴演奏。文法给出时值与音的功能，求解器选择具体音高。程序提交第一版后，仅重开小提琴第 `[6,7)` 拍的音高，返回含两版的工程。以下命令在仓库根目录执行。

```sh
PYTHONPATH="$PWD" python examples/composer_sections.py 17 /tmp/sections.json
python -m unittest Services.Composer.test_generator_integration Services.Composer.test_generator_timeline
```

安装后运行 `python examples/composer_band.py 17 band.json`，生成主歌、副歌、桥段和副歌再现共八小节。第二版保留人声旋律、音节位置、鼓组及桥段外的事件，改写桥段和声、吉他和贝斯。可用 `--chorus 74 72 67 72 71 67 --words 沿河走到天明 --tempo 112` 更换副歌和速度。

安装后运行 `python examples/composer_movements.py 17 movements.json`。双乐章工程含 128 小节、8 个段落、16 个乐句。第一乐章开头两小节在 F 大调发展段上移五个半音、时值减半，第二乐章再现完整的 16 小节主题。第二版同步改写三处音高，第三版调整第 86 小节的节奏。程序检查未开放的事件、和声、低音、保存前的父版本及重读后的全部版本，并对回归、动机、转位、接缝、时长和帧提示分别注入错误。

下例直接从和声时段生成四声部终止，声部顺序为女高音、女低音、男高音、男低音。未指定节奏的声部随和弦换音。

```python
from Services.Composer import Chord, Plan, generator_certificate, solve, verify_plan

plan = Plan(key='C major', meter=(2, 4), sections=[('end', 1)],
            parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)})
plan = plan.progression([(1, Chord('V7')), (1, 'I')],
                        cadence='perfectAuthentic', chorale=True)
result = solve(plan, seed=17, max_solutions=1)
row = result.candidates[0]
assert verify_plan(plan, row.score, row.harmony)['status'] == 'passed'
proof = generator_certificate(plan, row.score, row.harmony)
assert 'chorale_checked' in proof['expected']
project = result.select(row).commit()
```

`progression` 的每项包含四分音符拍数和一个和弦或候选和弦列表，时段连续且覆盖全曲。`harmony_at` 在此模式下按时段编号，旧式 `harmony(['I', 'V'])` 按小节编号。`Chord('V7/V', 1)` 表示属调上的属七和弦第一转位，保存时写作 `V7/V@1`。三和弦可用 0 至 2，七和弦可用 0 至 3。普通模式支持 9、11、13 和弦，`keys={'B': 'G major'}` 只改变指定段的调。换调处要分开和声时段。`functional=False` 可关闭普通模式的功能进行筛选。每个时段起点核对和弦音，每次发声音变化都复核实际最低音与转位并写入 `bass_windows`，换和弦时逐声部检查前一时段末尾的导音和七音。低音织体跟随转位。库外示例在前七个时段分别提供两个和弦候选，末和弦固定为主和弦。

普通模式允许上方声部在和弦内部使用经过音。例如，C 大调原位主和弦上，持续的 C3 低音可以配合上方 C4、D4、E4 进行。若把 D4 降到 B2，实际最低音在这一切片变为 B2，`verify_plan` 会报告 `actual_inversion`，对应的 `span_i_checked` 也会记录失败。

`borrowed:IV` 从同主音的另一调式借用第四级和弦。C 大调中得到 F、A♭、C，`borrowed:IV@1` 以 A♭ 为低音。借用和弦须包含原调音阶以外的音，不能再附加副属目标。

`chorale=True` 支持按段换调和三和弦、七和弦内部的节奏细分。每个声部持续发声，任一声部换音时重新检查四部配置。跨调保持的音须在两侧使用同一拼写。额外检查拼写、声部排列、重复音、平行进行、超越与外声部同向进入纯音程。`cadence` 可取 `perfectAuthentic`、`imperfectAuthentic`、`half`、`phrygianHalf`、`deceptive`、`plagal`。单一调区且无细分时，四声部证书从 `certifiedScore` 调用 `Harmony.cadentialScore` 或 `Harmony.checks`。含换调或细分时，证书用 `Harmony.readScore` 读取发声窗口，逐窗检查配置与声部进行，在和弦边界检查解决音。终止式使用最后两个和弦的起点。固定拍号的完整小节使用 `Plan` 版本 2，弱起或变拍使用版本 3，版本 1 保留原证书和重放规则。普通模式的 `span_i_checked` 从实谱检查和弦音和转位，`function_i_checked` 检查启用的功能进行，`resolution_i_j_checked` 读取边界两侧第 j 声部的音，`cadence_checked` 在指定终止时读取末和弦起点的首声部。边界前为休止时无待解决音，须解决的音接休止时判为失败。

新版证书从 `certifiedScore` 读取事件。Python 先按原产生式和上下文展开候选，Lean 逐叶检查硬文法和乐句的时值、和弦音 C、音阶音 S、趋近音 A、休止 R、指定音级集合 L 和任意实音 X。轮廓、织体、伴奏型和回归各有独立声明。回归把跨段持续音按段界裁切。`phrase` 与同一时段的逐小节文法或织体节奏冲突时会拒绝输入，硬文法与织体节奏也须分开。`test_generator_timeline.audit_cases()` 返回可传给 `audit_generator` 的正反例，`audit_tampering` 只替换正例的谱面再交由内核检查。

`phrase(part, section, grammar)` 整段推导，替换同一声部同一段的文法即可重新生成。`A(1)` 可以趋向下一小节的音。`develop(part, (start, end), at=...)` 关联两个完整事件窗口，支持 `transpose`、`axis`、`reverse` 和 `stretch`。`period` 共享句首动机并分别收在第五级、第一级。`sequence` 按指定半音步长模进。`contour` 的 `peak` 指定唯一最高音的绝对起拍，`ending` 指定末音级数。`canon('x', 'y', delay=1, transpose=7)` 逐事件比较延迟一拍的重叠区间，包括休止和时值。直接移调的动机证书同时核对 `Phrase.sameMotive` 的判定结果，该判据要求至少两音、无休止、拼写音程和节奏相同。

如果源声部已用 `line` 绑定，或 `rhythm` 只有一种节奏，`canon` 会为尚未编排的目标声部自动生成起始休止和后续时值。延迟窗口须在源声部事件边界结束。目标声部已有材料或源节奏仍有多种选择时，`canon` 对现有两个声部施加窗口约束。

`plan.first_species('cp', cantus='cf', motion=(15,30), max_perfect=4)` 采用 Strasheela 第一类对位示例的音程规则。两声部至少各有两个音，起止时间逐音相同，全程无休止。`motion` 限定对位声部相邻音高差绝对值的总和，单位为半音，包含上下限。`max_perfect` 限定完全协和音程的个数。首尾音程、同向进入完全协和音程、旋律音程和纵向协和均从实谱复核。音阶及终止前变化音由调用方通过 `music_rule` 指定，完整实例见 `examples/composer_fux_peer.py`。

仅枚举固定定旋律上逐音对齐的音高时，调用 `first_species_rows([60,62,60], [[67,72],[69,71],[72]], motion=(2,2), max_perfect=2, max_solutions=None)`，得到 `rows=[[72,71,72]]`。第二个参数按位置提供非空 MIDI 音高域，单元素域可固定音高。每个出栈的前缀计一个节点，包含空前缀和完整解。默认 `max_nodes=50000`、`max_solutions=1`。`stop` 记录 `max_nodes`、`max_solutions` 或 `exhausted`，`complete` 表示搜索栈已清空。需要其他乐理规则、成谱和证书时使用 `solve(plan)`。

`polyphony()` 检查共同发声时段的平行纯音程和不协和音，支持经过音、辅助音、倚音、延留音、先现音和逸音。证书逐对调用 `Polyphony.inspectPair` 和 `parallelTimes`。`texture` 按段指定 `melody`、`bass`、`accompaniment` 或 `silent`，伴奏型以从 1 开始的和弦音序号表示，0 为休止。`orchestrate` 为每个声部指定 `violin`、`viola`、`cello`、`flute` 之一，可用 `('viola','pizzicato')` 选择奏法。`Instruments.Chair.valid` 按声部检查实际谱面。MIDI 导出使用对应的 GM 音色编号 40、41、42、73。

`learn_style(score, license='CC0', version='1', harmony=['I','V'], width=2, phrases=[2])` 按每小节两拍统计和声、拍位、相邻音程、句首、句尾和句长。`phrases` 指定分句起拍，休止也触发分句。求解器按整段乐句或小节节奏候选中连续实音的长度，取训练频数的平均值降序排列，同分时保留原顺序。`plan.style(model, enabled=False)` 关闭模型排序。比较可行集合时使用 `max_solutions=None` 并确认两次搜索都耗尽有限域。`record['deletions']` 中 `phase='rhythm'` 的记录给出节奏定值前的时段支持剪枝，可与 `propagate=False` 对照。证书源码生成与 Lean 内核审计分别记录，包复验从版本工程重新生成源码与声明清单。

`plan.rhythm_map('line', [[[1, 1], [2]], [[2]]])` 为两个 2/4 小节分别指定候选，第一小节可用两个四分音符或一个二分音符，第二小节只用一个二分音符。每组候选须填满对应小节的实际时长，可以混用 `Note` 和 `Rest`。`plan.layers('A', minimum=1, maximum=2)` 限制 A 段任一共同发声时间窗内有一至两个声部发声，包含从前段延续的音。`candidate.evidence['layers']` 记录每个窗口的起止拍和实际声部数。

对已登记的软规则，`plan.prioritize('cadence', ['range', 'motion'])` 先最小化 `cadence` 的有理数代价，再最小化 `range` 与各声部 `motion` 的加权和。每个软规则标识必须出现一次。`candidate.objective` 返回按优先级排列的元组，`candidate.cost` 仍给出全部加权代价之和。`result.best_explored` 对已探索候选按元组排序，未指定优先级时按总和排序。确认有限域最优需要 `result.record['status'] == 'optimal_in_domain'`。

`plan.bind('lead', score=build_score([[60, 62, None]]), fit='loop')` 将单声部材料按全曲实际长度循环，末次循环在曲尾截断。`fit='crop'` 只裁切较长材料，`fit='pad'` 在较短材料后追加一段休止。裁切或循环改变总长度时，先合并同一拼写音高的 `tie='start'`、零个或多个 `continue` 和 `stop`。`source_ids` 按顺序保留整条延音线的来源标识，`trimmed` 以合并后的时值计算。延音链不完整、音高变化或力度与奏法冲突时拒绝绑定。默认 `fit='exact'` 保留原事件标识并要求总时值相等。其余三种模式给每次出现分配独立标识，原谱保存在 `plan.data['bindings']`，`candidate.evidence['bindings']` 记录源谱摘要、来源事件、循环轮次、实际时值和末音裁切量。重读工程时 Python 根据原谱重算绑定关系。

`diverse_candidates` 从已生成的可行候选中选出多份谱面。先选 `objective` 最小的方案，此后每次选择与已选集合的最小差异最大的方案。差异相同时按 `objective` 和生成顺序选择。每个声部的每个起拍最多计一次差异，比较事件是否存在、结束拍位和拼写音高，计入休止及与窗口相交的延音，忽略事件 ID 和演奏参数。与任一已选方案的差异小于 `min_changes` 时跳过该候选，返回数量可能小于 `limit`。

```python
from Services.Composer import Note, Plan, diverse_candidates, solve

plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'lead': (60, 61)})
result = solve(plan.line('lead', [Note(), Note()]), max_solutions=None)
variants = diverse_candidates(result, parts=['lead'], beats=plan.span('A'), limit=3, min_changes=2)
assert len(variants) == 2
project = result.select(variants[1]).commit()
```

`restore_selection(project)` 从原生工程当前版本恢复已选候选。恢复时核对版本摘要、生成器身份、全部祖先版本、实谱规则和赋值记录。恢复后的候选独立持有数据，后续调用 `reopen` 开放选区，再将新候选 `commit(project)` 写入父工程。保存和重新读取工程后可重复这一流程。搜索耗尽时断点为 `null`，CLI 显式指定该断点会报错，继续搜索需要未耗尽的断点对象。

```python
from pathlib import Path
from tempfile import TemporaryDirectory
from Services.Composer import Note, Plan, read_project, restore_selection, solve, write_project

plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts={'lead': (60, 64)})
result = solve(plan.line('lead', [Note(60), Note([62, 64])]), max_solutions=1)
project = result.select(result.best_explored[0]).commit()
with TemporaryDirectory() as directory:
    path = Path(directory) / 'piece.json'
    write_project(project, path)
    project = read_project(path)
    selected = restore_selection(project)
    edit = selected.reopen(part='lead', beats=(1, 2), fields=['pitch'])
    result = solve(edit, max_solutions=1)
    result.select(result.best_explored[0]).commit(project)
    write_project(project, path)
    assert len(read_project(path)['versions']) == 2
```

安装下节依赖后，在仓库根目录运行以下命令。最后一条命令在已构建 Lean 依赖的 218 或 CI 执行，审计输出目录须为新目录。

```sh
python -m unittest Services.Composer.test_generator
python -m Services.Composer.generator_example _out/generator
python -m Services.Composer.acceptance _out/generator-audit --lean-root "$PWD" _out/generator/piece.zip
```

`melody-0.json` 与 `melody-1.json` 保存各自的配声、求解记录和复验结果。示例从种子 17 开始尝试最多 12 个种子。每条旋律至少含五种音高，单个音高最多占一半，两条旋律至少一半的位置音高不同。`revision.json` 保留固定旋律后的父版本与局部改写版本，低音在第 16 至 24 拍内至少改变一个音。`metrics.json` 分列两次选中的旋律求解、固定旋律配声和局部改写的耗时、节点、规则删值和内存。`piece.zip` 含常规证书与生成器证书，`audit.json` 用 `proof` 和 `generator_proof` 分别关联两份源码及其公理报告。

安装后可在仓库外运行以下程序，生成 D 大调三小节旋律并从成谱复查规则。

```python
from Services.Composer import Plan, current, final_degree, in_scale, solve, verify

plan = Plan(key='D major', meter=(3, 4), sections=[('A', 3)], parts={'reed': (62, 69)})
plan = plan.rhythm('reed', [(1, 1, 1)]).require(in_scale('reed')).require(final_degree('reed', 1))
result = solve(plan, seed=21, max_solutions=2)
if not result.feasible:
    raise RuntimeError(result.record['stop'])
project = result.select(result.best_explored[0]).commit()
version = current(project)
print(result.record['status'], verify(version['score'], version['spec'])['status'])
```

`max_solutions` 限制收集的可行解数。遇到 `budget_exhausted` 时，`best_explored` 仅比较已检查的候选，`record['unexplored']` 保存未搜索分支。`generator.json` 的 `scope` 分列直接核对成谱、核对投影、仅经 Python 检查及未覆盖的性质。

`solve(plan, order='segmented')` 先选择各段节奏，再选择和声与音高。两个阶段均按段落顺序搜索，段内优先处理剩余取值最少的变量。所有段落共用约束网络和回溯栈，后段无解时可重选前段取值。`record['section_boundaries']` 记录每次跨段时两侧的事件、和声、待解约束和跨段共享关系。同一边界的多条记录对应不同搜索分支。

`solve_sections(whole, {'A': opening, 'B': ending}, max_backtracks=2, max_nodes=50000)` 按有序分区逐段求解。各段提供独立的 `Plan` 或接收 `SectionState` 返回 `Plan` 的函数。段界须对齐和声时段，声部顺序和调区须与全曲一致，显式事件标识须全曲唯一。`incoming` 传递前段末事件，`previous_key`、`previous_chord` 和 `key` 标识调区及和声边界，`themes` 和 `remaining` 记录共享主题和剩余音头数。所有段共用节点预算，恢复一次局部搜索计一次回溯。`record['attempts']` 逐次登记冻结前缀、重开范围与冲突。拼谱通过 `verify_plan` 后才返回 `score`。无解结论限于各段构造函数提供的候选域。

### 相对音高的移调与倒影

`Note(66)` 固定为升 F，`Note([66])` 只限定 MIDI 音高，在严格四部中按所在和弦选择拼写。例如从升 F 大调换至降 G 大调时，重新起音可以从升 F 改写为降 G，跨界保持的同一事件只能使用一种拼写。

通过 `line` 指定的材料包含变换参数时，`relative_i_j_checked` 从实谱读取第 i 声部第 j 个事件的起止拍位和音高。音阶与和弦音序列来自上下文投影，前音关系按实谱回溯到最近的发声音。`rhythm_map` 中的候选选择和相对音高关系由 Python 复算。

`Relative('degree', 3)` 取调式第三级，`Relative('chord', 3)` 取起音时和弦的第三个音。`Relative('previous', 2)` 从前一个实音上行两个半音，跳过中间的休止。下例先上移三个半音并将时值减半，再以 MIDI 65 为轴作倒影，最后上移两个半音。倒影使上行两半音变为下行两半音。`resolve_pattern` 在给定和声下直接计算音高，`solve` 可以保留相对音高与和声一起求解。

```python
from fractions import Fraction
from Services.Composer import Note, Plan, Relative, Rest, resolve_pattern, solve, transform, verify_plan

line = [Note(Relative('degree', 3), id='start'), Rest(),
        Note(Relative('previous', 2)), Note(Relative('chord', 3))]
first = transform(line, transpose=3, stretch=Fraction(1, 2))
moved = transform(first, axis=65, transpose=2)
harmony = ['I', 'V']
resolved = resolve_pattern(moved, key='C major', harmony=harmony, width=1, low=60)
assert resolved[0].origin[0]['source'] == 'start' and resolved[-1].origin[-1]['chord'] == 'V'
plan = Plan(key='C major', meter=(1, 4), sections=[('A', 2)], parts={'x': (63, 68)})
plan = plan.harmony(harmony).line('x', moved)
result = solve(plan, max_solutions=None)
chosen = next(c for c in result.candidates if c.harmony == harmony)
voice = chosen.score['voices'][0]
assert [e['pitch'] for e in voice] == [e.pitch if isinstance(e, Note) else None for e in resolved]
assert all(e['duration'] == [1, 2] for e in voice)
assert verify_plan(plan, chosen.score, chosen.harmony)['status'] == 'passed'
```

### 独立声部拍号

`polymeter` 按声部小节安排节奏。`meter_changes` 的键为从零开始的声部小节序号，`pickup` 是首小节的实际拍数。总谱与各声部的结束时刻必须相同。和声时段和选区按总谱拍位计算。`chord_tone_on_downbeat` 默认使用总谱强拍。指定 `grid='part'` 时，独立拍号声部的每个完整小节都须以当时和声的和弦音起奏，跳过弱起小节。每个小节的起音与音高由 Lean 从谱面核对，声部小节边界与和弦音集合由 Python 提供。MusicXML 总谱和分谱保留各声部拍号，MIDI 与 LilyPond 的损失报告列出 `part_meters`。

```python
from Services.Composer import Plan, chord_tone_on_downbeat, current, exchange, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 62), 'b': (48, 48)})
plan = plan.polymeter('x', meter=(3, 4), bars=4, rhythms=[[1, 2], [3], [2, 1], [3]])
plan = plan.require(chord_tone_on_downbeat('x', grid='part'))
assert plan.part_boundaries('x') == (0, 3, 6, 9, 12)
assert plan.part_boundaries('b') == (0, 4, 8, 12)
result = solve(plan, max_solutions=1)
version = current(result.select(result.candidates[0]).commit())
assert 'part_meters' in exchange(version, 'musicxml')[1]['checked']
```

### 四声部延留音

`chorale='figured'` 时，可在非首和弦中指定一个上方声部延留前一和弦的实音。`slot` 是从零开始的和弦序号。准备音与保持音必须属于同一事件。解决音在新和弦结束前下行一个自然音级，距离为一或两个半音。默认在新和弦中点解决，已有节奏材料时按实际时值检查。

```python
from Services.Composer import Plan, solve, suspension

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
            parts={'s': (76, 77), 'a': (67, 69), 't': (60, 60), 'b': (48, 53)})
plan = plan.progression([(2, ['I', 'IV']), (2, 'I')], chorale='figured')
plan = suspension(plan, 's', slot=1)
candidate = solve(plan, max_solutions=1).candidates[0]
assert candidate.harmony == ['IV', 'I']
assert [e['duration'] for e in candidate.score['voices'][0]] == [[3, 1], [1, 1]]
```

### 生成、补全和局部改写

安装 SDK 后，从仓库根目录运行以下示例。每个程序都会保存并重读原生工程。

- `python examples/composer_completion.py 17 completion.json` 用相同规则生成两份不同的三声部谱，再分别固定旋律、低音或和弦补全。`completion.json` 保存固定旋律的原版和第二小节从 IV 改配为 ii 的版本。另四份工程的文件名分别含 `empty`、`alternative`、`bass` 和 `chords`。替换旋律时，第二小节须兼容两种和弦。
- `python examples/composer_jazz.py 17 jazz.json` 在 Dm7–G7–Cmaj7 上生成旋律，锁定低音后依次替换 G7 小节的旋律文法和钢琴伴奏。可追加 `--bass 50 43 48 --direction 1 --melody-weights 1 6 --piano-weights 1 6` 调整低音、趋近方向和两组权重。
- `python examples/composer_counterpoint.py 17 counterpoint.json` 按六小节固定节奏生成二声部卡农，答句延迟四拍、低八度进入，含跨小节的 4–3 延留。`counterpoint.empty.json` 保存自由生成的谱面，`counterpoint.json` 保存给定低声部补全和只改高声部第五小节的两版。`--answer 52 50 52 55 53` 指定答句。若固定答句没有局部替代解，脚本报告无解并退出。
- `python examples/composer_modes.py 17 modes.json` 在五声音阶和四拍节奏周期上叠加全音程十二音列，把中段的倒影改为逆行倒影。追加 `--mode dorian-v1 --cycle 3 --opening do me --prefix 0 1 3 --form R` 可固定多利亚调式的开头和音列前三个音级，补全后将中段改为逆行。

### 骨干音变奏

`develop` 默认逐事件核对时值和音高。传入 `anchors` 时，每对序号指定源窗口和目标窗口中的一个实音。序号从零开始，休止占位。使用 `reverse=True` 时先逆行源窗口再编号。一个源音可用于多个目标位置，每个目标位置只允许指定一次。`stretch` 仍决定目标窗口的总长。省略的源事件和自由的目标事件分别记入覆盖表的 `omitted` 和 `free`。

在已开放音高编辑的目标乐句上使用 `develop(..., replace=True)`，可按源声部、源区间、目标声部和目标区间替换一条变奏规则。源与目标区间须与原规则一致。未匹配或匹配多条时会报错。其他动机关联和声明顺序保持不变。默认调用仍追加规则。

```python
from Services.Composer import Note, Plan, evidence_coverage, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 72)})
plan = plan.line('x', [Note(60), Note(62), Note(64), Note(67),
                       Note(), Note([63, 65], '1/2'), Note(duration='1/2'), Note(), Note()])
plan = plan.develop('x', (0, 4), at=4, anchors=[(3, 0), (0, 2), (2, 3), (3, 4)], transpose=2)
result = solve(plan, max_solutions=None)
assert len(result.candidates) == 2
picked = result.candidates[0]
coverage = evidence_coverage(plan, picked.score, picked.harmony)
mapping = next(r for r in coverage['rules'] if r['rule']['kind'] == 'motive')['instances'][0]
assert len(mapping['free']) == len(mapping['omitted']) == 1
```

### 交换两个声部的乐句

`Selection.swap_parts` 在指定区间交换已选实谱的音高、时值和休止。两条 `line` 的事件数可以不同，区间端点须同时落在两条谱线的事件边界。每个移入事件获得新 ID，`origin` 保留原有变换记录，并追加父版本、源事件、起拍和声部。窗口外的事件身份、和声、音域与乐器分配保持不变。锁定、绑定和鼓组谱线不能交换，移入材料超出目标音域时求解无解。

```python
from Services.Composer import Note, Plan, Rest, current, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)],
            parts={'x': (55, 79), 'y': (55, 79)})
plan = plan.line('x', [Note(60, 4), Note(67, 3), Rest()]).line('y', [Note(64, 4), Note(65, 4)])
result = solve(plan, max_solutions=1)
selection = result.select(result.candidates[0])
project = selection.commit()
edit = selection.swap_parts('x', 'y', beats=plan.span('B'))
revision = solve(edit, max_solutions=1)
revision.select(revision.candidates[0]).commit(project)
assert current(project)['score']['voices'][1][-1]['pitch'] is None
```

### 问句与答句的分段终止式

`section_cadence_i_checked` 以段落边界和和弦候选表为输入，在实谱上核对末尾两个时段的和弦选择、起点实音、各发声窗口的最低音和到达时的旋律音。段末两个和弦的起点均要求所有和声声部的实音属于相应和弦。延留音可安排在这两个时段之外。

`section_cadence` 用段落路径指定终止式。先用 `progression` 设置和声时段，段末须有两个完整落在段内的连续和声时段。下例的问句和答句各占一个 2/4 小节。问句要求半终止，第二拍从 V7 和 V 中选出 V。答句要求完全正格终止，最高声部从 G4 和 C5 中选出主音 C5。

```python
from Services.Composer import Note, Plan, section_cadence, solve, verify_plan

plan = Plan.movements(key='C major', meter=(2, 4), parts={'top': (60, 76), 'bass': (36, 54)},
                      movements={'I': {'period': {'question': 1, 'answer': 1}}})
plan = plan.progression([(1, 'I'), (1, ['V7', 'V']), (1, 'V'), (1, 'I')])
plan = plan.line('top', [Note(64), Note(67), Note(67), Note([67, 72])])
plan = plan.line('bass', [Note(k) for k in (48, 43, 43, 48)])
question, answer = 'I/period/question', 'I/period/answer'
plan = section_cadence(plan, question, 'half')
plan = section_cadence(plan, answer, 'perfectAuthentic')
candidate, = solve(plan, order='segmented', max_solutions=None).candidates
assert candidate.harmony == ['I', 'V', 'V', 'I']
report = verify_plan(plan, candidate.score, candidate.harmony)
checks = {c['section']: c for c in report['section_cadences']}
assert report['status'] == 'passed' and all(c['valid'] for c in checks.values())
assert checks[question]['slots'] == [0, 1] and checks[answer]['pitch'] == 72
```

### 确定性材料与全音程序列

`resolve_pattern` 在等长和声时段内按起音位置解析音级、和弦位置和相对前一发声音的半音数。`low` 指定音级和和弦音所在的十二半音区间下界。前音关系保留实际半音距离。解析结果可传入 `Plan.line`，涉及未知音高、规则或偏好时使用 `solve`。

`all_interval_rows` 默认固定首音为 0，要求十二个音级和十一个非零模十二有向音程各出现一次。传入长度为 12 的列表固定任意位置，`None` 留给搜索。`complete` 表示是否穷尽，`stop` 区分 `exhausted`、`max_nodes` 和 `max_solutions`。

```python
from Services.Composer import Note, Relative, all_interval_rows, generate, resolve_pattern

pattern = [Note(Relative('chord', n)) for n in (1, 3, 2, 1)]
line = resolve_pattern(pattern, key='D major', harmony=['I', 'V'], width=2, low=60)
rows = all_interval_rows([0, 1] + [None]*10, max_solutions=2)
project = generate('serial', material={'row': rows['rows'][0]}, count=1)
```

### 歌词与起音位置

`Plan.lyrics` 指定声部与按时间升序排列的音节。每个位置都须有新音起奏，休止和前音延续会排除该节奏方案。位置从全曲起点算起，以四分音符为 1。未指定音节的音符可自由生成。局部改写保留音节位置，MusicXML 只在跨小节延音的首段写入歌词。绑定的固定事件须已含匹配的 `source.syllable`。`lyric_onsets_i_checked` 直接检查第 i 个声部在各指定拍位是否起音，音节文字由 Python 逐项核对。

```python
from Services.Composer import Plan, solve

song = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'song': (60, 72)})
song = song.rhythm('song', [[2], [1, 1]]).lyrics('song', [(0, '晨'), (1, '光'), (3, '远')])
voice, = solve(song, max_solutions=1).candidates
assert [s['actual'] for s in voice.evidence['lyrics']['song']] == ['晨', '光', '远']
```

### 多声部节奏型优化

`optimize_rhythm` 为每个声部选择一组互不相同的整数时值，按指定次数重复。每个声部从 0 起音，末音结束时间的极差不超过 `max_distance`。目标为音符总数减去不同起音时刻数。该函数独立求解节奏，返回的 `voices` 按声部列出展开后的时值。

```python
from Services.Composer import optimize_rhythm

rhythm = optimize_rhythm([2, 4, 3], [4, 2, 3], max_duration=11, max_distance=8, max_nodes=20000)
assert rhythm['complete'] and rhythm['improvements'][-1]['cost'] == rhythm['lower_bound'] == 2
```

`max_nodes` 同时计入节奏型枚举和组合搜索，`timeout_ms` 限制运行时间。预算用尽时 `complete` 为 `False`。`improvements` 按发现顺序保存逐次改进的解，列表为空表示尚未找到可行解。只有搜索完成且列表为空时才能判定无解。

`end_units` 指定每个声部的总时值，单位与 `max_duration` 相同。`Plan.optimized_rhythm` 按声部名顺序写入最后一次改进的节奏，保留跨小节长音，音高由 `solve` 求解。`unit` 以四分音符为 1。默认精确填满全曲，`fit='pad'` 只在较短声部末尾补休止。每个事件的 `origin` 保留来源声部、序号、单位和时值，补入的休止标明 `fit='pad'` 与增加的时长。已有声部材料和超长节奏会被拒绝。

```python
from Services.Composer import Plan, optimize_rhythm, solve

plan = Plan(key='C major', meter=(3, 4), sections=[('A', 2)],
            parts={'lead': (60, 72), 'bass': (36, 48)})
rhythm = optimize_rhythm([2, 3], [2, 2], max_duration=5, end_units=12)
plan = plan.optimized_rhythm(['lead', 'bass'], rhythm, unit='1/2')
candidate, = solve(plan, max_solutions=1).candidates
assert [len(row) for row in candidate.score['voices']] == [4, 6]
```

`solve_rhythm` 联合搜索节奏与全谱。每个声部精确填满工程。某个节奏无法满足和声、音域、演奏者等硬约束时，搜索继续尝试其他节奏。下例的低音必须在第二拍换根音，先尝试的 `[2, 1]` 会被排除。

```python
from Services.Composer import Plan, solve_rhythm

plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={'bass': (48, 55)})
plan = plan.progression([(1, 'I'), (2, 'V')], functional=False)
result, report = solve_rhythm(plan, ['bass'], [2], [1], unit=1, max_duration=2)
assert result.feasible and report['improvements'][-1]['voices'] == [[1, 2]]
```

`report['nodes']` 合计节奏型枚举、组合搜索和全谱求解的节点数，`score_nodes` 单列全谱节点。`complete` 仅指已确定满足全谱硬约束的最小起音重合代价或已穷尽无解。每种节奏取首份可行谱，不优化全谱的软偏好。预算耗尽时保留已找到的结果，无候选时 `result` 为 `None`。

对已选定的旋律，可用 `reopen` 开放时间范围，再向 `solve_rhythm` 或 `optimized_rhythm` 传入相同的 `beats`。改写范围必须落在原事件边界上。局部替换适用于 `line` 和优化器生成的有音高声部，保留范围外事件的标识和时间。材料绑定、鼓轨和已有节奏候选域不支持此操作。

```python
from Services.Composer import Note, Plan, solve, solve_rhythm

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': (60, 72)})
base = solve(plan.line('lead', [Note(), Note(duration=2), Note()]), max_solutions=1)
selected = base.select(base.candidates[0])
project = selected.commit()
edit = selected.reopen(part='lead', beats=(1, 3), fields=['rhythm'])
revision, report = solve_rhythm(edit, ['lead'], [1], [2], unit=1, beats=(1, 3))
project = revision.select(revision.candidates[0]).commit(project)
assert len(project['versions'][-1]['score']['voices'][0]) == 4
```

### 带节点预算的序列搜索

`search_sequence` 把当前前缀传给候选函数，按 `preference` 得分从高到低尝试下一项。`interval_series` 搜索全音程序列，首音为 0，末音为 `size // 2`，每个音级和每个非零有向音程各用一次。`workers=2` 配合默认 `scheduling='static'` 时，在首次分支处对半分配节点预算。`scheduling='dynamic'` 时两个进程共享一次根节点展开。每批结束后，若只剩一个进程有多个待搜索分支，另一个进程接手最早推迟的分支。各分支保留尚未尝试的候选，未使用的节点预算在下一批重新分配。程序按分配顺序收集同批结果。单进程始终按深度优先顺序搜索。自定义回调需可由子进程导入。`max_nodes` 表示预算耗尽，`infeasible` 表示已穷尽搜索域。

```python
from Services.Composer import interval_series, search_sequence

if __name__ == '__main__':
    row = interval_series(8, max_nodes=10000, workers=2, scheduling='dynamic')
    assert row['status'] == 'feasible' and len(set(row['witness'])) == 8
    assert row['scheduling'] == 'dynamic'
    result = search_sequence(3, lambda prefix: [p for p in (60, 64, 67) if p not in prefix],
                             preference=lambda prefix, pitch: pitch)
    assert result['witness'] == [67, 64, 60]
```

`optimize_sequence` 在单进程内延续首解搜索，按 `cost` 对完整序列求最小值。每找到一个解，优先探索最早推迟的分支。`continuation_preference` 控制首解后新展开的节点，省略时沿用 `preference`。`first` 和 `best` 分别记录首解和已经找到的最低代价解。`improvements` 只保留首解和严格改善代价的步骤。`stop='max_nodes'` 表示尚有分支，`stop='exhausted'` 表示搜索完成。

```python
from Services.Composer import optimize_sequence

result = optimize_sequence(3, lambda prefix: [p for p in (60, 62, 67) if p not in prefix],
                           cost=lambda row: abs(row[-1] - 60), max_nodes=32)
assert result['first']['cost'] == 7
assert result['best']['cost'] == 0
assert result['stop'] == 'exhausted' and result['solutions'] == 6
```

### 二声部卡农

`solve_canon` 在 C 大调内搜索两条旋律的节奏和音高。四分音符等于 4 个时间单位，`delay` 是答句进入前的休止长度，`imitate` 指定模仿音符数，`transpose` 以半音计。节点预算计入可行的时值选择和尝试的音高。`status` 区分 `solved`、`infeasible` 和 `node_limit`。`evidence` 复核生成计划中的时值、音域和模仿关系，经过音及对位窗口另由 `examples/composer_canon_peer.py` 检查。

```python
from Services.Composer import Canon, Note, Plan, solve, solve_canon

canon = solve_canon(Canon(counts=(5, 3), delay=12, imitate=2), max_nodes=1000000)
assert canon.status == 'solved' and canon.rhythms > 1
assert canon.evidence['status'] == 'passed' and len(canon.score['voices']) == 2
length = canon.plan.boundaries[-1]
plan = Plan(key='C major', meter=(2, 4), sections=[('A', int(length / 2))],
            parts={'x': (48, 84), 'y': (48, 84), 'bass': (48, 48)})
plan = plan.line('bass', [Note(48, length)])
assert solve(canon.apply_to(plan, ('x', 'y')), max_solutions=1).feasible
```

`apply_to` 按先行声部、应答声部的顺序写入空闲声部，并将模仿关系加入工程。局部替换时先对两个声部开放节奏编辑权限，传入 `beats=(start, stop)`。窗口长度必须等于卡农长度，边界须与原事件对齐。

### 固定旋律、微分音和动机配和声

`harmonise` 枚举大调单声部旋律的和弦标记。各时段在音符边界处划分，可选 I、ii、iii、IV、V、V7、vi。经过音和辅助音可以离开和弦，两个非和弦音不能相邻。相邻和弦须有共同音，V7 改换和弦时根音上行纯四度，首尾根音相同。使用 `functional=False`，其他规则须交给通用求解器。

```python
from Services.Composer import Note, Plan, harmonise

melody = Plan(key='C major', meter=(4, 4), sections=[('A', 4)], parts={'lead': (48, 84)})
melody = melody.line('lead', [Note(p, d) for p, d in [(60,3),(62,1),(64,2),(62,1),(60,1),(59,3),(62,1),(60,4)]])
choices = ['I', 'ii', 'iii', 'IV', 'V', 'V7', 'vi']
progressions = list(harmonise(melody.progression([(4, choices)] * 4, functional=False)))
assert set(progressions) == {('I','I','V','I'), ('I','I','V7','I')}
```

`partch_progression` 在 72 平均律中使用 Partch 七限和弦表，返回从高到低的四声部音高和频率。A4 对应第 414 级和 440 Hz。`min_steps` 按每个上声部的相邻衔接统计，级进距离至多 12 级。无解时返回空列表。

```python
from Services.Composer import current, partch_progression, partch_project, render_partch, verify_partch

chords = partch_progression(count=10, min_root_positions=6, min_steps=7)
project = partch_project(chords, durations=['1/2', '3/2'] * 5, bpm=120)
version = current(project)
assert verify_partch(version)['rows'] == chords
report = render_partch(version, 'partch')
assert len(report['pitches']) == 40
```

`partch_project` 为每个和弦指定一个以四分音符为单位的时值。`verify_partch` 从原始和弦重建并核对四声部、频率、时值和谱面摘要。`render_partch` 直接按原生频率合成四条正弦波分轨和 `native-mix.wav`。常规 `render` 同时输出原生音频与十二平均律近似音频。MIDI、MusicXML 和 LilyPond 采用最近的半音，正好居中时向上取整。交付包在 `tuning.json` 保存原生调律，在 `projection.json` 记录调律损失。`partch_certificate(version)` 从实谱生成 `partch.lean` 和声明清单 `partch.json`。Lean 检查整数音级、半音投影、时值、和弦、连接和级进计数。浮点频率与音分由 Python 复核。

`partch_progression` 的 `fixed` 按和弦列出四声部音级，用 `None` 表示待补的音。`rewrite_partch` 只改写从 0 开始计数的左闭右开和弦区间，向工程追加一个版本。默认要求音级有变化。改写时可指定全曲原位和弦及级进次数下限，默认均为 0。

```python
from Services.Composer import partch_progression, partch_project, rewrite_partch, verify_partch

fixed = [[418, 402, 383, 288], [416, None, 379, 288], [418, 402, 383, 288]]
rows = partch_progression(count=3, min_root_positions=3, min_steps=2, fixed=fixed)
project = partch_project(rows)
revision = rewrite_partch(project, 1, 2, fixed=[[None, 402, None, None]], min_root_positions=3)
assert verify_partch(revision)['rows'][1]['pitches'] != rows[1]['pitches']
```

`parallel_rewrite` 对每一代的全部符号同时应用替换规则，返回含初始材料在内的各代。`harmonize_motifs` 按动机的起始标记划分七和弦时段，返回和弦与音符，音符按 MIDI 音高、起点、时值排列。无解时返回 `None`。`apply_motifs` 将材料写入空闲声部并设置和声轨，要求大调、时长恰好覆盖全曲。单音材料指定一个声部，包含 `repeat` 的材料按音高从低到高指定四个声部。`unit` 为每个时间单位对应的四分音符拍数。

```python
from Services.Composer import Motif, harmonize_motifs, parallel_rewrite

motifs = [Motif('repeat', 2, True), Motif('run', 5, False), Motif('up', 3, True)]
generations = parallel_rewrite(['A'], {'A': motifs}.__getitem__, 1)
material = harmonize_motifs(generations[-1], tonic=2, pitch_range=(52, 76))
assert len(material['notes']) == 16 and len(material['chords']) == 2
```

```python
from Services.Composer import Motif, Plan, apply_motifs, bass_on_root, harmonize_motifs, solve

motifs = [Motif('run', 1, True)] * 3
material = harmonize_motifs(motifs, tonic=2, pitch_range=(50, 74))
plan = Plan(key='D major', meter=(3, 4), sections=[('A', 1)],
            parts={'lead': (50, 74), 'bass': (36, 47)})
filled = apply_motifs(plan, motifs, material, parts='lead', unit='1/4')
result = solve(filled.require(bass_on_root()), max_solutions=1)
assert result.feasible and result.candidates[0].harmony == ['I7', 'IV7', 'I7']
```

### 固定外声部的配音

`optimize_voicing` 在固定和声时段内枚举符合音域、和弦及转位的严格有序配音，按相邻时段的解决规则连接，用动态规划最小化所有内声部移动的半音数之和。每个声部每个时段一个音，首尾声部给定，其余声部可使用音域或离散音高域。`VoicingResult` 保存可行性、各部音高、代价、成谱、独立复核和搜索统计。额外规则、休止和节奏选择请用通用 `solve`。

```python
from Services.Composer import Note, Plan, optimize_voicing

plan = Plan(key='C major', meter=(2,4), sections=[('A',1)],
            parts={'s':(72,74),'a':(64,71),'t':(55,62),'b':(43,48)})
plan = plan.progression([(1,'V'),(1,'I')], functional=False)
plan = plan.line('s',[Note(74),Note(72)]).line('b',[Note(43),Note(48)])
result = optimize_voicing(plan, fixed_outer=('s','b'))
assert result.feasible and result.evidence['status'] == 'passed'
```

默认允许省略和弦音。`omission_cost` 为非负整数，默认为 0。每个时段每缺少一个和弦音级就计入一次该值。`result.cost` 为内声部移动半音数与累计省略代价之和，`result.metrics` 分别记录 `inner_motion` 与 `omitted_tones`。`require_complete=True` 要求每个时段实际发声的音级集合覆盖全部和弦音。此时仍须满足声部顺序和解决规则。无解时 `result.feasible` 为 `False`，`result.metrics['reason']` 区分单个时段缺少候选和时段之间无法连接。

`harmonised_plans(plan, melody='s')` 依次返回固定和弦选择的新工程，保留其他声部、锁定范围和规则。指定旋律须为无休止的固定大调调内音，和声边界与音符对齐。`optimize_voicing` 的 `parts` 按从高到低的顺序列出至少三个声部，各声部在每个和声时段有一个音。此时 `feasible` 仅描述选定声部的配音。`apply_to` 将配置写入新工程，保留原有固定音和额外声部。`voicing_options` 按内声部移动与缺音的总代价从低到高枚举配置，同价时从末时段向前按音高排序。每个和声方案最多返回 `limit` 个配置，默认 8 个。对每个配置调用 `solve`，全谱约束冲突时继续尝试下一种配音。达到上限后仍可能有其他可行配置。

```python
from Services.Composer import Note, Plan, harmonised_plans, optimize_rhythm, solve, voicing_options

plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)],
            parts={'s': (72, 76), 'a': (64, 71), 't': (55, 62), 'fig': (60, 72), 'b': (43, 48)})
plan = plan.progression([(1, ['I', 'vi']), (1, 'V'), (1, 'I')], functional=False)
plan = plan.line('s', [Note(76), Note(74), Note(72)]).line('b', [Note(48), Note(43), Note(48)])
rhythm = optimize_rhythm([2], [2], max_duration=2, end_units=6)
plan = plan.optimized_rhythm(['fig'], rhythm, unit='1/2')
arrangements = (voices.apply_to(fixed)
                for fixed in harmonised_plans(plan, melody='s')
                for voices in voicing_options(fixed, fixed_outer=('s', 'b'),
                                               parts=('s', 'a', 't', 'b'), limit=8))
for arrangement in arrangements:
    result = solve(arrangement, max_solutions=1)
    if result.feasible:
        break
else:
    raise ValueError('no compatible arrangement found')
assert len(result.candidates[0].score['voices'][3]) == 4
```

`enharmonic` 将拼写改为相邻音名，保持十二平均律实音不变。`direction=1` 沿 C 到 D 的方向移动，`direction=-1` 反向移动，跨 B 与 C 时同步调整八度。

```python
from Services.Composer import enharmonic

assert enharmonic(dict(letter='C', alter=1, octave=4), direction=1) == dict(letter='D', alter=-1, octave=4)
```

### 带权文法的导入和抽样

`enclose` 用两个从相反方向接近的音包围目标和弦音。`direction=1` 表示最后一步上行，`-1` 表示下行。`distances` 依次指定两个音距目标的半音数，各取 1 或 2。`prefix` 和 `suffix` 接受角色与时值对，和中间三个音的时值一起填满选区。默认使用跨小节乐句，单小节还可选 `method='propose'`。目标按起音时的和弦决定。

```python
from Services.Composer import Note, Plan, enclose, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': (55, 76), 'bass': (36, 43)})
plan = plan.progression([(2, 'I'), (2, 'ii')], functional=False).line('bass', [Note(36, 2), Note(38, 2)])
plan = enclose(plan, 'lead', 'A', prefix=[('C', 1)], suffix=[('R', 1)],
               durations=('1/2', '1/2', 1), direction=1, distances=(2, 1))
candidate, = solve(plan, max_solutions=1).candidates
assert candidate.harmony == ['I', 'ii']
```

`Grammar.from_improvisor(..., random_mode='java')` 按 Java Random 的种子序列和原始双精度权重顺序抽样，单分支也消耗一次随机数。一次拒绝即停止，保留拒绝原因和已生成的终端序列。对照命令使用 `--random-mode java --paired-seeds`。默认模式继续按有理权重抽样，并按尝试预算重试。

`Grammar.from_improvisor` 从文本中读取指定起始符可达的固定长度子文法。`rule` 与 `base` 可跨行，同一行可包含多条规则。分号至行末为注释。`expand` 的每条推导和 `sample` 的记录在 `source_lines` 中按展开顺序保存规则的起始行号，行号从 1 开始。右部可以包含非终结符和 C、S、A、R、L、X 角色，时值支持附点和连音。每个非终结符独立归一化权重。`start='P'` 支持 `(base (P 0) () 1)` 与 `(rule (P Y) (Seg2 (P (- Y 240))) 1)` 形式的单参数尾递归。每四分音符占 120 个时间单位。递减量须为正整数。`limit` 限制编译的剩余时长状态数及推导步数，`depth` 限制递归深度。递归入口允许在目标时长处结束，跨越终点的音符整音舍弃。时长未填满或末尾趋近音未解决时，`sample` 重新抽样并记录拒绝次数。上游演奏参数不参与转换。

`expand()` 枚举可行推导并对保留结果归一化。`sample()` 先按上下文逐步抽样，在时长、事件数、递归深度或趋近音条件不满足时重新抽样，默认最多 64 次。每次推导受 `limit` 限制。返回的 `branch_probability` 是成功分支在拒绝筛选前的精确概率。将选定结果传给 `propose` 后，求解器仍会检查实际音高与和声。冻结工程包含选定的文法，保留原始权重和推导树时需同时保存原文与 `record`。

```python
from Services.Composer import Grammar, Plan, solve

source = '''(rule (line)
    (beat C4) 1)
(rule (beat) (C8/3 C8/3 A8/3) 3) (rule (beat) (R8 C8) 1)'''
grammar = Grammar.from_improvisor(source, start='line', length=2, version='local-1')
selected, record = grammar.sample(seed=17)
assert record['source_lines'] == [1, 3]
plan = Plan(key='D major', meter=(2,4), sections=[('A',1)], parts={'x':(58,72)})
result = solve(plan.harmony(['I']).propose('x',selected,hard=True),max_solutions=1)
assert result.feasible and record['events']
```

### 帧提示与段落切换

安装后运行 `python examples/composer_media.py 17 media.json`。默认工程把两个声部的同步起音从第 132 帧移至第 144 帧，把探索段循环改为动作段循环，保留动作段外的材料。追加 `--frame 139 --route theme explore action explore action theme.2` 可以指定新的帧位置和返回路径。

```sh
musiclib-composer export media.json path-midi game.mid
```

`performance_midi(version, follow_path=True)` 与 `path-midi` 使用同一条 `Plan.media` 路径。每次进入段落时恢复原段的速度，保留段内的速度变化、力度与演奏偏移。踏板在切换处释放，进入下一段时按该段原有的踏板状态重新按下。路径首尾可以截取休止，不能截断发声事件。报告中的 `path_cues` 按播放顺序给出每次提示的路径序号、起音事件、秒数、帧位置和 MIDI 刻度。默认演奏导出仍按原谱顺序播放。

安装 FluidSynth 并设置 `COMPOSER_SOUNDFONT` 指向本地音色库后，运行 `python examples/composer_media_audio.py media.json output-dir`。脚本生成 `game.mid` 和 `game.wav`，按演奏时钟定位段落接缝，测量接缝左右各 5 毫秒的峰值与相邻采样差。`tail_seconds` 记录路径结束后的文件时长，`tail_active_seconds` 记录到最后一个达到活动阈值的采样帧的时长。

`Plan.media` 接收精确帧率 `fps`。每个提示点按声部、四分音符拍数、目标帧序号、允许帧误差传入。该声部须在指定位置发音。提示点和切换段界不加随机时间偏移。切换边 `edges` 指定源段和目标段，可以回到同一段。源段终点和目标段起点均须为事件边界，逐声部比较实音半音值或同时休止。`path` 只允许沿已声明的边行进。`evidence['media']` 中的 `duration` 以秒计，按路径累计每段在原谱速度表下的时长。帧提示以原谱开始为零点。此处检查符号谱接缝，渲染尾音另测。

```python
from Services.Composer import Note, Plan, solve

plan = Plan(key='C major', meter=(2,4), sections=[('A',1),('B',1)], parts={'x':(60,64)})
plan = plan.line('x',[Note(60),Note([60,62]),Note(60),Note(64)])
plan = plan.tempo(60).perform(seed=4, jitter_ms=35, tempi=[(2,120)])
plan = plan.media(fps=(24000,1001), cues=[('x',3,60,(1,10))],
                  edges=[('A','A'),('A','B')], path=['A','A','B'])
result = solve(plan).candidates[0].evidence['media']
assert result['duration'] == [5,1]
assert result['cues'][0]['error'] == [60,1001]
```

已有 `ensemble` 分配的工程可在 `media` 中指定 `check_players=True`。求解器按照路径中的实际段落顺序检查连续吹奏时长、换乐器间隔和滑动时间窗内的演奏时长。`evidence['media']['players']` 记录各项检查。换乐器间隔取自 `change_ms`，演奏时长上限取自 `workload`。`path_switch_i_j_checked` 从实谱提取同一演奏者所用不同乐器的发声区间，按播放顺序展开重复段落，逐对核对换乐器间隔。`path_workload_i_checked` 以同一演奏者所有声部的发声区间并集为依据，逐个滑动时间窗检查累计演奏时长。段落边界与演奏时钟由 Python 提供。第 4 版路径规则用 `path_boundary_checked` 核对有声事件是否跨越选段边界，用 `path_breath_checked` 按演奏者合并各声部的连续发音，休止或换乐器时重新计时。`path_playability_checked` 汇总边界、换气、换乐器和负荷条件。跨界声部所属演奏者的换气检查跳过，边界条件判为假。覆盖表对无适用事件的规则记录未判定。遇到冲突时，`result.record['path_conflicts']` 记录节奏选择、锁定字段和违规原因。`steps` 用从零开始的路径序号区分同一段的多次出现。换气、负荷与换乐器冲突的 `window_seconds` 给出播放时间窗。

```python
from Services.Composer import Note, Plan, Rest, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)})
plan = plan.tempo(60).perform(seed=1).ensemble({'x': 'flute'})
plan = plan.rhythm('x', [[Note(60, 4)], [Note(60), Rest(2), Note(60)]])
plan = plan.media(fps=24, edges=[('A', 'A')], path=['A'] * 4, check_players=True)
picked, = solve(plan, max_solutions=None).candidates
assert len(picked.score['voices'][0]) == 3
```

### 演奏者与伴奏

```python
from Services.Composer import Plan, solve
p = Plan(key='C major', meter=(3,4), sections=[('A',2)], parts={'x':(60,71),'y':(48,59)})
p = p.harmony(['I','V']).accompany('y','broken').ensemble({'x':'clarinet_bb','y':'guitar'})
r = solve(p)
print(r.candidates[0].evidence['players'])
```

`ensemble` 接受乐器名或含 `instrument`、`player`、`technique`、`hand` 的分配表，默认每声部一人。内置 `violin`、`viola`、`cello`、`flute`、`clarinet_bb`、`horn_f`、`trumpet_bb`、`piano`、`guitar`、`bass`、`drums`。钢琴须指定 `hand='left'` 或 `'right'`。用 `registry` 传入自定义乐器，模型字段见 [ensemble.py](ensemble.py)。完整模型随计划保存。音高域与 MIDI 使用实音，`written` 等于 `concert` 加 `written_shift` 个半音。求解按持续发声窗口检查演奏者冲突、复音数、同手跨度和连续吹奏秒数，休止后重新累计。内置数值为可替换的实验参数。在同一演奏者的任一声部分配中设置 `change_ms=1500` 可要求换乐器间隔至少 1500 毫秒。同一人的多处设置须一致。间隔从上一件乐器最后一个音的结束算到下一件乐器首音，计入变速与演奏偏移。`candidate.evidence['instrument_changes']` 给出可用时间和判定结果。省略参数时仅检查乐器占用冲突。`orchestrate` 保留原四件乐器的 Lean 证书路径。

在 `ensemble` 分配后调用 `plan.workload(player='W', window_ms=30000, max_active_ms=20000)`，可限制演奏者 W 在任意连续 30 秒内最多演奏 20 秒。约束按含变速和演奏偏移的时间计算，取同一人各声部发声区间的并集。休止和换乐器不会清零此前的累计时间。求解会排除超限的节奏方案。`candidate.evidence['workloads']['W']` 记录峰值窗口与占用毫秒数。时限由调用方指定。Lean 的 `workload_i_checked` 使用 Python 提供的演奏时钟，按谱面起止点划分时间区间，重新计算同一人的累计发声时长。

`string_fingering(plan, score, *, player, tuning, positions, finger_offsets, shift_ms, max_stopped)` 根据实谱为指定演奏者分配弦、把位和指位，并计算换把间隔。弦号按传入的定弦顺序从 1 起算；把位为正整数，空弦使用把位和指位 0。`finger_offsets` 指定各手指相对把位的音程，首项必须为 0。该检查覆盖固定指距、同弦占用、同指冲突、同时按弦数和换把时间。返回的分配可通过 `assignment` 参数逐音复验。需预先合并延音段；当前模型不包含横按和弓法。

```python
from Services.Composer import Note, Plan, Rest, evidence_coverage, solve, string_fingering

plan = Plan(key='C major', meter=(4,4), sections=[('A',1)], parts={'x':(40,90)})
plan = plan.tempo(60).ensemble({'x':dict(instrument='violin', player='P')})
plan = plan.perform(seed=3, tempi=[(2,120)]).line('x',[Note(57), Rest(2), Note(61)])
settings = dict(player='P', tuning=(55,62,69,76), positions=(2,6), finger_offsets=(0,1),
                shift_ms=1500, max_stopped=2)
plan = plan.fingering(**settings)
candidate, = solve(plan, max_solutions=1).candidates
fingers = candidate.evidence['fingerings']['P']
assert fingers['shifts'][0]['available_ms'] == [1500, 1]
assert string_fingering(plan, candidate.score, **settings, assignment=fingers['assignment']) == fingers
coverage = evidence_coverage(plan, candidate.score, candidate.harmony)
row = next(r for r in coverage['rules'] if r['rule']['id'] == 'fingering:P')
assert row['declaration'] == 'fingering_0_checked' and row['audit'] == 'pending'
```

`Plan.fingering` 将指法条件按演奏者保存到工程。同一演奏者的各声部须使用同一种弦乐器。求解器先排除定弦和指距无法产生的音高，再对每份成谱联合分配各声部的指法。遇到占弦、指位或换把冲突时继续搜索。`fingering` 的 `max_nodes` 单独限制每份候选中该演奏者的指法搜索。出现未完成的指法搜索时，外层求解保留已找到的可行候选，并报告 `budget_exhausted`。

Python 负责搜索指法并生成演奏时钟。每位取得可行指法见证的演奏者对应一条 `fingering_i_checked` 声明。Lean 根据实谱、指法分配和传入的演奏时钟核对各音的弦号、把位、指位、同时占用和换把间隔。覆盖表将指法搜索列入 `scope.python_only`，将演奏时钟列入 `scope.projected`。生成声明后，`audit` 为 `pending`。若某位演奏者在给定域内无解或耗尽搜索预算仍未取得见证，覆盖表将该项标为 `missing` 并记录原因，其他演奏者已有的声明保留。

`expand_ensemble` 从已有演奏者分配的实谱扩编。函数核对原谱，保留原和声和未替换声部的音符与休止，再为新声部试配乐器。`lines` 指定新声部材料，`doublings` 指定加倍来源和八度数，`replacements` 改写未锁定、未绑定的原声部。`merges={'wind':['a','b']}` 将两个来源声部按起拍合入新增的单声部，保留原声部和源事件映射，空隙及曲尾补休止。发声重叠时，`merge_overlap` 列出冲突区间和两条源事件。当前入口不接受短语候选域、严格四部或持续低音计划。

```python
from Services.Composer import Note, Plan, expand_ensemble, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'solo': (55, 96)})
plan = plan.line('solo', [Note(60, 4)]).lock('solo', ['pitch']).ensemble({'solo': 'violin'})
source = solve(plan, max_solutions=1).candidates[0]
result, report = expand_ensemble(plan, source.score, source.harmony, {'wind': ['clarinet_bb']},
                                 doublings={'wind': ('solo', 1)})
assert report['status'] == 'feasible'
players = result.candidates[0].evidence['players']
assert [(x['part'], x['concert'], x['written']) for x in players] == [('solo', 60, 60), ('wind', 72, 74)]
```

安装后运行 `python examples/composer_orchestral.py 17 output`。程序将弦乐四重奏扩为八声部室内乐，再加入铜管、木管和低音提琴，改写双簧管应答。`output` 目录保存三个阶段的工程和 MusicXML 总谱，以及最终的 16 份分谱。追加 `--answer 2 3` 可改变应答所用的两个和弦音。

`keyboard_reduction` 把多声部实谱分配到一位钢琴演奏者的双手。传入 `harmony=candidate.harmony` 时先复验原谱。省略时按和声条件及锁定音高推断，若仍有多个候选和弦，仅检查材料和编辑锁。`preserve` 中的声部和带锁定字段的声部按原音高、时值保留。若原音高无法全部容纳，其余音按启发式顺序尝试移八度或省略。每手最多五音，跨度以半音计算。`kept` 和 `omitted` 分别记录保留和省略的源事件。无法保留指定材料时返回 `None` 和冲突位置。连音线片段须先合并，打击乐默认省略。

```python
from Services.Composer import Note, Plan, keyboard_reduction, solve

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
            parts={'melody': (72, 76), 'inner': (55, 59), 'bass': (36, 48)})
plan = plan.line('melody', [Note(76, 2), Note(72, 2)]).line('bass', [Note(48, 4)])
score = solve(plan, max_solutions=1).candidates[0].score
piano, report = keyboard_reduction(plan, score, preserve=['melody', 'bass'], hand_span=12)
assert piano is not None and solve(piano, max_solutions=1).feasible
assert all(row['octaves'] == 0 for row in report['kept'] if row['part'] != 'inner')
```

`Draft` 保存未确定的材料归属和配器。每份材料是一条带事件编号、长度与全曲相同的单声部谱线。`parts` 按试配顺序列出尚未绑定材料或节奏的声部。每个声部最多接受一份材料。其余声部、和声及节奏由原计划求解。`max_assignments` 计入声部冲突，每次求解共用节点和时间预算。`report['placement']` 记录实际归属，`report['assignment']` 记录配器。各材料事件在生成器 `mapping` 的 `item.origin` 中保留材料名和原编号。材料之间或与计划的候选事件编号冲突时，草稿为相关材料事件分配稳定的新编号，原始谱面保持不变。

```python
import json
from Services.Composer import Draft, Plan, build_score

plan = Plan(key='C major', meter=(2,4), sections=[('A',1)], parts={'high':(60,64),'low':(48,60)})
theme = build_score([[48,None]])
draft = Draft(plan, materials={'theme':dict(score=theme,parts=['high','low'])},
              players={'high':['violin'],'low':['flute','cello']})
result, report = Draft.restore(json.loads(draft.raw)).solve(seed=17)
assert report['placement'] == {'theme':'low'} and report['assignment']['low'] == 'cello'
assert result.candidates[0].score['voices'][1] == theme['voices'][0]
```

`plan.double('x', 'y', octaves=-1)` 令已有声部 y 低八度加倍 x，保留两者原有材料限制。y 为空时，程序从 x 的固定旋律或显式节奏候选复制时值和休止，再约束每个实音的音程。`result, report = assign_players(plan, {'x':['violin'], 'y':['flute','cello']})` 按列表顺序试配，逐项调用求解器，返回首组可行分配及各次搜索的删值规则与停止原因。将锁定分配写成单元素列表。`max_assignments`、`max_nodes` 和 `timeout_ms` 限制整次搜索。无候选时 `result` 为 `None`，`report['status']` 区分预算耗尽与域内无解。

`accompany` 按当前每个和声时段等分时值，生成和弦 `chord`、分解和弦 `broken`、贯穿全曲的首和弦根音持续音 `pedal`、节奏型 `rhythm`、低音 `bass` 或鼓组 `drums`。和弦型用声部名列表，其余用单声部名。`pattern` 中 0 表示休止，其余为从 1 开始的和弦音序号，鼓组直接用 GM 键号。先设定和声时段，再添加伴奏。

`drum_line('kit', [Note(36), Rest(), Note(38), Note(42)])` 与 `accompany('kit', 'drums')` 将该声部登记为无固定音高的鼓轨。GM 键号范围为 35 至 81。和弦、最低音、声部解决和终止检查只使用有音高的声部，终止旋律取首个和声声部。鼓轨保留时值、材料与音域检查。需要 MIDI 鼓通道时用 `ensemble` 指派 `drums`。严格四部和声与数字低音模式暂不接受独立鼓轨。

`weighted_accompaniment(plan, 'kit', 'drums', [(3, [36, 42, 38, 42]), (1, [(51, 2), 42, 38])], seed=17)` 返回新工程和抽样记录。默认每小节按正整数权重选择一次音型，传入 `sampling_unit='harmony'` 时改为逐和声时段抽样。`(键号, 单位数)` 指定正有理数相对时值，单个整数占一个单位。每次用相应时段的实际长度折算，和弦声部共享一次抽样。`bass` 与 `chord` 的音高按起音处的和弦解析。抽样记录含种子、候选和每小节的抽样值与索引。

`Plan.lead_sheet` 接受与 `progression` 相同的和弦时段和调区。每个时段起点的最低音符合指定转位，时段内每个有音高的声部都使用和弦音，跨和弦延音须同时属于两侧和弦。低音可以在时段内移动。和弦符号模式不指定声部间的倾向音解决和功能连接。`progression` 仍逐窗口检查转位，并检查换和弦时的倾向音解决。

`accompaniment_style` 返回音型、权重和来源。`styled_accompaniment` 适用于和声边界与小节线对齐的 4/4 拍，分别指定低音、和弦与两条打击乐声部。swing 使用四分音符低音与三连音节奏，bossa 使用根音与五音交替低音和两小节切分节奏。记录保留每小节的抽样值和音型索引，力度由调用方另行设置。

`realize_accompaniment(plan)` 直接生成实谱和所用和弦。输入须为每个时段仅有一个和弦的 `lead_sheet`，每个声部写满固定音、休止或未变换的和弦音序号。程序按起音所在调区拼写和弦音，在声部音域内取符合音级的最低音，随后用 `verify_plan` 复核整份实谱。缺少材料、编辑窗口、锁定、音域冲突或复核失败时抛出 `ValueError`。需要选择八度、求解其他约束或优化代价时用 `solve`。

```python
from Services.Composer import Plan, accompaniment_style, realize_accompaniment, styled_accompaniment, solve, verify_plan

base = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
            parts={'bass': (36, 47), 'a': (60, 71), 'b': (60, 71), 'kit': (35, 81), 'rim': (35, 81)})
base = base.lead_sheet([(4, 'I'), (4, 'V')])
for style in ('swing', 'bossa'):
    plan, record = styled_accompaniment(base, 'bass', ['a', 'b'], ['kit', 'rim'], style=style, seed=17)
    assert record['references'] == accompaniment_style(style)['references']
    score, harmony = realize_accompaniment(plan)
    assert verify_plan(plan, score, harmony)['status'] == 'passed'
    candidate, = solve(plan, max_solutions=1).candidates
    assert verify_plan(plan, candidate.score, candidate.harmony)['status'] == 'passed'
```

要替换已有伴奏，先用 `Selection.reopen` 为每个目标声部开放 `rhythm`，再将同一区间作为 `beats` 传入 `weighted_accompaniment`。区间须覆盖完整小节或完整和声时段，边界不得截断原有事件。随机序列从窗口起点开始，抽样记录沿用原曲的 `bar` 或 `slot` 编号。鼓组保持原轨道类型，和弦声部共享节奏。`composer_jazz.py` 用这个接口单独替换 G7 小节。

`pedal_bass` 在普通 `progression` 的末声部生成独立持续低音。全曲只发音一次，取首和弦根音，结束时须属于末和弦，音高不超过其他声部。中间和弦允许与持续音不协和。和声报告的 `bass` 与转位取上方声部的最低音。`pedal_bass_checked` 从实谱核对持续低音。`pedal` 仍参与每个时段的转位与和弦音检查。

```python
from Services.Composer import Plan, solve, verify_plan

plan = Plan(key='C major', meter=(4,4), sections=[('A',3)], parts={'upper':(60,71),'bass':(48,59)})
plan = plan.progression([(4,'I'),(4,'V'),(4,'I')])
plan = plan.accompany('upper','chord').accompany('bass','pedal_bass')
candidate = solve(plan).candidates[0]
assert verify_plan(plan,candidate.score,candidate.harmony)['status'] == 'passed'
```

`plan.perform(seed=8, jitter_ms=50, cues=[3], tempi=[(2,120)], velocity={'x':91})` 从第 2 拍起将速度设为每分钟 120 个四分音符，将 x 声部的演奏力度设为 91。拍位从 0 开始。相同拍位在各声部使用同一偏移，幅度不超过 50 毫秒和两侧相邻时间间距的三分之一。曲首、曲尾、变速点和第 3 拍提示点固定。`candidate.evidence['performance']` 记录以秒为单位的有理时间，`candidate.evidence['cues']` 记录提示点。管乐换气按实际秒数检查。演奏层随工程保存，交换格式仍采用谱面时间和原事件力度。

`performance_midi` 按演奏时钟写出变速、力度、起音偏移及延音踏板。弦乐声部指定 `technique='pizzicato'` 后，发声时使用零基 GM 音色 45，休止或声部结束时恢复基础音色。导出报告的 `techniques` 按声部列出映射结果。`unmapped` 表示保留基础音色。`sustain` 按演奏者指定有序且不重叠的拍位区间。踏板端点固定，同一演奏者的各声部同步发送 MIDI CC64。踏板只改变延音效果，指距、手指占用和负荷仍按实际按键时段计算。每四分音符 9600 刻度，报告中的 `max_error_us` 为最大的时间量化误差，单位为微秒。两个时间点合并到同一刻度时拒绝导出。含踏板的工程在交付包中额外保存 `performance.mid` 和 `performance.json`。

```python
from pathlib import Path
from Services.Composer import Note, Plan, current, performance_midi, solve, write_project

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'p': (60, 72)})
plan = plan.line('p', [Note(60), Note(64), Note(67), Note(72)])
plan = plan.ensemble({'p': dict(instrument='piano', hand='right', player='solo')})
plan = plan.perform(seed=8, jitter_ms=12, tempi=[(2, 120)], velocity={'p': 87},
                    sustain={'solo': [(0, '3/2'), (2, 4)]})
result = solve(plan, max_solutions=1)
project = result.select(result.candidates[0]).commit()
write_project(project, 'performance-project.json')
payload, timing = performance_midi(current(project))
assert payload.startswith(b'MThd') and timing['tracks'][0]['pedal_intervals'] == 2
Path('performance-sdk.mid').write_bytes(payload)
```

在同一库外目录执行以下命令，从保存的工程导出演奏版 MIDI。命令输出时间量化报告，`performance-cli.mid` 与 SDK 生成的 `performance-sdk.mid` 应逐字节相同。

```sh
musiclib-composer export performance-project.json performance-midi performance-cli.mid
```

`exchange(current(project), fmt)` 返回导出字节和损失报告，`export` 命令输出同一份 JSON 报告。程序重读交换文件，核对每个声部的实音、起音、发声时长和结束时刻。MusicXML 总谱与分谱记录弱起、拍号变化及移调乐器的记谱音。跨小节音按小节线拆分，回读时按同声部、连续时间和同音高合并延音线。跨小节休止按小节拆分。MIDI 超过 15 个声部时使用多个端口，鼓组使用各端口的第 10 通道。播放端需要支持 MIDI 端口路由。MIDI 和 LilyPond 省略变化节拍，MIDI 的微秒/拍量化记入损失报告。演奏者、原生调律与规则信息请从工程读取。带新编制或节拍表的交付包另存 `projection.json`。

带 `window_proof=1` 的新版计划为每个乐器声部生成 `player_i_checked` 声明，核对声部包含实音且全部实音在该乐器音域内。`layers_i_checked` 在段首和每个事件起止点按左闭右开区间核对同时发声数量。`Services.Composer.test_upgrade.window_audit_cases()` 提供可传给 `audit_generator` 的正例和音域越界、声部减少、声部全休止三个反例。指定 `change_ms` 后，`switch_i_j_checked` 检查同一演奏者使用不同乐器的两声部，按实谱发声事件逐对核对间隔。`scope.projected` 中的 `performance_clock` 指明证书采用 Python 提供的拍位与秒数映射。普通谱面的演奏者冲突、同手跨度与换气由 Python 检查。媒体路径规则第 4 版另以 `path_breath_checked` 核对按实际播放顺序展开的连续吹奏时间，时钟和段界由 Python 提供。

### 组合乐理规则

`Plan(..., rules=[...])` 可组合多个 `music_rule` 和一条全曲 `parallel_perfect_rule`。每条规则使用唯一名称，默认硬约束。`require(rule)` 强制满足，`prefer(rule, weight)` 或 `music_rule(..., weight=[1, 3])` 按每次违反计费。下面的低、中、高声部共 18 种组合，允许两种三和弦配音，优先选 D3、F4、A4。

```python
from Services.Composer import Note, Plan, music_rule, solve

plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
            parts={'top': (65, 69), 'mid': (60, 65), 'low': (48, 52)})
for part, domain in [('top', [67, 69]), ('mid', [60, 64, 65]), ('low', [48, 50, 52])]:
    plan = plan.line(part, [Note(domain)])
plan = plan.require(music_rule('triads', 'sonority', 'low', 'mid', 'top',
                               allowed=[(0, 4, 7), (2, 5, 9)], modulo_octave=True))
plan = plan.prefer(music_rule('target', 'sonority', 'top', 'mid', 'low',
                              allowed=[(69, 65, 50)]), [1, 5])
result = solve(plan, max_solutions=None)
print(len(result.candidates), result.best_explored[0].cost)
```

| 类型 | 作用范围与允许值 |
| --- | --- |
| `pitch` | 一个声部。`allowed` 给出 MIDI 键号。 |
| `melodic` | 一个声部相邻两音，后音减前音，单位为半音。休止断开连接。 |
| `vertical` | 两声部共同发声时，第一声部减第二声部。用 `allowed=range(13)` 同时限制交叉和八度以上的间距。 |
| `sonority` | 按指定声部次序列出允许的音高元组。只在所有指定声部共同发声时检查，每组重叠事件计一次。 |
| `leap-recovery` | 一个声部，使用 `Phrase.Large` 和 `Phrase.Recovered` 检查大跳后的反向级进。保留音名拼写，跳后无音或休止计违规，无需 `allowed`。 |

前四类可用 `modulo_octave=True` 将音高或差值按模 12 归一化。`section='B'` 限定段落，时间范围左闭右开。持续音按时间交集检查，旋律连接按后音起点归段，大跳的补偿音可以在下一段。无适用事件时记录空检查列表。软规则在其余相关变量确定后参与取值排序；最终代价按成谱重算。

`result.record['deletions']` 保存剪枝原因。`candidate.evidence['formal_rules']` 逐条记录新规则的参数、事件、拍位、检查结果和精确代价。`generator_certificate` 按该列表顺序生成 `rule_0_checked` 等声明，从实际谱面重建规则事件。平行纯音程另按声部对生成声明。证书生成和 Lean 内核审计分开执行。

`evidence_coverage(plan, score, harmony)` 复算上述五类组合规则、同时发声声部数、乐器活动与音域、主题回归、动机变换、起音数、媒体提示和接缝。普通和声轨逐时段列出和弦音与转位，另列持续低音、功能连接、声部解决和终止条件。`rules` 中每项单列 `audit`，旧计划缺少相应声明时报告 `missing_declaration`。报告保留规则与作用域、事件、命题真值、违反数、有理代价及声明名。缺少规则或适用事件时 `compliance` 为 `incomplete`，空规则实例的 `truth` 与 `cost` 为 `None`。存在硬违规时 `compliance` 为 `failed`。软规则违反计入代价。历史求解器保留原有休止窗口语义。`audit_generator` 实际运行 Lean 并检查公理，通过后返回 `kernel_and_axioms_checked`。向 `evidence_coverage` 传入 `audit=` 时，程序核对计划、谱面、和声、证书源码、声明集合和逐声明的公理名单，拒绝重复公理。核对通过时整体和相应规则的 `audit` 为 `external_report_checked`，此操作不重新运行 Lean。未提供审计时 `audit` 为 `pending`。

`bass_on_root(part)` 产生两类声明。`bass_checked` 在每个和声时段起点读取实际发声的有音高声部，检查最低音的音级。`root_i_checked` 读取指定声部的每个起音和小节首拍，包括延续到下一小节的音。和声时段与根音表由 Python 提供，两个判定都在 Lean 中读取 `certifiedScore`。旧包的 `actual_bass` 投影证书仍按原始版本重建。

`pair_j_i_checked` 按声部对登记平行纯音程的相邻变化、违规位置和精确代价。没有两声部同时更换发声事件的窗口时，该项标为 `no_applicable_events`。`poly_i_j_checked` 检查复调中的平行运动与不协和音解决，`chair_i_checked` 检查声部活动、乐器音域和演奏技法。`mode_checked` 使用 Python 提取的音级路径、周期位置与可达音级。轮廓、织体、起音数和同时发声数各自判定。

## 在 218 复验

以下命令在同一提交的仓库根目录执行。使用 Python 3.10 或更新版本。依赖包括仓库的谱面交换模块、mido 和 z3-solver。

```sh
python -m pip install -r Services/Composer/requirements.txt
python -m unittest discover -s Services/Composer
python Services/Composer/experiments.py > experiments.json
python Services/Composer/portfolio.py _out/portfolio-rule --backend rule
python Services/Composer/portfolio.py _out/portfolio-constraint --backend constraint
python Services/Composer/portfolio.py _out/portfolio-probability --backend probability
```

`portfolio.py` 每次使用新目录，依次运行四重奏、长篇、歌曲、旋法、序列、影视、游戏七类作品的原材料与替换材料。每个后端共 14 项。`summary.json` 汇总每项的生成、修订、全曲复验时间和 Python 内存峰值。各项另存 `negative.json`、初版与修订版交付包、重放结果和证书源码。任一失败时脚本返回非零状态。

[公理设计与验收](DESIGN.md) 记录了实验的样本范围、对照矩阵和测量方法。`experiments.py` 输出本次测量，发布时将其与 Git 提交号一同保存。`test_workflows.py` 检查 CLI 和 SDK 的四重奏流程。`test_repertoire.py` 检查材料替换、同题改写、越界及证据失效。`test_release.py` 检查离线重建、排名和包内文件。`test_composer.py` 检查项目和格式的兼容性。

带输入的交付包在 `runtime.json` 中记录 `source_manifest_version=15` 和逐文件 SHA-256。冻结源码包括 `section_search.py`、`exchange_evidence.py` 及 `Services/IO/` 下的 MusicXML、LilyPond 和 MIDI 模块。`replay` 按交付版本核对完整文件集合、源码摘要和重建结果，兼容版本 14 和无版本号的历史包。`rerun` 要求本地源码、输入、依赖和 Python 版本与打包时一致。MIDI 读写需要安装 `mido`。

### 固定输入的小规模任务集

```sh
python -m Services.Composer.comparison --output tasks.json
python -m Services.Composer.comparison --input tasks.json --output musiclib-results.json
```

第一条命令保存 12 类合成问题，每类默认 24 个调性或材料变体和 10 个固定种子。`--variants 1 --seeds 2` 用于小规模复验。任务包括旋律生成、联合求解、配和声、对位、续写、局部改写、变换、乐器分配、伴奏、变化节拍、自然调式与格式交换。第二条命令按冻结输入枚举有限域，独立复验每个候选，记录首解、已探索最优解、可行见证、停止原因和资源。`failed` 统计未完成全域枚举或无解的次数。每个变体的输入摘要和种子保存在文件内。当前题面公开，供开发与回归使用。独立的[题面程序](../../examples/composer_holdout.py)使用已安装的 SDK，在实现冻结后生成新的材料和种子。[复验程序](../../examples/verify_holdout.py)仅用 Python 标准库重建预期实谱和精确代价。以下命令重放 2026-12-17 的保留题。后续盲测省略 `--seed` 并将新种子随题面归档。

```sh
python examples/composer_holdout.py held.json --seed 14094372215020193636
python -m Services.Composer.comparison --input held.json --output held-results.json
python -I examples/verify_holdout.py held.json held-results.json
```

使用 `--varied` 生成 `paired-eighths-v1` 题集。每类各含 12 个大调和 12 个小调。每组从 1/8 至 15/8 拍中抽取奇数分子的时值，第二个时值补足两拍。旋法材料的前两音也采用这对时值，其余五音各一拍。以下命令重放已公开的第二批题。使用无 `.git` 的源码归档时，运行比较程序前将 `MUSICLIB_ARCHIVE_REVISION` 设为归档对应的完整 40 位 Git 提交号。

```sh
python examples/composer_holdout.py varied.json --varied --seed 4524425718314780703
python -m Services.Composer.comparison --input varied.json --output varied-results.json
python -I examples/verify_holdout.py varied.json varied-results.json
```

新一轮盲测先冻结代码，再省略 `--seed` 生成题面。求解前逐项比较 `plan_sha256` 与历史计划摘要，记录参与去重的历史题集和重叠数量。仅更换种子仍可能生成相同计划。

`python -m Services.Composer.comparison --input tasks.json --pair musiclib-results.json other-results.json --output paired.json` 对齐两份 `composer-task-results-v1` 结果。每份结果包含 `engine`、`input_sha256`、`max_nodes`、`timeout_ms` 和 `problems`。题目按 `id`、`family`、`plan_sha256` 匹配，每题 `runs` 按种子配对。可行结果须提供 `solutions`、`first`、`best` 和 `witnesses`，每个见证含谱面、和声及精确代价。配对器复核所有见证，保留缺测、无解、超时与失败记录。`cost_delta` 取左侧最优代价减去右侧最优代价，只有双方都通过复核时才计算。

### Impro-Visor 趋近音对照

从仓库根目录运行。`IMPROVISOR_ROOT` 指向含 `src`、`vocab`、`grammars` 的上游源码目录，`IMPROVISOR_CLASSPATH` 包含其编译类和依赖。使用 OpenJDK 21。计时程序需要 Linux 的处理器亲和性和 `wait4`，`CPU` 为可用逻辑处理器编号。每次指定新的输出目录。

```sh
python -m examples.composer_enclosure_peer "$IMPROVISOR_ROOT" native --java java --javac javac --classpath "$IMPROVISOR_CLASSPATH"
python -m examples.composer_enclosure_timing "$IMPROVISOR_ROOT" paired --java java --javac javac --classpath "$IMPROVISOR_CLASSPATH" --cpu "$CPU" --random-mode adapted
python -m examples.composer_enclosure_timing "$IMPROVISOR_ROOT" repeat --java java --javac javac --classpath "$IMPROVISOR_CLASSPATH" --cpu "$CPU" --random-mode adapted --compare paired
```

两个入口默认使用 `--random-mode native`，Java 沿用原生随机源，编号仅标识试次并设置 Python 种子。`adapted` 在输出目录编译 `NoteChooser.java` 的副本，每份样本重新设置 `Math.random`，并用它生成局部随机种子。补丁保存在 `NoteChooser.random-source.patch`。计时程序在 `inputs.json` 中记录两侧输入和摘要，`--compare` 要求随机模式、首个编号和样本数一致。`replay.json` 比较剔除计时后的记录，适配模式有差异时命令返回非零状态。原生模式下可按试次比较分布。

### 可复算规模测试

`composer-scale-v3` 默认包含固定节奏音高分配 `fixed` 和联合求解 `joint`，对 8×2、32×4、128×16、512×32 四档各生成 10 个不同输入。固定节奏每小节一个二选一音高。联合求解每小节有两种节奏、一组四音音域和 I、V 两种和弦，强拍限用和弦内音。两组都采用每声部一条音高硬规则。各小节无跨段依赖，按时间顺序求解，每段覆盖全部声部，段长为 `max(1, cells // voices)` 小节，`--cells` 默认为 64。得到首个可行解后冻结该段，拼接所有段，再对整曲执行 `verify_plan`。

```sh
python -m Services.Composer.benchmark --output composer-benchmark.json
python -m Services.Composer.benchmark --sizes 8x2 32x4 --repeats 10 --seed 20 --output composer-smoke.json
musiclib-composer benchmark --sizes 8x2 32x4 --repeats 10 --seed 20 --output composer-smoke.json
```

`python -m Services.Composer.benchmark --verify composer-smoke.json` 重读已保存的输入、谱面和和声，核对摘要并复验所有可行见证。报告包含 Python、CPU、平台、依赖版本、Git 提交、各段种子与搜索停止原因。`--max-nodes` 与 `--timeout-ms` 累计约束单题各段的搜索，改写另计预算。达到首解数量上限的搜索保留停止原因，`budget_ratio` 只统计未获得候选的预算耗尽。

可选题面 `linked` 让每个声部每小节在两个相距全音的音级及其高八度之间选择。相邻音的有向音程模 12 限于 2 或 10。前段的每个末音限制次段首音。`--rewrite-bar` 和 `--rewrite-voice` 从 0 开始，默认均为 0，负数从末尾计数。以下命令修改第 17 小节末声部的首音，冻结其他属性。复验时按原配置重建题面和段间条件。版本 2 的旧报告按原有证据复验。

```sh
musiclib-composer benchmark --tasks linked --sizes 32x4 --rewrite-bar 16 --rewrite-voice -1 --repeats 1 --output linked.json
musiclib-composer benchmark --verify linked.json
```

`p95_first_feasible_s` 按最近秩统计通过全曲复验的首解耗时。`p95_segment_rewrite_s` 统计选定段内改写的耗时。`p95_rewrite_s` 包含该段求解和将修改应用到全曲后执行增量复核的时间。`rewrite.whole` 单独记录全谱复验时间、增量复核时间、变更事件、依赖关系和谱面摘要。两种检查的完整报告须一致。`p95_elapsed_s` 覆盖所有尝试，包含题面构造、改写与复验。`peak_bytes` 为 Python 跟踪内存峰值。Linux 与 macOS 的 `process_peak_bytes` 记录进程启动以来的常驻内存峰值，逐样本测量时每个样本单独启动进程。通过 Git 归档运行时用环境变量 `MUSICLIB_ARCHIVE_REVISION` 指定归档的完整提交哈希。`solve` 默认启用 `trace_memory=True`。若已由外部进程测量峰值 RSS，可设 `trace_memory=False`，此时 `peak_bytes` 返回 `None`。求解器保留调用者已经启动的 `tracemalloc` 会话。

## 导出后逐条复核

`exchange_evidence` 以原计划和和声为上下文，核对回导谱的声部数、实音、起音、时值和结束时刻，再逐条重算可核实的规则与软代价。`rules` 中的 `passed`、`failed`、`incomplete` 分别表示通过、违规和缺项。原生事件标识、演奏时钟、原生音级与 MIDI 丢失的音名拼写等按规则列入 `missing`。回导谱使用独立编号，原生工程保留完整证据。此接口执行程序检查，`audit` 为 `not_run`。

```python
from Services.Composer import Plan, build_score, exchange, exchange_evidence, in_scale
from Services.Composer.composer import decode_score

plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (48, 78)})
plan = plan.require(in_scale('x'))
score = build_score([[60, None, 64, None]])
spec = dict(rules=[dict(id='meter', value=[4, 4])], generator=dict(plan=plan.data, harmony=['I']))
for fmt in ('musicxml', 'lilypond', 'midi'):
    raw, _ = exchange(dict(score=score, spec=spec), fmt)
    decoded = decode_score(raw, fmt)
    report = exchange_evidence(plan, score, ['I'], decoded, fmt)
    assert report['compliance'] == 'passed'
    decoded['voices'][0][0]['pitch']['alter'] += 1
    assert exchange_evidence(plan, score, ['I'], decoded, fmt)['compliance'] == 'failed'
```

## 独立证书审计

旧路径负荷证书使用 `List.mergeSort`。审计先逐字节核对归档源码，在审计副本中用 `List.mergeSort_eq_insertionSort` 改写排序后交给内核判定。`proof_revisions` 用原始摘要索引审计副本摘要 `checked_sha256` 和所用引理。两份摘要均在追加 `#print axioms` 前计算。

在仓库根目录执行 `python -m examples.composer_rule_matrix` 列出规则的参数、依据、适用前提、搜索参与方式和成谱检查。追加原生工程路径可复算当前版本。`--audit` 接受同一计划和谱面的 `audit_generator` 报告，核对声明、源码和公理。`pending` 表示未提供审计报告，`external_report_checked` 表示原报告与当前输入一致。`unmapped_rules`、`unlinked_scope`、`unlinked_declarations`、`missing_controls` 分别列出未关联的规则、作用域、声明和控制。

`in_scale` 和 `final_degree` 使用工程提供的局部音阶，`chord_tone_on_downbeat` 使用总谱小节线与和弦音集合。Lean 从谱面重读起音、持续发声和末个实音。`melodic_motion` 忽略休止，逐对计算相邻实音的半音距离及加权有理代价。重复控制按序号分别记录。

`material` 和 `rhythm` 逐事件核对固定声部和各小节节奏候选的音高、拼写、休止和时值。`edit_lock` 比较父谱与当前实谱的锁定字段、起音及可编辑窗口。事件身份、绑定元数据、小节边界、调区和和弦域由 Python 投影。编辑的和声、声部分配及元数据单列为 `python_only`。缺少必要父谱时报告 `missing_parent_score`。

全休止声部集合没有可检查的音域实例。同一演奏者先后使用三件乐器时，首尾乐器之间没有直接换奏实例。此类缺项标为 `no_applicable_events`，真值与代价均为空。纯弦乐路径的换气声明保留，规则标为 `not_applicable`。和弦符号伴奏的 `lead_sheet` 与普通和声进行的 `sonority_and_inversion` 分开列出。

在 218 或 CI 上用同一版 Musiclib 构建 `Services.IO.ScoreData` 和 `Services.Validation.Check`。在仓库根目录运行以下命令。最后一个参数可以换成一份或多份库外交付包。

```sh
python -m Services.Composer.acceptance _out/audit --lean-root "$PWD" --jobs 4 _out/portfolio-*/*/*/*/delivery.zip
```

审计程序从工程重新生成命题，核对冻结摘要，按源码摘要去重。每份源码都用 `lean --error=hasSorry` 编译并执行 `#print axioms`。`audit.json` 记录包和证明之间的对应关系、逐条公理依赖和九个 R003 对照。每组对照在同一批三个候选上分别检查严格模式、权重 3、权重 1/3。Lean 核对各声部对的接受结果、违规位置和代价。Python 核对候选排序、并列最优、单元素域与预算耗尽。

## 库外作曲程序

按本页安装命令安装 SDK 后，在库外保存 `piece.py`，每次调用 `run(**inputs)` 返回完整的工程字典。以下例子只写主题和曲式。引擎选择各时刻的和弦及其余声部。

```python
from Services.Composer import build_score, generate, layout, parallel_perfect_rule


def run(seed):
    theme = build_score([[dict(pitch=67,duration=[1,2]),dict(pitch=69,duration=[1,2]),72]])
    spec = layout.prepare(theme, tonic=0, mode='major', meter=[2,4],
                          parts=[dict(range=[65,76],program=40),dict(range=[48,64],program=42)],
                          sections=[dict(id='A',bars=2,voice=0),dict(id='B',bars=3,voice=0),
                                    dict(id='C',bars=1,voice=0,cadence=True)],
                          transforms={'B':lambda events:events[::-1]},
                          rules=[parallel_perfect_rule('chorale')])
    return generate(spec=spec, seed=seed, count=1, width=12, candidate_fn=layout.propose)
```

`build_score` 接受按声部排列的事件，MIDI 音高整数、拼写音高、`None` 休止或含 `pitch`、`duration` 的字典均可。默认时值为一个四分音符。自动编号按声部与事件位置确定。`score['voices'][i]` 是第 i 声部的有序事件列表。每个事件有 `id`、`pitch` 和 `duration`。起音为该声部前序时值之和，使用 `Fraction(*event['duration'])` 精确累加。`verify(score,spec)['status'] == 'passed'` 表示检查通过，`violations` 记录违规项。`new_project` 可直接接收已有 ScoreData 和 `empty_spec()`。`fix_voice(project, i)` 锁定第 i 声部的音高和时值。`rewrite(project, score, writable=[dict(voice=0,start=[2,1],end=[4,1])])` 只允许该声部第 2 到第 4 拍之间的改动。

`layout.prepare` 接收单声部有音高的主题。`tonic` 用 0–11 表示主音，0 为 C。`mode` 可取 `major` 或 `minor`。声部按从高到低排列，`range` 含两端，`program` 缺省为 0。每段 `id` 唯一，`bars` 是正整数，`voice` 指定主题声部。`transform` 可含 `shift` 半音数、`reverse`、`axis` 倒影音高和 `stretch` 时值比。随后按段名调用 `transforms` 中的函数，保留每个主题事件的 `id`。动机循环，超过小节余量的音符截短。可选 `chords` 每小节一个从 0 开始的音阶级数。`cadence=True` 约束段末为主和弦且低音为主音。终止时两声部可同奏不同八度的主音，三声部重复主音时须保留和弦三音。规格中 `harmonic-layout.slots` 记录每次起音、来源和和弦域。成谱每音的 `source.theme_event` 指向主题事件。

`generate(spec=spec)` 可直接读取冻结的曲式主题。`candidate_fn(request)` 接收 `spec`、`score`、`seed` 和 `budget`，返回 `{'patch':{'score':完整谱面}}` 和可序列化的决策数据。可以先调用 `layout.propose(request)` 再加工结果。`parallel_perfect_rule('palestrina')` 在配音时排除平行纯音程。`chorale` 默认每处计 3 分，可用 `dict(rule,weight=[1,3])` 设置有理权重。每次起音只保留 `width` 个状态，优先降低平行代价，再降低声部移动距离。成谱后 `verify(score,spec)` 全曲重查。`current(project)` 返回当前版本，`current(project,'v2')` 读取指定父版。

`layout.revoice(project,'B',pitches={'v1-s6':60})` 在 B 段指定事件的 MIDI 音高并重新求解。事件编号用成谱的 `id`。其余段落和显式锁定的事件保持原值。无解时捕获 `layout.VoicingConflict`，从 `details` 读取 `rule`、`beat`、`events` 与 `locks`。失败不写版本。去掉 `pitches` 后再次调用即可撤销临时条件并重求解。若要构造跨段平行五度，可让前段以 G4 和 C4 终止，下一段以 A4 开始，临时要求低音为 D4，同时允许 F4 作为替代。

```sh
python -c "import json, piece, pathlib; from Services.Composer import write_project; pathlib.Path('inputs.json').write_text(json.dumps(dict(seed=17))); write_project(piece.run(seed=17),'project.json')"
python -m Services.Composer.cli package project.json piece.zip --inputs inputs.json --program piece.py
python -m Services.Composer.cli replay-package piece.zip --rebuild proof
python -m Services.Composer.cli rerun-package piece.zip --trusted-program piece.py
```

Python 接口为 `from Services.Composer import release`，再调用 `release.package(project,path,inputs=inputs,program=local_path)`、`release.replay(path,proof_directory)` 和 `release.rerun(path,trusted_program=local_path)`。库外入口采用单文件，依赖标准库和公开 SDK。重跑只执行显式信任的本地文件，要求 Python、依赖版本、SDK 与入口源码相符。请先审阅程序和输入。重放只重建数据及证书源码。实际 Lean 编译和公理审计在 218 或 CI 单独执行。

## 四重奏

安装后可以在库外从八拍主题续写。`prepare` 保留主题事件，`continue_piece` 补成 32 小节四重奏，`rewrite-middle` 只改写第 9 至 24 小节。

```python
from pathlib import Path
import json
from Services.Composer import build_score

theme = build_score([[74,78,76,81,79,78,76,74]])
Path('theme.json').write_text(json.dumps(theme), encoding='utf-8')
```

```sh
musiclib-composer prepare 'D 大调弦乐四重奏，4/4 拍，32 小节，96 BPM' --score theme.json --output prefix.json
musiclib-composer continue_piece prefix.json continued.json --seed 17 --count 2 --select c2
musiclib-composer rewrite-middle continued.json revised.json
musiclib-composer verify revised.json
musiclib-composer explain revised.json --event q3-e033 --brief
musiclib-composer certificate revised.json --output revised-cert.json
musiclib-composer replay revised.json revised-cert.json
musiclib-composer package revised.json revised.zip
musiclib-composer replay-package revised.zip --rebuild quartet-proof
```

以下命令在仓库根目录从文字规格创建四重奏。

```sh
python Services/Composer/cli.py prepare 'D 大调弦乐四重奏，4/4 拍，32 小节，每分钟 96 个四分音符' --output _out/spec.json
python Services/Composer/cli.py generate quartet-32 _out/q.json --spec _out/spec.json --backend constraint --seed 17 --count 2 --select c2
python Services/Composer/cli.py rewrite-middle _out/q.json _out/revision.json
python Services/Composer/cli.py verify _out/revision.json
python Services/Composer/cli.py explain _out/revision.json --event q3-e033 --brief
python Services/Composer/cli.py certificate _out/revision.json --output _out/cert.json
python Services/Composer/cli.py replay _out/revision.json _out/cert.json
python Services/Composer/cli.py package _out/revision.json _out/q.zip
python Services/Composer/cli.py replay-package _out/q.zip --rebuild _out/rebuilt
```

`--material` 接受 ScoreData v1 单声部主题，需提供 D 大调 C♯5 至 D6 内的八个四分音符。默认主题在 `materials.json` 中。`prepare` 按字面提取显式条件，保存原文和匹配位置。给定主题的拼写、时值及演奏字段保留在开头。`rewrite-middle` 改写第 9–24 小节，锁定前八小节和再现部。`verify --version v2` 复查选定的原版。MIDI 写入 96 BPM 的每拍 625000 微秒和程序号 40、40、41、42。128 拍对应 80 秒，音源尾音另计。

## 四组作品与局部修改

查询事件时，`--brief` 给出位置、材料来源、改写方式和原始候选编号。四重奏另列该八拍段的选择规则、各方案可行性和声部移动量。省略 `--brief` 可查看完整生成记录。

```sh
python Services/Composer/cli.py generate long-form _out/chamber.json
python Services/Composer/cli.py arrange _out/chamber.json orchestra _out/orchestra.json
python Services/Composer/cli.py revise _out/orchestra.json middle-orchestration _out/movement.json
python Services/Composer/cli.py generate song _out/song.json
python Services/Composer/cli.py revise _out/song.json bridge-texture _out/bridge.json
python Services/Composer/cli.py generate mode _out/mode.json
python Services/Composer/cli.py revise _out/mode.json ornament _out/ornament.json
python Services/Composer/cli.py generate serial _out/row.json
python Services/Composer/cli.py revise _out/row.json regroup _out/regroup.json
python Services/Composer/cli.py generate film _out/film.json
python Services/Composer/cli.py revise _out/film.json move-cue _out/cue.json
python Services/Composer/cli.py generate game _out/game.json
python Services/Composer/cli.py revise _out/game.json redirect _out/path.json
```

各类 `--material` 还可直接读取 ScoreData v1 的单声部四分音符。序列作品使用十二个音符的音级，旋法作品使用八个音符相对 D4 的半音数，其余类型使用八个主题音高。工程的初始版本保留原谱，派生事件按源编号关联。

| 类别 | `--material` JSON 字段 | 修订与复核 |
|---|---|---|
| `long-form` | `theme` 为八个 MIDI 音高 | 三乐章各 64 拍，三声部扩为九声部。中间乐章改配器和交替奏法，保留原三声部及两端乐章。 |
| `song` | `theme`、八个音级根音 `chords`、八个音节 `lyrics` | 仅给和弦时从副歌根音生成旋律。桥段与末次副歌调整钢琴，保留歌词位置、歌声、低音和鼓组。 |
| `mode` | `route` 为八步 Bhupali 路径，使用 0、2、4、7、9 | 保留八拍周期和主干音，添加装饰音。原生频率比保存在 `tuning.json`。 |
| `serial` | `row` 为 0–11 的排列 | 保持原列，更换分组宽度、变换次序与声部交替。 |
| `film` | `theme`、帧率 `fps`、`cues` | 每个提示记录 `id`、`beat`、`frame`、`tolerance_frames`。第二个提示后移两拍，重算时间窗内的材料。 |
| `game` | `theme`、`edges` | 保留过渡到紧张的路径，增加过渡到返回的分支，调整过渡低音。检查各边状态、落拍、首尾音高和各段与入口间的双向可达性。 |

## SDK 和后端

从仓库根目录执行 `python -m Services.Composer.cli --help` 可查看命令行入口，直接运行 `python Services/Composer/cli.py` 使用同一组子命令。四重奏限定 D 大调，显式指定其他调性时报告约束冲突。

SDK 和 CLI 共用 `composer.py`。以下代码以默认生成器创建两个候选，选中后改写，再比较增量复验和全曲复验的完整结果。

```python
from Services.Composer import composer as c

project = c.generate('song', material={'chords':[0,7,5,3,2,4,7,0]}, seed=17)
parent = c.current(project)
version = c.revise(project, 'bridge-texture')
check = c.verify_incremental(parent, version['score'], version['spec'])
assert check['report'] == c.verify(version['score'], version['spec'])
```

`prepare(text, score)` 创建初始工程。`compose` 返回候选列表，`compare` 记录并列、逐项代价与差异事件，`select` 写入选中的版本。`continue_piece` 要求保留输入前缀。`rewrite` 接受可写事件或有理拍区间。`verify_incremental` 从父版本重建时间窗，复用起止时刻和声部实音完全相同的音程关系，重新检查全曲约束。`arrange` 可以接收每声部的 `name`、`program` 和 `range` 组成的数组。`migrate` 支持 ScoreData v1 与旧版 Composer 工程。

七类作品支持 `rule`、`constraint`、`probability`、`llm`。`constraint` 对四重奏优化列出的八拍局部域。其余作品在 `--width` 指定的连续种子范围内先筛除违规候选，再依次最小化偏好代价、各声部相邻实音的半音距离之和及种子偏移。内置概率后端按输入音程频数加一平滑后抽取样式，记录条件概率和自信息。选用 `llm` 时显式提供 `--chat-url` 和 `--model`，兼容 Chat Completions。模型收到未解析意图和候选声部、代价、摘要，只能在给定域中选择。工程保存请求正文与响应，授权信息通过环境变量 `COMPOSER_CHAT_KEY` 传递。仅在授权的测试环境设置 `COMPOSER_CHAT_URL` 和 `COMPOSER_CHAT_MODEL` 启用真实服务集成测试。

`search-domain 规格.json 候选域.json --limit 2` 依次检查给定 ScoreData 数组的前两项，数组内的事件须含稳定编号。省略 `--limit` 可枚举全域。`search_domain` 用有理数比较带权代价，权重可写为 `[1,3]`。结果列出每项违反的约束、代价、已探索域内并列最佳者和剩余数量。`optimal_in_domain`、`infeasible_in_domain` 仅用于 Python 完整枚举的指定域，提前停止标为 `budget_exhausted`。

## 交付与证据范围

歌曲的总谱与主旋律分谱中，每小节首音前都有一个 MusicXML `harmony` 标记，十个根音按 `band.chords` 排列。歌词保留在两次副歌。音列证书逐声部核对 P、I、R、RI 的分组、音高和休止；四重奏改写证书从输入主题计算四次中提琴倒影和延迟八拍的第一小提琴模仿。第 95 拍保留用于再现衔接，末次模仿止于第 94 拍。

`package` 保存工程、材料、规格、总谱、分谱、解释、复验结果、证书输入、重建的 Lean 源码与文件摘要；带 `inputs` 的程序包还保存 `work_program.py`、依赖版本、运行时版本和参与重跑的源码哈希。游戏包另存分段谱和切换图。`replay-package` 离线重建文件，复算候选、选择与修订记录；`rerun` 先比对可信工作树源码与冻结哈希，再在独立 Python 子进程重跑程序，不执行包内未信任源码。`--rebuild` 输出 `ComposerProof.lean` 和 `score-data.json`。Python 重放状态与远程 Lean 内核检查及公理审计分别记录。

MusicXML 与 LilyPond 回读核对拼写音高、时值和声部顺序。MIDI 使用 480 PPQN 和十二平均律音高，丢失异名拼写和原生频率比。项目保留稳定编号和来源。包内 `exchange.json` 记录格式损失。音频、听评和外部模型调用需各自独立的实际执行记录。上述 Python 验收范围到源码重建与交付重放为止。

## 听评登记

批量交付可用 `python -m Services.Composer.portfolio _out/audio-portfolio --backend rule --soundfont "$COMPOSER_SOUNDFONT"`。每类原材料和替换材料分别渲染参考版与修订版，音频、分轨和 PDF 存在各版本的 `audio/` 下。长篇作品的参考版使用九声部配器。追加 `--listeners 3 --required 2 --conditions '固定耳机和音量，各听两遍，影视组同步播放同一画面'` 可为每对音频生成单独的 `listening/` 目录。实验峰值内存汇总只统计渲染前的 Python 阶段。

安装 FluidSynth、LilyPond 和带有 `loudnorm` 的 FFmpeg，将 `COMPOSER_SOUNDFONT` 设为本机音色库文件的绝对路径。以歌曲为例，先按上面的命令生成 `song.json` 和 `bridge.json`。使用同一音色库、速度和播放设备，只改变桥段和末次副歌的钢琴织体。以下命令为三位听者分别登记问卷，每题至少两票偏好修订版才通过。

```sh
python -m Services.Composer.cli render _out/song.json _out/before --soundfont "$COMPOSER_SOUNDFONT"
python -m Services.Composer.cli render _out/bridge.json _out/after --soundfont "$COMPOSER_SOUNDFONT"
python -m Services.Composer.listening register _out/bridge.json _out/before _out/after _out/listen --listeners 3 --required 2 --conditions '同一耳机和音量，关闭音效和自动增益，依次完整播放 A、B 各两遍'
python -m Services.Composer.listening report _out/listen
```

`register` 从修订工程读取父版本和当前版本，核对两份渲染报告、乐谱及音频摘要。七类作品分别预置问题。旋法作品采用原生音高混音。影视听评须在播放条件中指定同一画面及同步起点。综合响度按 EBU R128 测量，统一目标为 −23 LUFS，必要时一起下调以保留峰值余量。对整段施加固定增益后复测，单份与目标的偏差最多 0.10 LU，真峰值上限 −1 dBTP。

组织者保留 `protocol.json`，仅向每位听者分发一个不同的 `packets/<编号>` 子目录。A/B 顺序按听者独立随机化。听者听完后填写 `feedback.json`，逐题填写 `preference`（`A`、`B` 或 `tie`）、`reason`（理由）、`seconds`（从零开始的秒数），并将 `confirmed_human` 设为 `true` 确认本人按登记条件试听。将每份实际收回的问卷依次导入，问卷路径以实际文件为准。

```sh
python -m Services.Composer.listening import _out/listen _out/returned/feedback.json
python -m Services.Composer.listening report _out/listen > _out/listening-report.json
```
`unreviewed` 表示未评，`incomplete` 表示尚未收齐，收齐后按登记标准给出 `passed` 或 `failed`。报告保留技术复核、响度、票数、分歧及原始理由与时间点。问卷自报身份，不采集实名。设置上述音色库变量后，`test_listening.py` 运行实际渲染到匿名分发的集成测试，测试不写入真人记录。游戏听评会按规则中的实际 `gap` 生成间隔并回读每条切换音频；旋法听评使用原生音高混音并记录每个事件的实测频率与误差。
