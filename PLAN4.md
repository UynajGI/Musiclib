# Musiclib 阶段 23–52 归档（第四版）

本页是第四版的验收总表和历史研究目录。共验收 **130/130 项**：第 23–50 阶段有 121 项分支理论研究，第 51 阶段有 5 项跨理论比较，第 52 阶段有 4 项文献核对。一项任务可以包含多条定理、反例和原文对照；统计以本版立项编号为单位。

| 查阅目的 | 入口 |
| --- | --- |
| 按编号查原问题、量词和反例 | [任务索引](PLAN4-Index.md) · [领域目录](#领域目录与文献范围) |
| 查分册中的原著、谱本和取用条件 | [来源总表](PLAN4-Sources.md) · [23–29](PLAN4-Chapters23-29.md) · [30–38](PLAN4-Chapters30-38.md) · [39–44](PLAN4-Chapters39-44.md) · [45–50](PLAN4-Chapters45-50.md) |
| 查跨理论比较和历史候选 | [跨理论来源](Syntax/Bridges/Sources.md) · [任务索引](PLAN4-Index.md#跨理论比较与文献核对) |
| 查当前 Lean 入口和适用范围 | [理论手册](THEORY.md) · [证明蓝图](Blueprint/README.md) · [服务手册](Services/README.md) · [证明范围与开放问题](PLAN4-Sources.md#证明范围与开放问题) |
| 查验收版本与实例 | [分批核对记录](#首轮源码与来源核对) · [末批验证](#第二十五批与文献验收) · [32.1 的登记示例](#命题登记与验收) |

本版沿用[阶段 0–5](PLAN.md)、[阶段 6–11](PLAN2-Review.md)和[阶段 12–22](PLAN3.md)的基础库。查各阶段共同使用的理论时，从[全库理论与证明范围](THEORY.md)进入。声学、演奏与认知部分的结论取决于所列模型。作曲系统、模型评测、语料采集、听觉实验、人工审阅、界面和播放服务均在本次验收范围之外。第三版停止的七项单独保留。

## 基线与统计口径

本版以 2026-12-13 的提交 [`86c9d15`](https://github.com/UynajGI/Musiclib/commit/86c9d1570fa280f39ed66492c24452087b6a148f) 为基线，该提交的 [CI 构建与部署](https://github.com/UynajGI/Musiclib/actions/runs/49055133312)均已通过。其父提交 `ddfc1b0` 在 218 通过 181 个正式模块、15,701 条声明的公理审计及 753 处蓝图引用检查。两版只在 PLAN3 第 9 行有差异。声明数包括定义、实例和辅助引理。PLAN3 已验收 25/32 项，其中另行约定的理论部分完成 13/13。

`0a37669` 是[双端验证版本](#第二十五批与文献验收)，`2cc4d59` 登记文献验收与 130 项勾选。文档修订后的核查见[蓝图导读](Blueprint/README.md#读一个条目核对一个证明)。各阶段的“已有”指立项时可复用的结果，方框中的推广与反例属于库内研究问题，明确引述的原文另列。

| 统计对象 | 分母 | 分子与报告方式 |
| --- | --- | --- |
| 本版任务 | 130 个有编号的方框 | 按[验收条件](#命题登记与验收)核对。52.4a–d 是当时记录的候选，未列入本版 |
| 一部著作中的理论 | 已逐节清点的指定版本中，去重后的定义、规则和命题，三类分列 | 分列完整对应、仅证特例、已给反例、尚缺证明。另列尚未清点的章节 |
| 一个理论分支 | 已登记的著作、流派、时期和命题清单 | 按来源报告可用的定义、一般定理、算法正确性和未解问题。登记重叠命题时共享证明，保留每个出处 |
| 全领域 | 随学科发展持续扩充的领域目录 | 列出已调查分支、待调查分支和跨领域缺口。只有范围与分母明确的局部清单才计算百分比 |

## 首轮源码与来源核对

### 第一至第五批

第 23–51 阶段各选取一般命题写入正式模块，按[第四版来源与命题对照](PLAN4-Sources.md)登记原定义、所选规则、库内推广和待证方向。[逐项对照](PLAN4-Index.md)列出 130 项的假设、现有声明与后续范围。首批六项的声明与谱例见对照表及[蓝图](Blueprint/src/content.tex)末章。首批六项采用同一版源码 [`2c67035`](https://github.com/UynajGI/Musiclib/commit/2c670354e699ccd07f9b108737d9cf15fd3f2de0)，218 验证通过，[GitHub Actions 49062751214](https://github.com/UynajGI/Musiclib/actions/runs/49062751214) 成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 23.1 | [Core.Pitch](Core/Pitch.lean) | `SpelledPitch.coordinates`、`Interval.unique_between`、`applyTo_comp`、`same_key`、`same_class` | <a id="accepted-23-1"></a>[命题](PLAN4-Index.md#item-23-1) |
| 26.1 | [Math.SetTheory.Fourier](Math/SetTheory/Fourier.lean) | `dft_correlation`、`homometric_iff`、`correlation_twelve` | <a id="accepted-26-1"></a>[命题](PLAN4-Index.md#item-26-1) |
| 30.1 | [Math.Meter.LayerFamily](Math/Meter/LayerFamily.lean) | `joint_iff`、`joint_solutions`、`first_joint_after`、`least_cycle` | <a id="accepted-30-1"></a>[命题](PLAN4-Index.md#item-30-1) |
| 32.1 | [Syntax.Language](Syntax/Language.lean) | `predominant_iff`、`dominant_iff`、`tonic_iff`、`mem_analyses`、`parses_iff` | <a id="accepted-32-1"></a>[命题](PLAN4-Index.md#item-32-1) |
| 39.1 | [Math.Global.Chinese](Math/Global/Chinese.lean) | `octave_ratio`、`octave_equiv_iff`、`jingfang_octaves` | <a id="accepted-39-1"></a>[命题](PLAN4-Index.md#item-39-1) |
| 49.1 | [Math.Topos.CoordinationImage](Math/Topos/CoordinationImage.lean) | `Presentation.injective_iff`、`surjective_iff`、`unique_on_image`、`SingleLeg.strict` | <a id="accepted-49-1"></a>[命题](PLAN4-Index.md#item-49-1) |

第二批五项采用源码 [`e2b6559`](https://github.com/UynajGI/Musiclib/commit/e2b65591f2e40a7871704f8fc8ef1f6d24a7a2f7)，218 验证通过，[GitHub Actions 49064969295](https://github.com/UynajGI/Musiclib/actions/runs/49064969295) 成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 24.1 | [Math.Tuning.FiveLimit](Math/Tuning/FiveLimit.lean) | `steps_image`、`kernel_saturated`、`steps_kernel`、`temperament_kernel`、`syntonic_steps` | <a id="accepted-24-1"></a>[命题](PLAN4-Index.md#item-24-1) |
| 28.2 | [Math.Geometry.Matching](Math/Geometry/Matching.lean) | `bounded_iff_hall`、`obstruction_iff`、`minDist_iff_hall`、`unison_tritone` | <a id="accepted-28-2"></a>[命题](PLAN4-Index.md#item-28-2) |
| 29.2 | [Math.SetTheory.Fourier](Math/SetTheory/Fourier.lean) | `spectral_cover`、`tiling_iff_convolution`、`spectral_tiling`、`tiling_examples` | <a id="accepted-29-2"></a>[命题](PLAN4-Index.md#item-29-2) |
| 38.1 | [Math.Transformational.AllIntervals](Math/Transformational/AllIntervals.lean) | `complete_iff`、`last_interval`、`complete_twelve`、`odd_seven` | <a id="accepted-38-1"></a>[命题](PLAN4-Index.md#item-38-1) |
| 46.1 | [Math.Acoustics.Sethares](Math/Acoustics/Sethares.lean) | `cross_derivatives`、`cross_alignment_minimum`、`wide_band_counterexample`、`unaligned_counterexample` | <a id="accepted-46-1"></a>[命题](PLAN4-Index.md#item-46-1) |

第三批两项采用源码 [`fb05fbf`](https://github.com/UynajGI/Musiclib/commit/fb05fbfbf1a0202ccea86b91ae49b3d1cf4be071)，218 验证通过，[GitHub Actions 49067381675](https://github.com/UynajGI/Musiclib/actions/runs/49067381675) 成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 23.2 | [Syntax.Alignment](Syntax/Alignment.lean) | `ordered`、`mem_align`、`pairs_nodup`、`sweep_examples` | <a id="accepted-23-2"></a>[命题](PLAN4-Index.md#item-23-2) |
| 23.3 | [Core.Sounding](Core/Sounding.lean) | `notes_separate`、`notes_trackwise`、`same_sound`、`Equivalent.combine`、`two_tracks` | <a id="accepted-23-3"></a>[命题](PLAN4-Index.md#item-23-3) |

第四批七项采用源码 [`cea07b9`](https://github.com/UynajGI/Musiclib/commit/cea07b95d1f6eb6fc1d237610e0dae0c5b80f232)，218 整库审计通过，共 3,998 个构建任务、16,744 条声明、205 个模块、959 处蓝图引用。负对照、Vuza 卡农、25 个模板与两组 API 检查均通过。[GitHub Actions 49069722224](https://github.com/UynajGI/Musiclib/actions/runs/49069722224) 构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 26.3 | [Math.SetTheory.Fourier](Math/SetTheory/Fourier.lean) | `weighted_complement`、`dft_weighted`、`correlation_complement`、`half_complement`、`distinct_complement` | <a id="accepted-26-3"></a>[命题](PLAN4-Index.md#item-26-3) |
| 27.1 | [Math.Transformational.GIS](Math/Transformational/GIS.lean) | `equivariant_iff`、`based_unique`、`Preserves.comp`、`Preserves.bijective_iff`、`left_iff`、`noncommuting` | <a id="accepted-27-1"></a>[命题](PLAN4-Index.md#item-27-1) |
| 28.3 | [Math.Geometry.VoiceLeading](Math/Geometry/VoiceLeading.lean) 与 [Geodesics](Math/Geometry/Geodesics.lean) | `max_match_iff`、`max_lift_iff`、`sum_lift_iff`、`max_geodesic`、`tritone_arcs`、`dyad_optima` | <a id="accepted-28-3"></a>[命题](PLAN4-Index.md#item-28-3) |
| 30.4 | [Math.Performance.Tempo](Math/Performance/Tempo.lean) | `Pieces.integrable`、`seconds_join`、`seconds_regular`、`seconds_inverse`、`stopped`、`pause_range` | <a id="accepted-30-4"></a>[命题](PLAN4-Index.md#item-30-4) |
| 31.1 | [Syntax.Phrase.Proportions](Syntax/Phrase/Proportions.lean) | `proportional_iff`、`adjacent_iff_relative`、`short_intervals`、`runs_rest`、`proportion_examples` | <a id="accepted-31-1"></a>[命题](PLAN4-Index.md#item-31-1) |
| 31.4 | [Syntax.Phrase.Lyrics](Syntax/Phrase/Lyrics.lean) | `exists_iff`、`unique_iff`、`syllabic`、`melisma`、`tone_conflict` | <a id="accepted-31-4"></a>[命题](PLAN4-Index.md#item-31-4) |
| 33.1 | [Syntax.Harmony.Partimento](Syntax/Harmony/Partimento.lean) | `only_three_changes`、`intersection_iff`、`table_realizable`、`common_iff` | <a id="accepted-33-1"></a>[命题](PLAN4-Index.md#item-33-1) |

第五批三项采用源码 [`ea55f44`](https://github.com/UynajGI/Musiclib/commit/ea55f4479f5479a0bb13af8e0d1f47e3204ba492)，218 整库审计通过，共 3,999 个构建任务、16,791 条声明、206 个模块、982 处蓝图引用。[GitHub Actions 49071808952](https://github.com/UynajGI/Musiclib/actions/runs/49071808952) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 47.3 | [Syntax.Instruments.Orchestration](Syntax/Instruments/Orchestration.lean) | `latest_onset`、`balanced_iff`、`clear_throughout`、`crescendo_missed` | <a id="accepted-47-3"></a>[命题](PLAN4-Index.md#item-47-3) |
| 49.4 | [Math.Topos.Power](Math/Topos/Power.lean) 与 [TerminalPower](Math/Topos/TerminalPower.lean) | `internalPower`、`powerSubobject`、`power_natural`、`powerSections`、`truthOpens`、`sheafify_at_point`、`internalThree`、`rawTwo`、`discreteSections`、`discreteRaw`、`discreteTruth` | <a id="accepted-49-4"></a>[命题](PLAN4-Index.md#item-49-4) |
| 50.1 | [Math.Observation](Math/Observation.lean) 与 [Syntax.Analysis.Semiotics](Syntax/Analysis/Semiotics.lean) | `possible_refinement`、`allows_iff`、`reception_iff`、`decoder_iff`、`context_iff`、`context_resolves`、`intention_allowed`、`reception_exact`、`empty_convention`、`Example.strict_refinement`、`Example.receiver_disagrees` | <a id="accepted-50-1"></a>[命题](PLAN4-Index.md#item-50-1) |

### 第六至第十批

第六批九项采用源码 [`77cf745`](https://github.com/UynajGI/Musiclib/commit/77cf745ce1d9bcaccd93cbb1a314db52194c541c)，218 整库审计通过，共 4,008 个构建任务、17,134 条声明、215 个模块、1,056 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49075186740](https://github.com/UynajGI/Musiclib/actions/runs/49075186740) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 24.2 | [Math.Tuning.Temperament](Math/Tuning/Temperament.lean) | `matrix_saturation`、`kill_columns`、`quotient_torsion_free_iff`、`change_coordinates`、`doubled_comma`、`rational_span_double` | <a id="accepted-24-2"></a>[命题](PLAN4-Index.md#item-24-2) |
| 24.3 | [Math.Tuning.Approximation](Math/Tuning/Approximation.lean) | `period_step`、`two_closest`、`weight_interval_iff`、`weight_cover`、`optimal_iff`、`energy_optimal`、`boundary_weights`、`errors_glb`、`errors_least_iff`、`fifth_unattained` | <a id="accepted-24-3"></a>[命题](PLAN4-Index.md#item-24-3) |
| 24.4 | [Math.Tuning.Fifths](Math/Tuning/Fifths.lean) | `closes_iff`、`pythagorean_meantone`、`remaining_bound`、`spread_optimal`、`four_adjusted`、`neidhardt_amounts`、`neidhardt_closes`、`drift_free_iff` | <a id="accepted-24-4"></a>[命题](PLAN4-Index.md#item-24-4) |
| 25.1 | [FiveLimit](Math/Tuning/FiveLimit.lean)、[Scale](Math/Tuning/Scale.lean)、[Comparison](Math/Tuning/Comparison.lean) 与 [Myhill](Math/Tuning/Myhill.lean) | `generated_injective`、`cyclic_neighbor`、`myhill_iff_coprime`、`dense_even`、`small_wellFormed`、`pair_properties`、`filled_pair`、`four_six`、`wellFormed_of_myhill`、`noncoprime_myhill` | <a id="accepted-25-1"></a>[命题](PLAN4-Index.md#item-25-1) |
| 25.2 | [Math.Tuning.Modes](Math/Tuning/Modes.lean) | `transpose_iff`、`gap_iff`、`gap_least`、`mode_count`、`stabilizer_count`、`limited_iff`、`omitted_example`、`inversion_distinct` | <a id="accepted-25-2"></a>[命题](PLAN4-Index.md#item-25-2) |
| 26.4 | [Math.SetTheory.Triple](Math/SetTheory/Triple.lean) | `bispectrum`、`triple_iff_translate`、`zero_ambiguity`、`phase_extension_iff`、`same_triple`、`missing_phases`、`third_distinguishes` | <a id="accepted-26-4"></a>[命题](PLAN4-Index.md#item-26-4) |
| 29.1 | [MetricalPeriods](Math/Rhythm/MetricalPeriods.lean) 与 [ScaleRotation](Math/Rhythm/ScaleRotation.lean) | `least_period`、`periods_card`、`euclidean_periods`、`boundary_periods`、`maximallyEven_iff_rotation`、`common_rotation`、`bjorklund_rotations` | <a id="accepted-29-1"></a>[命题](PLAN4-Index.md#item-29-1) |
| 29.3 | [Math.Rhythm.TilingOrbits](Math/Rhythm/TilingOrbits.lean) | `related_equivalence`、`invariants`、`unique_least`、`canonical_iff`、`different_orbits` | <a id="accepted-29-3"></a>[命题](PLAN4-Index.md#item-29-3) |
| 29.4 | [Math.Rhythm.Replacement](Math/Rhythm/Replacement.lean) | `replacement_iff`、`replacement_spectrum`、`composite_iff`、`replacement_period`、`pairwise_not_enough` | <a id="accepted-29-4"></a>[命题](PLAN4-Index.md#item-29-4) |

第七批七项采用源码 [`5ced65f`](https://github.com/UynajGI/Musiclib/commit/5ced65f6ef14afbe37e5dd1db4c8df22a28b1241)，218 整库审计通过，共 4,018 个构建任务、18,127 条声明、225 个模块、1,153 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49079991452](https://github.com/UynajGI/Musiclib/actions/runs/49079991452) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 23.4 | [Core.Ties](Core/Ties.lean)、[Core.Repeats](Core/Repeats.lean) 与 [Phrase.Ornament](Syntax/Phrase/Ornament.lean) | `Ties.terminating`、`Ties.normal_form`、`Ties.unique_normal`、`Ties.sound_preserved`、`Ties.reattack`、`Ties.middle_c`、`Passage.expand_length`、`Passage.read_position`、`Passage.body_twice`、`Passage.tied_play`、`Passage.first_second`、`short_grace_iff`、`borrowed_boundary`、`grace_example` | <a id="accepted-23-4"></a>[命题](PLAN4-Index.md#item-23-4) |
| 31.3 | [Phrase.Reduction](Syntax/Phrase/Reduction.lean) 与 [Polyphony.Reduction](Syntax/Polyphony/Reduction.lean) | `Ornament.terminating`、`Ornament.normal_form`、`short_unique`、`disjoint_steps`、`passing_fork`、`contract_sound`、`contract_terminating`、`turn_and_appoggiatura`、`Reduction.flanks`、`Drop.invariant`、`Reduction.terminating`、`Reduction.normal_form`、`Reduction.unique_normal`、`Example.suspension` | <a id="accepted-31-3"></a>[命题](PLAN4-Index.md#item-31-3) |
| 33.2 | [Harmony.Realizations](Syntax/Harmony/Realizations.lean) | `altered_interval`、`existing_iff`、`mem_columns`、`mem_settings`、`prepared_iff`、`sustained_iff`、`held_resolution`、`Example.omission_and_doubling`、`Example.one_event`、`Example.impossible_preparation` | <a id="accepted-33-2"></a>[命题](PLAN4-Index.md#item-33-2) |
| 34.2 | [Counterpoint.Exchange](Syntax/Counterpoint/Exchange.lean) | `standard`、`complementary`、`crosses`、`twice`、`treated_perform`、`parallel_perform`、`all_stages_iff`、`three_octaves`、`intermediate_crossing` | <a id="accepted-34-2"></a>[命题](PLAN4-Index.md#item-34-2) |
| 34.3 | [Polyphony.Thematic](Syntax/Polyphony/Thematic.lean) 与 [ProportionalCanon](Syntax/Polyphony/ProportionalCanon.lean) | `Canon.common_iff`、`scale_elapsed`、`reverse_elapsed`、`invert_elapsed`、`Canon.proportional_iff`、`reverse_twice`、`invert_twice`、`cumulative`、`written_cycle`、`class_cycle`、`phase_cycle`、`Example.meeting`、`Example.octave_return` | <a id="accepted-34-3"></a>[命题](PLAN4-Index.md#item-34-3) |
| 34.4 | [Polyphony.Thematic](Syntax/Polyphony/Thematic.lean) 与 [Entries](Syntax/Polyphony/Entries.lean) | `unique_transpose`、`tonal_shape`、`real_shape`、`mem_positions`、`mem_occurrences`、`at_split`、`mem_placements`、`exposition_entries`、`stretto_iff`、`presentation_iff`、`episode_iff`、`multiple_iff`、`solo_conflict` | <a id="accepted-34-4"></a>[命题](PLAN4-Index.md#item-34-4) |
| 34.5 | [Polyphony.ArcConsistency](Syntax/Polyphony/ArcConsistency.lean) 与 [Polyphony.Windows](Syntax/Polyphony/Windows.lean) | `Network.prune_iff`、`Network.decrease`、`Network.stable`、`Network.complete`、`Network.fifths_path`、`Network.odd_cycle`、`Windows.walk_append`、`Windows.mem_forward`、`Windows.mem_backward`、`Windows.splice`、`Windows.last_pair`、`Windows.summary_iff`、`Windows.last_note_fails` | <a id="accepted-34-5"></a>[命题](PLAN4-Index.md#item-34-5) |

第八批七项采用源码 [`39d2d54`](https://github.com/UynajGI/Musiclib/commit/39d2d54f308f5c39760cdbf515ccb42ae60445c5)，218 整库审计通过，共 4,037 个构建任务、18,770 条声明、237 个模块、1,251 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49082441942](https://github.com/UynajGI/Musiclib/actions/runs/49082441942) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 34.1 | [Syntax.Species](Syntax/Species.lean)、[Counterpoint.Windows](Syntax/Counterpoint/Windows.lean)、[SpeciesEvidence](Syntax/Counterpoint/SpeciesEvidence.lean) 与 [Conflicts](Syntax/Counterpoint/Conflicts.lean) | `regular_iff`、`tied_iff`、`florid_iff`、`final_iff`、`rhythm_iff`、`durations_iff`、`cantus_iff`、`endpoints_iff`、`parallels_iff`、`treatment_iff`、`dissonances_iff`、`valid_iff`、`leaps_iff`、`Example.divisions`、`contextChecks_eq`、`contextChecks_iff`、`Window.mem_faults`、`Window.same_event`、`Window.interval_iff`、`Window.shortest_spec`、`Conflict.diagnostics`、`Conflict.interval_iff`、`Conflict.least_width`、`Conflict.clear_iff`、`Conflict.shortest_iff`、`Conflict.shortest_spec`、`Example.suspension`、`Example.shortest_conflict` | <a id="accepted-34-1"></a>[命题](PLAN4-Index.md#item-34-1) |
| 45.2 | [Sound.Resonance](Math/Sound/Resonance.lean) | `gcd_fundamental`、`order_examples`、`order_support`、`order_fundamental`、`missing_iff`、`exact_compatibility`、`bounded_compatibility`、`small_compatible`、`mistuned_100Hz` | <a id="accepted-45-2"></a>[命题](PLAN4-Index.md#item-45-2) |
| 45.3 | [Sound.Levels](Math/Sound/Levels.lean)、[Timbre](Math/Sound/Timbre.lean) 与 [Gain](Math/Sound/Gain.lean) | `modal_linearity`、`opposite_phase`、`PressureWindow.mean_square`、`PressureWindow.superposition`、`PressureWindow.additive_iff`、`PressureWindow.opposite_sources`、`level_equivalence`、`power_gain`、`bandPower_gain`、`centroid_gain`、`centroid_scale`、`variance_scale`、`bandwidth_gain`、`bandwidth_scale`、`descriptors_gain`、`Envelope.played_shift`、`Envelope.rise_invariant` | <a id="accepted-45-3"></a>[命题](PLAN4-Index.md#item-45-3) |
| 45.4 | [Sound.Propagation](Math/Sound/Propagation.lean) | `Scene.arrivals`、`Scene.same_direction`、`Scene.cancellation`、`geometric_error`、`Scene.reflection_tail`、`DiffuseRoom.reaches`、`DiffuseRoom.unique_time`、`DiffuseRoom.shorter_iff`、`DiffuseRoom.finite_decay_iff` | <a id="accepted-45-4"></a>[命题](PLAN4-Index.md#item-45-4) |
| 46.2 | [Acoustics.Criteria](Math/Acoustics/Criteria.lean) 与 [Tails](Math/Acoustics/Tails.lean) | `extrema`、`cross_continuous`、`finite_optima`、`tuning_iff`、`pure_roughness_iff`、`pure_harmonicity_iff`、`common_iff`、`shortest_iff`、`octave_comparison`、`rectangular_tail`、`rough_tail`、`harmonic_tail`、`rough_finite`、`harmonic_finite` | <a id="accepted-46-2"></a>[命题](PLAN4-Index.md#item-46-2) |
| 46.3 | [Sound.Masking](Math/Sound/Masking.lean) | `bandPower_pos_iff`、`bandPower_strict_iff`、`Scene.compressed_iff`、`Scene.wider`、`Scene.masked_simultaneously`、`Scene.louder_masker`、`Scene.temporal_gain`、`Scene.fixed_threshold`、`Scene.no_static_decoder` | <a id="accepted-46-3"></a>[命题](PLAN4-Index.md#item-46-3) |
| 46.4 | [Sound.Identification](Math/Sound/Identification.lean) 与 [Streams](Math/Sound/Streams.lean) | `greatest_decodes`、`octave_ambiguity`、`missing_pair`、`directions_iff`、`frontal`、`front_back`、`left_right`、`onset_partition`、`onset_collision`、`frame_iff`、`crossed_iff`、`solutions`、`unique_iff`、`coherent_iff`、`crossing` | <a id="accepted-46-4"></a>[命题](PLAN4-Index.md#item-46-4) |

第九批一项采用源码 [`c3085ba`](https://github.com/UynajGI/Musiclib/commit/c3085ba36f6f0e3a865ac040f143795f8e1c7d19)，218 整库审计通过，共 4,041 个构建任务、18,846 条声明、241 个模块、1,280 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49084729199](https://github.com/UynajGI/Musiclib/actions/runs/49084729199) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 45.1 | [Sound.Waves](Math/Sound/Waves.lean)、[Orthogonality](Math/Sound/Orthogonality.lean)、[Expansion](Math/Sound/Expansion.lean)、[Stiffness](Math/Sound/Stiffness.lean)、[Oscillator](Math/Sound/Oscillator.lean) 与 [Scene](Math/Sound/Scene.lean) | `mode_equation`、`wave`、`string_shape`、`fixed`、`open_pipe`、`stopped_pipe`、`full_orthogonal`、`half_orthogonal`、`sine_expansion`、`stopped_expansion`、`pair_values`、`stiff`、`pinned`、`round_string`、`angular_frequency`、`stiff_string`、`first_partial`、`ratio_to_first`、`first_shift`、`energy_deriv`、`dissipative`、`strict_iff`、`damped_mode`、`mode_decay`、`initial_loss`、`normal_iff`、`mode_values`、`split_iff`、`single_motion` | <a id="accepted-45-1"></a>[命题](PLAN4-Index.md#item-45-1) |

第十批两项采用源码 [`f4e668d`](https://github.com/UynajGI/Musiclib/commit/f4e668d05cc92997d20c741bb49e97035e9e38af)，218 整库审计通过，共 4,048 个构建任务、19,159 条声明、248 个模块、1,339 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49087535700](https://github.com/UynajGI/Musiclib/actions/runs/49087535700) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 47.1 | [Instruments.Paths](Syntax/Instruments/Paths.lean)、[Playing](Syntax/Instruments/Playing.lean)、[Vocal](Syntax/Instruments/Vocal.lean)、[Air](Syntax/Instruments/Air.lean) 与 [Fingerings](Syntax/Instruments/Fingerings.lean) | `line_nodup`、`notes_nodup`、`Machine.trace_iff`、`Machine.complete_iff`、`Machine.both_iff`、`Machine.blocks_iff`、`Machine.single_iff`、`Keyboard.keys_iff`、`Keyboard.pedal_path`、`Guitar.fret_path`、`Bowed.bow_path`、`Percussion.hand_path`、`Percussion.alternating`、`Breath.breathing_iff`、`Wind.wind_path`、`Singing.bridge_iff`、`Singing.route_iff`、`Singing.vocal_path`、`Air.segments_iff`、`Air.more_air`、`Air.full_iff`、`Air.negative_cost`、`Schedule.run_iff`、`Breath.refill_iff`、`Wind.Example.two_segments`、`Melodic.mem_rows`、`Melodic.nodup`、`Melodic.path`、`Melodic.unrestricted`、`Melodic.major_triad` | <a id="accepted-47-1"></a>[命题](PLAN4-Index.md#item-47-1) |
| 47.4 | [Performance.Groove](Math/Performance/Groove.lean)、[Breakpoints](Math/Performance/Breakpoints.lean)、[VectorField](Math/Performance/VectorField.lean) 与 [Transform](Math/Performance/Transform.lean) | `Groove.phase_comp`、`Groove.warp_comp`、`Groove.warp_inverse`、`Groove.warp_strict`、`Transform.ratio`、`Transform.ticks`、`Grid.ordered`、`Grid.realizes`、`Grid.map_marks`、`Grid.single`、`Grid.comp`、`Grid.warp_comp`、`Grid.warp_inverse`、`Grid.warp_strict`、`Grid.beat`、`Transform.two_marks`、`Transform.mapped_stop`、`Transform.phrase_end`、`Transform.simultaneous`、`Transform.reattack_iff`、`Transform.gate_reattack`、`Transform.gate_end`、`Transform.timing_comp`、`Transform.timing_commute_iff`、`Transform.gate_order`、`Transform.affine_gate`、`independent_commute`、`Transform.crescendo_order`、`Transform.end_beat`、`Transform.short_triplet`、`Transform.rubato_swing` | <a id="accepted-47-4"></a>[命题](PLAN4-Index.md#item-47-4) |

### 第十一至第十五批

第十一批三项采用源码 [`529c194`](https://github.com/UynajGI/Musiclib/commit/529c19431b68925a7ebae70cf0b7b4ba0ad36583)，218 整库审计通过，共 4,060 个构建任务、19,450 条声明、255 个模块、1,395 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49090133970](https://github.com/UynajGI/Musiclib/actions/runs/49090133970) 在同一提交上构建与部署成功。

26.2 依据 Nuño 的论述区分两种规范排列，另与 music21 v9.7.1 的 223 个非空音级集类别逐项核对，Forte 原书附表未取得。47.5 区分固定向量场和自由连续轨迹。对状态统一 Lipschitz 的同一场，两条全时解在一个时刻相同即处处相同。自由连续轨迹出现同采样异解的充要条件是采样集不稠密。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 26.2 | [SetTheory.Orbits](Math/SetTheory/Orbits.lean)、[Orders](Math/SetTheory/Orders.lean)、[Cardinality](Math/SetTheory/Cardinality.lean) 与 [Numbering](Math/SetTheory/Numbering.lean) | `affineRel`、`inversion_affine`、`inversion_homometric`、`canonical_iff`、`classification_complete`、`classification_count`、`orbit_examples`、`affine_not_homometric`、`PrimeForm.mem_ascending`、`PrimeForm.unique`、`PrimeForm.equal_iff`、`PrimeForm.same_orbit`、`PrimeForm.complement_iff`、`PrimeForm.five_twenty`、`PrimeForm.six_partners`、`Cardinality.subset_sum`、`Cardinality.ways_card`、`Cardinality.expand_card`、`Cardinality.fixedEquiv`、`Cardinality.fixed_count`、`Cardinality.burnside`、`Cardinality.all_sizes`、`Cardinality.catalog`、`Cardinality.classification_card`、`Numbering.earlier`、`Numbering.serial_iff`、`Numbering.serial_inj_iff`、`Numbering.consecutive`、`Numbering.four_note_order`、`Numbering.z_pair` | <a id="accepted-26-2"></a>[命题](PLAN4-Index.md#item-26-2) |
| 47.2 | [Instruments.Transposition](Syntax/Instruments/Transposition.lean) 与 [Allocation](Syntax/Instruments/Allocation.lean) | `Instrument.sound_iff`、`Instrument.rangeEquiv`、`Instrument.in_compass_iff`、`Instrument.concert_iff`、`Instrument.octave_change`、`Instrument.octave_sound`、`Instrument.doubles_iff`、`Instrument.octave_double`、`Instrument.piccolo`、`Instrument.decode_iff`、`Instrument.enharmonic`、`Instrument.unequal_thirds`、`Texture.forget`、`Texture.reassemble`、`Texture.multiplicity`、`Texture.sections_iff`、`Texture.elapsed`、`Texture.split_ensemble`、`Texture.sustained_frame`、`Texture.Example.same_frames`、`Texture.Example.different_entries` | <a id="accepted-47-2"></a>[命题](PLAN4-Index.md#item-47-2) |
| 47.5 | [Performance.Trajectories](Math/Performance/Trajectories.lean) 与 [Sampling](Math/Performance/Sampling.lean) | `positive_local`、`global_solution`、`same_sample`、`commute_iff`、`crescendo_shift`、`ambiguous_iff`、`pulse_smooth`、`pulse_zero`、`smooth_alternative`、`score_map`、`score_iff`、`same_score`、`two_notes` | <a id="accepted-47-5"></a>[命题](PLAN4-Index.md#item-47-5) |

第十二批六项采用源码 [`b56dd24`](https://github.com/UynajGI/Musiclib/commit/b56dd24b8ec9174d68fa13b7c7228d7e477d0476)，218 整库审计通过，共 4,066 个构建任务、19,928 条声明、261 个模块、1,456 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49092976535](https://github.com/UynajGI/Musiclib/actions/runs/49092976535) 在同一提交上构建与部署成功。

32.2 固定调和旧词汇的叶标签时读法不增加。32.3 按指定声部、实际拼写和许可后继消歧。32.4 的路径对应覆盖全部合法划分，五列谱的解数只在给定两项候选中计算。33.3 按到达事件的归属划分重叠与回避。33.4 在给定分析表的实际标签值域上解码。37.1 分别检查旋律音的许可与配置中根音、五音的省略。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 32.2 | [Harmony.Extensions](Syntax/Harmony/Extensions.lean) | `Extensions.check_iff`、`Extensions.embed`、`Extensions.old_readings`、`Extensions.surface_lift`、`Extensions.original`、`Extensions.conservative`、`Extensions.new_readings`、`Extensions.plagal` | <a id="accepted-32-2"></a>[命题](PLAN4-Index.md#item-32-2) |
| 32.3 | [Harmony.Resolutions](Syntax/Harmony/Resolutions.lean) | `Resolutions.same_keys`、`Resolutions.mem_survivors`、`Resolutions.unique_iff`、`Resolutions.distinguishes`、`Resolutions.diminished_fifth`、`Resolutions.opposite_motion`、`Resolutions.Example.resolution_pair`、`Resolutions.Example.other_resolutions` | <a id="accepted-32-3"></a>[命题](PLAN4-Index.md#item-32-3) |
| 32.4 | [Harmony.Partitions](Syntax/Harmony/Partitions.lean) | `Partitions.local_goal`、`Partitions.structural_iff`、`Partitions.forward`、`Partitions.Path.covers`、`Partitions.path_of_cover`、`Partitions.partitions_iff`、`Partitions.mem_choices`、`Partitions.Example.two_plans`、`Partitions.Example.passing_only` | <a id="accepted-32-4"></a>[命题](PLAN4-Index.md#item-32-4) |
| 33.3 | [Harmony.Cadences](Syntax/Harmony/Cadences.lean) | `Cadences.full_iff`、`Cadences.bass`、`Cadences.outer_iff`、`Cadences.ending_append`、`Cadences.closes_iff`、`Cadences.shared_event`、`Cadences.next_phrase`、`Cadences.Example.limits`、`Cadences.Example.soprano_from_five`、`Cadences.Example.other_endings` | <a id="accepted-33-3"></a>[命题](PLAN4-Index.md#item-33-3) |
| 33.4 | [Harmony.Labels](Syntax/Harmony/Labels.lean) 与 [Phrase.Elaboration](Syntax/Phrase/Elaboration.lean) | `Labels.agrees_iff`、`Labels.label_readings`、`Labels.collisions`、`Labels.spelling_shift`、`Labels.bass_shift`、`Labels.above_shift`、`Labels.figures_shift`、`Schema.fit_move`、`Schema.replace_bass`、`Schema.bass_length`、`Schema.passing_bass`、`Schema.meyer_passing`、`Figured.head_iff`、`Figured.replace_iff`、`Figured.insert_iff`、`Figured.prefix_iff`、`Figured.passing_column` | <a id="accepted-33-4"></a>[命题](PLAN4-Index.md#item-33-4) |
| 37.1 | [Jazz](Syntax/Jazz.lean) 与 [Styles.ModernJazz](Syntax/Styles/ModernJazz.lean) | `tritone_substitution`、`JazzVoicingRuleSet`、`rootless_shell`、`present`、`common_melody`、`reharmonize_iff`、`shared_extensions`、`mem_dominant_content`、`mem_shared`、`tritone_line`、`extension_allowed`、`voiced_subset`、`shell_exists`、`sharp_exists`、`sharp_line`、`extended_voices` | <a id="accepted-37-1"></a>[命题](PLAN4-Index.md#item-37-1) |

第十三批四项采用源码 [`7536371`](https://github.com/UynajGI/Musiclib/commit/7536371fddb3ee68f89e2a98a7522b1de8e48743)，218 整库审计通过，共 4,072 个构建任务、20,791 条声明、267 个模块、1,506 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49095717365](https://github.com/UynajGI/Musiclib/actions/runs/49095717365) 在同一提交上构建与部署成功。

35.1 固定主音，要求内部扩缩之后的后段独立有终止。35.2 逐列保留来源，反复另记遍次，重叠段只奏一次。35.3 副题非空，五种类型的划界例均允许过渡以主部材料开头。35.4 允许空终结片段，有限规则表中同长子边须严格降秩。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 35.1 | [Phrase.Classical](Syntax/Phrase/Classical.lean) 与 [Functions](Syntax/Phrase/Functions.lean) | `Passage.aligned_span`、`Passage.aligned_append`、`Passage.cadence_append`、`Insertion.cadences`、`rewrite_preserves`、`revision_chain`、`Functions.cadential`、`Functions.phrase`、`Functions.sentence_or_hybrid`、`Functions.disjoint`、`Functions.HybridKind.fit`、`Functions.first_iff`、`Functions.excludes_sentence`、`Functions.Example.grouping`、`Functions.Example.hybrids`、`Functions.Example.endpoint` | <a id="accepted-35-1"></a>[命题](PLAN4-Index.md#item-35-1) |
| 35.2 | [Phrase.Forms](Syntax/Phrase/Forms.lean)、[Coverage](Syntax/Phrase/Coverage.lean)、[Form.Derivation](Syntax/Form/Derivation.lean) 与 [Sections](Syntax/Form/Sections.lean) | `Rondo.refrains`、`Tree.forget`、`Tree.locate`、`Tree.same_origins`、`Derives.length`、`Derives.cover`、`Form.of_cover`、`Form.coverage_iff`、`Form.repeated_source`、`Form.Example.overlap_and_repeat`、`Ternary.bridge`、`Form.no_return`、`Form.tutti_contour`、`Form.turns_roles`、`Design.check_iff`、`Form.Example.forms`、`Form.Example.nested`、`Form.Example.torelli_bars` | <a id="accepted-35-2"></a>[命题](PLAN4-Index.md#item-35-2) |
| 35.3 | [Form.Sonata](Syntax/Form/Sonata.lean)、[Phrase.Development](Syntax/Phrase/Development.lean)、[Polyphony.Thematic](Syntax/Polyphony/Thematic.lean) 与 [Form.Rotations](Syntax/Form/Rotations.lean) | `Rotation.trace`、`readRegions`、`Sonata.trace_iff`、`rotation_valid_iff`、`valid_traces`、`accepted_trace`、`accepted_recap`、`trace_examples`、`Piece.developed`、`Sonata.Valid`、`sonata_principle`、`secondary_return`、`Sonata.example_valid`、`Sonata.reject_relabel`、`Sonata.development_present`、`Sonata.other_designs`、`Sonata.refrain_closes`、`secondary_transposition`、`Sonata.degrees_shift`、`Sonata.secondary_iff`、`Sonata.unique_recap`、`Kind.exposition`、`Sonata.opening_trace`、`two_boundaries`、`Sonata.all_five`、`Sonata.missing_pause` | <a id="accepted-35-3"></a>[命题](PLAN4-Index.md#item-35-3) |
| 35.4 | [Form.Parsing](Syntax/Form/Parsing.lean) 与 [Readings](Syntax/Form/Readings.lean) | `Ranking.decreases`、`Parsing.sound`、`Parsing.complete`、`Parsing.mem_parses`、`Parsing.no_loss`、`Parsing.translates_iff`、`Cycle.arbitrary`、`Cycle.no_finite_list`、`Readings.boundary_iff`、`Readings.common_iff`、`Readings.equivalent_iff`、`Readings.Example.divergence`、`Readings.Example.multiple` | <a id="accepted-35-4"></a>[命题](PLAN4-Index.md#item-35-4) |

第十四批三项采用源码 [`0fc6dc6`](https://github.com/UynajGI/Musiclib/commit/0fc6dc60631aeb695f495525180feccaf84cba77)，218 整库审计通过，共 4,077 个构建任务、21,064 条声明、272 个模块、1,543 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49098249123](https://github.com/UynajGI/Musiclib/actions/runs/49098249123) 在同一提交上构建与部署成功。

36.1 在同步四声部前景中，音区转移只改变同一非低音声部的八度，耦合要求该声部往返。唯一性针对从字母和变音恢复带八度音高。36.3 在非空有限可行集上取无环改善关系，权重和两项评分均为有理数。36.4 固定同一跨度、起音、低音与上声部，原号逐音对应上声部。两种头音常值投影交换当且仅当带原号头音相同。保持同一棵带原号前景树，或时间跨度归约遵守节拍偏好且保留音独占最强拍，均足以交换。另对 ālāp 取同一声部的候选音，实奏与听感时长均须为正，旋律终止要求同声部起音严格递增。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 36.1 | [SATB](Syntax/SATB.lean)、[Analysis.Hierarchy](Syntax/Analysis/Hierarchy.lean)、[Continuity](Syntax/Analysis/Continuity.lean)、[FullScore](Syntax/Analysis/FullScore.lean) 与 [Register](Syntax/Analysis/Register.lean) | `SATB.Frame`、`SATB.Foreground`、`SATB.Rewrite`、`SATB.Reduces.sublist`、`SATB.Reduction.retained`、`Hierarchy.Reading.endpoints`、`Hierarchy.Example.bach_outer_voices`、`Continuity.Bach.reduction`、`Continuity.Bach.held_dominant`、`Continuity.Bach.inner_steps`、`Continuity.Bach.inner_evidence`、`Continuity.Bach.inner_events`、`FullScore.checked_layers`、`FullScore.trace_source`、`FullScore.R278.both_descents`、`FullScore.R278.first_pitch_obstruction`、`Register.Contract.retained`、`Register.retained`、`Register.support_order`、`Register.origin`、`Register.structural_support`、`Register.decode_iff`、`Register.fixed`、`Register.transfer_loss`、`Register.Example.two_registers`、`Register.Example.paired`、`Register.Example.interrupted` | <a id="accepted-36-1"></a>[命题](PLAN4-Index.md#item-36-1) |
| 36.3 | [Analysis.Optimal](Syntax/Analysis/Optimal.lean) | `Optimal.feasible_iff`、`Optimal.maximal_exists`、`Optimal.best_iff`、`Optimal.best_nonempty`、`Optimal.lex_iff`、`Optimal.unchanged`、`Optimal.interval`、`Optimal.Example.threshold`、`Optimal.Example.tie` | <a id="accepted-36-3"></a>[命题](PLAN4-Index.md#item-36-3) |
| 36.4 | [IndexedReduction](Syntax/IndexedReduction.lean)、[Analysis.Reduction](Syntax/Analysis/Reduction.lean)、[Continuity](Syntax/Analysis/Continuity.lean)、[Comparison](Syntax/Analysis/Comparison.lean) 与 [Alap](Syntax/Analysis/Alap.lean) | `IndexedReduces.erase_steps`、`GTTM.head_and_children`、`Continuity.Bach.four_layers`、`Comparison.commute_iff`、`Comparison.marked_head`、`Comparison.marked_surface`、`Comparison.projects_iff`、`Comparison.same_tree`、`Comparison.retained_attack`、`Comparison.unique_beat`、`Comparison.singleton`、`Comparison.pair_rigid`、`Comparison.Example.two_attacks`、`Comparison.Example.two_pitches`、`Alap.longest`、`Alap.has_sa`、`Alap.no_sa`、`Alap.final_tone`、`Alap.Example.conflict`、`Alap.Example.melodic` | <a id="accepted-36-4"></a>[命题](PLAN4-Index.md#item-36-4) |

第十五批三项采用源码 [`1344fe6`](https://github.com/UynajGI/Musiclib/commit/1344fe65b3e391c5f1ce21cff5ffd1b6e605233a)，218 整库审计通过，共 4,082 个构建任务、21,367 条声明、277 个模块、1,606 处蓝图引用。负对照、Vuza、25 个模板和两组 API 检查通过。[GitHub Actions 49101209945](https://github.com/UynajGI/Musiclib/actions/runs/49101209945) 在同一提交上构建与部署成功。

37.2 固定目标大七和弦，WJD 独奏 222 的降 E、G、降 C 三中心相隔两步，续一步闭合为库内延伸。37.3 将 Cutting 实测最小值与最大值之间的实数闭区间作为容许范围，旋转判据另取和声、段首重音、歌词边界及段落功能。37.4 按 Adams 的四项节拍技法记录音节，合奏例中每层每周期各选一个标记。周期、相位与起音同乘正整数时，对齐时刻同比放大。重划小节时另验与小节线的相容性。

| 验收项 | 模块 | 主要声明 | 索引 |
| --- | --- | --- | --- |
| 37.2 | [Jazz](Syntax/Jazz.lean)、[Styles.ModernJazz](Syntax/Styles/ModernJazz.lean)、[Changes](Syntax/Styles/Changes.lean)、[Bebop](Syntax/Styles/Bebop.lean) 与 [Landing](Syntax/Styles/Landing.lean) | `Jazz.coltrane_cycle`、`Jazz.bridge_resolution`、`Jazz.direction_matters`、`WJD.melid222`、`Changes.target_inj`、`Changes.period_iff`、`Changes.first_return`、`Changes.applied_leads`、`Changes.leads_iff`、`Changes.borrowed_sixth`、`Changes.play_iff`、`Changes.exists_iff`、`Changes.resolves`、`Changes.follows_iff`、`Changes.preserves`、`Changes.chart`、`Changes.consecutive`、`Bebop.walk_bound`、`Bebop.substitute_iff`、`Bebop.mem_approaches`、`Bebop.solo_iff`、`Bebop.enclosure_iff`、`Bebop.narrow`、`Bebop.guide_iff`、`Bebop.guide_substitute`、`Bebop.mem_walks`、`Bebop.walk_extreme`、`Landing.enclosure`、`Landing.unreachable` | <a id="accepted-37-2"></a>[命题](PLAN4-Index.md#item-37-2) |
| 37.3 | [Styles.Blues](Syntax/Styles/Blues.lean)、[Inflections](Syntax/Styles/Inflections.lean)、[Pop](Syntax/Styles/Pop.lean)、[Arrangements](Syntax/Styles/Arrangements.lean) 与 [Rotation](Syntax/Styles/Rotation.lean) | `Blues.quick_turn`、`Blues.chorus_form`、`Blues.translated`、`Blues.octaves`、`Blues.grid_iff`、`Blues.measured_grid`、`Blues.symmetric_iff`、`Blues.inflection_iff`、`Blues.asymmetric`、`Blues.answer_iff`、`Blues.recover_shape`、`Blues.bass_unique`、`Blues.fixed_bass`、`Pop.hook_returns`、`Pop.complete_bars`、`Rotation.paired`、`Rotation.displacement`、`Rotation.anchor`、`Rotation.heard_iff`、`Rotation.labelled_iff`、`Rotation.Example.three_roles`、`Rotation.Example.ambiguous`、`Rotation.Example.information_loss` | <a id="accepted-37-3"></a>[命题](PLAN4-Index.md#item-37-3) |
| 37.4 | [Styles.Flow](Syntax/Styles/Flow.lean)、[Rock](Syntax/Styles/Rock.lean)、[Arrangements](Syntax/Styles/Arrangements.lean)、[Meter.LayerFamily](Math/Meter/LayerFamily.lean) 与 [Polymeter](Syntax/Styles/Polymeter.lean) | `Flow.mem_rhymes`、`Flow.phase_zero`、`Flow.crossing_iff`、`Flow.phase_scale`、`Flow.number_scale`、`Flow.selected`、`Flow.positions_scale`、`Flow.count_scale`、`Flow.cross_scale`、`Flow.carries_scale`、`Flow.accompaniment`、`Flow.Example.rebar`、`Rock.different_groupings`、`Rock.common_boundary`、`Meter.joint_iff`、`Meter.joint_solutions`、`Polymeter.period`、`Polymeter.returns`、`Polymeter.bar_iff`、`Polymeter.hit_scale`、`Polymeter.joint_scale`、`Polymeter.all_scaled`、`Polymeter.period_scale`、`Polymeter.Example.ensemble`、`Polymeter.Example.alignment` | <a id="accepted-37-4"></a>[命题](PLAN4-Index.md#item-37-4) |

### 第十六至第二十批

第十六批七项采用源码 [`bd99878`](https://github.com/UynajGI/Musiclib/commit/bd998783d1d0f0aa983be7565e76111f96165c48)。218 整库构建完成 4,119 个任务，公理审计通过 293 个模块、22,390 条声明，蓝图核对 1,718 处引用。负对照检出 `hiddenDependency` 间接依赖 `foreignAssumption`，另有 25 个模板声明通过审计。[GitHub Actions 49107710946](https://github.com/UynajGI/Musiclib/actions/runs/49107710946) 在同一提交上构建与部署成功。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 25.3 | [Greek](Math/Global/Greek.lean)、[Chant](Syntax/Global/Chant.lean) | `Greek.span`、`Greek.divisions` 给出四音列的复合跨度与三种内部分割。`Chant.both`、`Chant.basic_iff` 刻画共用终止音时两格并存的条件。未指定吟诵音时基础表的共同音域为 [0,4]。圣咏采用[来源表](PLAN4-Sources.md)列出的现代研究，Guido 原文另待核。 | <a id="accepted-25-3"></a>[命题](PLAN4-Index.md#item-25-3) |
| 25.4 | [Solmization](Syntax/Global/Solmization.lean)、[Mensural](Syntax/Global/Mensural.lean) | `Solmization.mem_paths` 刻画三个六声音阶中的全部合法路径。降 B 与还原 B 无法同音转唱。`Mensural.total`、`Mensural.replace`、`Mensural.division_dot` 处理四层时值替换和分割点导致的两种解释。 | <a id="accepted-25-4"></a>[命题](PLAN4-Index.md#item-25-4) |
| 27.2 | [Spanning](Math/Transformational/Spanning.lean)、[Nets](Math/Transformational/Nets.lean) | `KNet.Labels.soundings`、`KNet.Labels.weak_iff` 将弱连通图的赋音与基本回路的公共不动点一一对应。`KNet.Labels.Example.parallel_loops` 的两解为 0、6，改变平行边标签可使图无解。 | <a id="accepted-27-2"></a>[命题](PLAN4-Index.md#item-27-2) |
| 27.3 | [CommonTones](Math/NeoRiemannian/CommonTones.lean)、[Reflection](Syntax/Harmony/Reflection.lean) | `Triad.transitive_iff`、`Triad.plr_common`、`Triad.reflections` 处理大小三和弦作用、共同音与反射复合。`Reflection.roots`、`Reflection.subdominant`、`Reflection.plagal` 检验大调 V–I 反射后的小调 iv–i。 | <a id="accepted-27-3"></a>[命题](PLAN4-Index.md#item-27-3) |
| 27.4 | [Lattice](Math/NeoRiemannian/Lattice.lean)、[Distance](Math/NeoRiemannian/Distance.lean)、[Invariants](Math/NeoRiemannian/Invariants.lean) | `Tonnetz.lattice_kernel`、`Tonnetz.latticeQuotient`、`Tonnetz.shortest_path` 给出格投影及最短翻面词。`Invariants.dimension` 按轨道计维，给三和弦加独立固定标记可将维数从 1 增至 2。 | <a id="accepted-27-4"></a>[命题](PLAN4-Index.md#item-27-4) |
| 28.1 | [Shapes](Math/Geometry/Shapes.lean)、[OrbitDistance](Math/Geometry/OrbitDistance.lean)、[Symmetries](Math/Geometry/Symmetries.lean) | `Shapes.stages`、`Shapes.separation_zero`、`Shapes.fixing_iff` 分步取商并刻画零距与稳定子。三全音交换声部后再移调六半音可复原。 | <a id="accepted-28-1"></a>[命题](PLAN4-Index.md#item-28-1) |
| 28.4 | [Paths](Math/Geometry/Paths.lean)、[Pinned](Math/Geometry/Pinned.lean)、[Entries](Math/Geometry/Entries.lean) | `Paths.optimal_iff`、`Paths.memoryless`、`Paths.pinned_iff` 刻画逐段最优配对的拼接。双音例固定首末标号后最小代价由 5 增至 7。`Entries.minimizer`、`Entries.agrees` 处理带独立进入费和退出费的部分匹配。 | <a id="accepted-28-4"></a>[命题](PLAN4-Index.md#item-28-4) |

第十七批十一项采用源码 [`aa8dc73`](https://github.com/UynajGI/Musiclib/commit/aa8dc7324c3444919f225be120fe5f4886d4bd8a)。218 增量构建完成 3,493 个任务，整库构建完成 4,289 个任务，公理审计通过 318 个模块、24,023 条声明。负对照检出间接依赖的禁用公理，Vuza 公共接口检查通过，蓝图渲染并核对 2,069 处声明引用。[GitHub Actions 49131615313](https://github.com/UynajGI/Musiclib/actions/runs/49131615313) 在同一提交上构建成功，部署步骤跳过。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 30.2 | [Subdivision](Math/Meter/Subdivision.lean)、[Grouping](Math/Meter/Grouping.lean) | `least` 求有限有理时值表的最小正整数格数。`greatest` 求最大公共步长，要求表中有正值。`same_grid`、`fills`、`anacrusis`、`boundary`、`six_eighths`、`uneven` 检验不同分组、连音、弱起与边界归属。 | <a id="accepted-30-2"></a>[命题](PLAN4-Index.md#item-30-2) |
| 30.3 | [Syncopation](Math/Meter/Syncopation.lean)、[Dissonance](Math/Meter/Dissonance.lean) | `weight_scale`、`held_scale`、`silent_scale`、`gains_scale`、`grouping_scale`、`displacement_scale` 给同比细分不变量。`tied`、`rests` 对照延音、重奏和休止。 | <a id="accepted-30-3"></a>[命题](PLAN4-Index.md#item-30-3) |
| 38.2 | [Serialism](Math/Transformational/Serialism.lean)、[Rows](Math/Modern/Rows.lean) | `rowAction`、`blockAction`、`reblock_forms`、`rotationAction` 描述行变换。`marginal_iff`、`crossed` 区分边缘计数和联合配对。`first_sync`、`interlock` 给两层错位首次同步于第 24 轮的实例。 | <a id="accepted-38-2"></a>[命题](PLAN4-Index.md#item-38-2) |
| 38.3 | [Spectralism](Math/Acoustics/Spectralism.lean)、[Spectral](Math/Modern/Spectral.lean) | `partial_error`、`merge`、`pitch_strict_iff` 给误差与量化判据。`alias_iff`、`in_band`、`fm_sampling` 区分 110 与 330 Hz 边带在 8,000 Hz 和 220 Hz 采样下的可辨性。 | <a id="accepted-38-3"></a>[命题](PLAN4-Index.md#item-38-3) |
| 38.4 | [Chance](Math/Modern/Chance.lean) | `rule_iff`、`termination`、`total_probability`、`bounded`、`unbounded` 区分正权可达、几乎必然终止及有界步数。`independent`、`correlated`、`duplicate_count` 比较独立等方差双层与复制同一声部的两倍、四倍方差。 | <a id="accepted-38-4"></a>[命题](PLAN4-Index.md#item-38-4) |
| 38.5 | [Tape](Math/Modern/Tape.lean) | `commute_iff`、`stretch_fir`、`causal_fir`、`linear`、`stable` 给整数时轴上的交换、因果性与反馈稳定条件。`old_delay_fails`、`signal_nonlinear` 给保留原延迟和信号依赖增益的反例。 | <a id="accepted-38-5"></a>[命题](PLAN4-Index.md#item-38-5) |
| 39.4 | [Lu](Math/Global/Lu.lean) | `counts`、`orbit_iff`、`representatives` 将 60、84 个带名位置按宫位平移分为 5、7 轨。`anchored`、`name_ambiguity` 区分绝对参照与律差。`distinguish`、`shared_evidence` 检查两类转调读法的可辨性。 | <a id="accepted-39-4"></a>[命题](PLAN4-Index.md#item-39-4) |
| 42.2 | [Raga](Syntax/Global/Raga.lean)、[Grama](Syntax/Global/Grama.lean) | `check_iff` 要求枚举覆盖状态空间。`run_iff` 对任意具体初态按输入归纳。`turn` 检查禁行与停驻，`forget_iff`、`direction_loss` 证明忘向后会合并对 7→13 许可相反的两表。 | <a id="accepted-42-2"></a>[命题](PLAN4-Index.md#item-42-2) |
| 44.3 | [Clave](Syntax/Traditions/Clave.lean)、[Accompaniment](Syntax/Traditions/Accompaniment.lean)、[Ensembles](Syntax/Traditions/Ensembles.lean) | `fixed_origin`、`latin` 给 son、rumba、samba、bossa nova 和探戈所选谱型的稳定子及 16、16、8、16、4 个旋转位置。`same_gaps` 给同间隔多重集的不同循环词。`playable`、`pipes_example` 检验排箫两种起手和音域限制。 | <a id="accepted-44-3"></a>[命题](PLAN4-Index.md#item-44-3) |
| 51.1 | [Observation](Math/Observation.lean)、[Recovery](Syntax/Bridges/Recovery.lean) | `unique_factor_iff` 以纤维常值刻画像上唯一分解。`enharmonic_loss`、`cadence`、`sets`、`intention`、`spectrum` 对照观察保留的属性及同一观察下的不同取值。 | <a id="accepted-51-1"></a>[命题](PLAN4-Index.md#item-51-1) |
| 51.2 | [Cycles](Syntax/Bridges/Cycles.lean) | `translate`、`stabilizer`、`differences`、`spectrum` 给循环群同构下的变换律。`pairs`、`comma` 比较一般同态的重数投影与支集投影，十二等分例中的零差计数分别为 5 和 2。 | <a id="accepted-51-2"></a>[命题](PLAN4-Index.md#item-51-2) |

第十八批四项沿用 [`aa8dc73`](https://github.com/UynajGI/Musiclib/commit/aa8dc7324c3444919f225be120fe5f4886d4bd8a) 的东亚模块和蓝图。218 整库 4,289 个任务通过，公理审计覆盖 318 个模块、24,023 条声明，蓝图渲染后核对 2,069 处声明引用，负对照与公共接口检查通过。[GitHub Actions 49131615313](https://github.com/UynajGI/Musiclib/actions/runs/49131615313) 同一提交构建成功，部署跳过。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 40.1 | [Gongche](Syntax/EastAsia/Gongche.lean)、[Practice](Syntax/EastAsia/Practice.lean) | `table_shift`、`unique_shift`、`empty_shift` 刻画逐字恒差和移调量唯一性。`shared_shift`、`uniform_iff` 给同定「上」时全乙下移十二、无乙原位的判据。`candidate_iff`、`variants`、`independent`、`inconsistent_loan` 区分逐位选读与同字一致性。 | <a id="accepted-40-1"></a>[命题](PLAN4-Index.md#item-40-1) |
| 40.2 | [Qin](Syntax/EastAsia/Qin.lean)、[Practice](Syntax/EastAsia/Practice.lean) | `mirror_harmonic`、`pressed` 比较同弦镜像泛音与按音，后者仅七徽同高。`unison_iff`、`fingerings_iff`、`possible_iff` 按候选指法和相邻约束判定路径。`two_positions`、`disconnected` 给同音异位及按滑不可接散音的例子。 | <a id="accepted-40-2"></a>[命题](PLAN4-Index.md#item-40-2) |
| 40.4 | [Melody](Syntax/EastAsia/Melody.lean)、[Editions](Syntax/EastAsia/Editions.lean)、[Practice](Syntax/EastAsia/Practice.lean) | `phrase`、`unmarked`、`unique_iff` 区分逐组归约、固定两音一组和允许单音成组。`optional_pair` 给南音上倚音去标记后的歧义。`displaced` 给丝竹支声同骨干、同总长而本音起点不同的例子。 | <a id="accepted-40-4"></a>[命题](PLAN4-Index.md#item-40-4) |
| 41.1 | [Gagaku](Syntax/EastAsia/Gagaku.lean)、[Versions](Syntax/EastAsia/Versions.lean)、[Editions](Syntax/EastAsia/Editions.lean) | `repeat_transfer`、`per_visit`、`silent_visit` 在保留段界时只要求实际访问的非空段位移一致。`edition_unique`、`transfer_phrases` 检验《越天乐》一至三遍的唯一目标与仅合调的反例。 | <a id="accepted-41-1"></a>[命题](PLAN4-Index.md#item-41-1) |

第十九批六项采用 [`bb59233`](https://github.com/UynajGI/Musiclib/commit/bb592337c1b93da07beed7bb76354d31e9b305f9)。218 的增量构建完成 3,140 个任务，整库构建完成 4,303 个任务，公理审计覆盖 330 个模块、25,437 条声明。负对照检出 `foreignAssumption`，Vuza 公共接口检查通过，蓝图渲染并核对 2,333 处声明引用。[GitHub Actions 49147781724](https://github.com/UynajGI/Musiclib/actions/runs/49147781724) 在同一提交构建成功，跳过部署。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 42.1 | [Grama](Syntax/Global/Grama.lean) | `grama_counts`、`pa_change` 分列两种起点、Pa 移位及现代非等距比值。`index_order`、`intervals` 区分保序与保持所有区间比。`glide_endpoints`、`pa_slide` 给正连续滑音。 | <a id="accepted-42-1"></a>[命题](PLAN4-Index.md#item-42-1) |
| 42.3 | [Carnatic](Math/Global/Carnatic.lean) | `exhaustive`、`distinct`、`count`、`fibers` 比较 72 母表、16 音名及 12 位置。`mothers_iff`、`missing_ma` 判定给定两向音列可取的母表。`skeleton`、`adorn_iff`、`interior` 比较采样与连续轨迹。 | <a id="accepted-42-3"></a>[命题](PLAN4-Index.md#item-42-3) |
| 42.4 | [Indian](Math/Global/Indian.lean)、[Carnatic](Math/Global/Carnatic.lean) | `repeated_return`、`fixed_gap_mod` 给正句长存在与整除的等价。`not_every_gap`、`tihai_examples` 对照两种末击。南印度 `Grouping.lands_iff`、`Grouping.reaches` 另给指定击偏移；`offset_example` 比较 28 与 29。 | <a id="accepted-42-4"></a>[命题](PLAN4-Index.md#item-42-4) |
| 43.1 | [Sayr](Syntax/Global/Sayr.lean)、[RoutesWest](Syntax/Traditions/RoutesWest.lean) | `pivot_notes`、`pivot_limits` 区分共音、许可边与终点。`preserves`、`transport`、`ratio_exact` 分别判定单向与双向换标。`fifth_paths`、`false_pivot` 比较两格制与有理比。 | <a id="accepted-43-1"></a>[命题](PLAN4-Index.md#item-43-1) |
| 43.2 | [Turkish](Syntax/Traditions/Turkish.lean)、[RoutesWest](Syntax/Traditions/RoutesWest.lean) | `opening_separation`、`mapped_opening` 给同主音两表的 17 障碍。`collision`、`common_path`、`keep_usul` 区分音集归属、分支严格保序与伴奏时值。 | <a id="accepted-43-2"></a>[命题](PLAN4-Index.md#item-43-2) |
| 43.3 | [Persian](Syntax/Traditions/Persian.lean)、[RoutesWest](Syntax/Traditions/RoutesWest.lean) | `path_shift`、`different_centres`、`forud_shift` 比较同移、停驻和收束。`discriminate` 在前段合规时归结为末段差异。`order_matters` 给同音集同末音而走向不同的例子。 | <a id="accepted-43-3"></a>[命题](PLAN4-Index.md#item-43-3) |

第二十批四项复核 [`bb59233`](https://github.com/UynajGI/Musiclib/commit/bb592337c1b93da07beed7bb76354d31e9b305f9) 的公共导入、声明和谱例。沿用第十九批同一提交的 218 整库、公理、负对照、Vuza、蓝图检查和 [GitHub Actions 49147781724](https://github.com/UynajGI/Musiclib/actions/runs/49147781724) 成功记录。版本与假设分别见[东亚](Syntax/EastAsia/Sources.md)及[跨理论](Syntax/Bridges/Sources.md)的来源说明。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 41.2 | [Versions](Syntax/EastAsia/Versions.lean) | `Shakuhachi.different` 对任意同孔序列比较管基音、音区和音分修饰，`compensation` 给八度抵消。`Shamisen.retuned` 判定二上调与本调的第二弦补偿，`nucleus_iff`、`nucleus` 对任意两核音给出都节归属分歧的判据和同判、异判例。 | <a id="accepted-41-2"></a>[命题](PLAN4-Index.md#item-41-2) |
| 41.4 | [Editions](Syntax/EastAsia/Editions.lean)、[Versions](Syntax/EastAsia/Versions.lean) | 崔玉三流七段、八段按 `origins_iff`、`origins_expand`、`compare_outlines` 核对原段号。`Setting.converted`、`timing` 保持音级换调往返和长短周期。`Program.equal_sound_iff` 逐音比较两套独立方案及越界，`split_trace` 证明同一方案去段号后相等、保留段号时有别。 | <a id="accepted-41-4"></a>[命题](PLAN4-Index.md#item-41-4) |
| 51.3 | [Motion](Syntax/Bridges/Motion.lean) | `compatible_iff`、`permitted_path_iff`、`restricted_iff` 对两列单位时值四声部共用一个置换，联合检查逐声部平移、最大位移最短、外声部对位和前三部主功能。`parallel_forbidden`、`inner_resolution`、`tonic_centers` 分别给平行五度、七音解决和中心位置分歧。 | <a id="accepted-51-3"></a>[命题](PLAN4-Index.md#item-51-3) |
| 51.4 | [Time](Syntax/Bridges/Time.lean) | `marked_commute`、`origin_commute` 比较任意比例分点、反复和非降时间映射。`record_recovery` 要求同一演奏时点上原标签相同，`weight_scale` 保持强拍阈值。`nonlinear` 给中点反例，`xipi_cycles`、`tihai_marked`、`alternating_marked` 检查西皮、十六拍三叠句和互锁。 | <a id="accepted-51-4"></a>[命题](PLAN4-Index.md#item-51-4) |

### 第二十一至第二十四批

第二十一批七项采用 [`7072acd`](https://github.com/UynajGI/Musiclib/commit/7072acd9cc4a2fa827f600528f478817c29993b2)。218 增量 3,173 项、整库 4,304 项，公理审计 331 个模块、25,866 条声明，负对照检出 `foreignAssumption`，Vuza、蓝图渲染和 2,476 处引用检查通过。[GitHub Actions 49151948937](https://github.com/UynajGI/Musiclib/actions/runs/49151948937) 同一提交成功。各项来源、定义与蓝图见[逐号索引](PLAN4-Index.md)。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 31.2 | [Transform](Syntax/Phrase/Transform.lean)、[Stabilizer](Syntax/Phrase/Stabilizer.lean)、[Edit](Syntax/Phrase/Edit.lean)、[Correspondence](Syntax/Phrase/Correspondence.lean) | `composition`、`source_follow`、`fixes_iff` 与三种编辑的位置对应。`allMatches_iff` 对给定变换和任意预算判定全部窗口与轨迹；逐音正时值且预算小于源长时 `search_iff` 还穷尽变换。`repeated`、`backward_edit` 检查重复音与逆行，`unbounded_rates` 给允许全删时任意倍率的空窗匹配。 | <a id="accepted-31-2"></a>[命题](PLAN4-Index.md#item-31-2) |
| 44.5 | [Oral](Syntax/Traditions/Oral.lean) | 缅甸 Yodaya 的 `yodaya` 对照四格、八格移位；库克群岛的 `tuki`、`hidden` 判定新增喉音层能否从合并击点辨出；Warlpiri 的 `added_edges`、`feet` 比较短语与音步；北美 powwow 的 `honor`、`extra_mark` 检验重音是否恰标出轮界。格长、标记及合成例依[四组来源](Syntax/Traditions/Sources.md)分列。 | <a id="accepted-44-5"></a>[命题](PLAN4-Index.md#item-44-5) |
| 48.4 | [Ensemble](Math/Cognition/Ensemble.lean)、[FibreWeights](Math/Expectation/FibreWeights.lean) | `free_energy_minimum`、`minimum_iff` 对有限非空允许集和合法支集给唯一极小解。`zero_temperature` 在全体最低代价解上均分，`projection_iff`、`cooling_projection` 分别比较纤维权重和最优树数占比；`unequal_readings`、`melody_reversal` 给等代价和不同代价例。 | <a id="accepted-48-4"></a>[命题](PLAN4-Index.md#item-48-4) |
| 48.5 | [Prediction](Math/Expectation/Prediction.lean)、[ContextKeys](Math/Expectation/ContextKeys.lean)、[Derivations](Math/Expectation/Derivations.lean) | `markov`、`longest`、`key_predict` 给有界后缀回退和预测分布；`bounds`、`upper_iff`、`independent_given` 给混合界、取等和给定全部视角记录的条件独立。`sum_paths`、`normalized_iff` 按首次终止求和，归一恰需存活质量趋零。`musical_rules` 给单树众数投影后失去最优的旋律。 | <a id="accepted-48-5"></a>[命题](PLAN4-Index.md#item-48-5) |
| 50.2 | [Interpretation](Syntax/Styles/Interpretation.lean) | `cues_mono`、`permission_mono`、`exclusion_anti` 及 `Examples.contrast` 比较固定位置与惯例的解释集。`compatible_iff` 给评价端点属于许可集和各终点链长有界的判据，`plural`、`tied`、`conflicting` 分别检验多解、并列和冲突。 | <a id="accepted-50-2"></a>[命题](PLAN4-Index.md#item-50-2) |
| 50.3 | [Media](Syntax/Styles/Media.lean)、[MediaTime](Syntax/Styles/MediaTime.lean) | `weak_order_iff`、`loss_iff`、`frame_loss_iff`、`collision_iff` 区分时间变换、帧量化和截断。`sequence_collision_iff` 对非降列逐帧比较窗内重数；`unordered_frames` 给乱序反例，`screening`、`independent` 分离主题与叙事回归。 | <a id="accepted-50-3"></a>[命题](PLAN4-Index.md#item-50-3) |
| 50.4 | [Gesture](Syntax/Styles/Gesture.lean) | `joined_iff`、`reverse_retimed`、`reverse_same_clock_iff` 比较端点、镜像时钟和单射路径，`sync_iff` 对非空合奏给两两容差判据。`recoverable_iff`、`rhythm_iff`、`duet_sync`、`absolute_lost` 对照三种通道的相对时距和绝对起音。 | <a id="accepted-50-4"></a>[命题](PLAN4-Index.md#item-50-4) |

第二十二批八项采用 [`799e101`](https://github.com/UynajGI/Musiclib/commit/799e1018f28feeb9ab624e39dea3b186702fa0ef)。218 增量 3,472 项、整库 4,309 项，公理审计 336 个模块、26,367 条声明，负对照检出 `foreignAssumption`，Vuza、蓝图渲染和 2,550 处引用检查通过。[GitHub Actions 49154716519](https://github.com/UynajGI/Musiclib/actions/runs/49154716519) 同一提交成功。文献版本与库内条件见[来源表](PLAN4-Sources.md)。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 40.3 | [Opera](Syntax/EastAsia/Opera.lean)、[Editions](Syntax/EastAsia/Editions.lean)、[Practice](Syntax/EastAsia/Practice.lean)、[Transmission](Syntax/EastAsia/Transmission.lean) | `verified_iff`、`robe_grouping` 检验昆曲联套与配字。`phase`、`bars`、`turn_expand` 对正整数扩拍双向保持相位、句界、落板和转板间隔。`xipi_gap`、`caHua_displaced` 比较西皮常格与错位。`strip_embellish`、`cut_restore` 及两个丢失例比较带标记加花和前缀减字。 | <a id="accepted-40-3"></a>[命题](PLAN4-Index.md#item-40-3) |
| 40.5 | [Practice](Syntax/EastAsia/Practice.lean)、[Transmission](Syntax/EastAsia/Transmission.lean) | 从江高低声部、众低独高和持续低部的[依据](Syntax/EastAsia/Sources.md)分列。`feasible`、`together_iff`、`relay_feasible` 区分三起点、指定共同时间线和时间线存在性；`held_then_changed`、`separate_pairs` 比较持续与换音、相邻可行与整体冲突。逐窗覆盖和无缝衔接为库内条件。 | <a id="accepted-40-5"></a>[命题](PLAN4-Index.md#item-40-5) |
| 41.3 | [Gugak](Syntax/EastAsia/Gugak.lean)、[Transmission](Syntax/EastAsia/Transmission.lean)、[Versions](Syntax/EastAsia/Versions.lean) | 据 Yi 对《乐学轨范》玄琴谱的分析分列弦、品、音名与调式。`readDegree_iff` 对任意按音表逆查，`tuning_ambiguity` 比较同宫异定弦。`merge_cell` 给正有理细分合并后恰保留的起音；`split_beat`、`order_iff`、`layout_erased` 给格内失点与忘序例。 | <a id="accepted-41-3"></a>[命题](PLAN4-Index.md#item-41-3) |
| 48.1 | [TPS](Math/Cognition/TPS.lean)、[ModeLayers](Math/Cognition/ModeLayers.lean) | `delta_shift`、`attraction_shift`、`tension_shift` 给五度坐标与音级联动平移。`gap_triangle`、`gap_symm`、`mixed_zero_iff`、`separates_modes_iff` 对大调、自然小调和和声小调给伪度量与度量的分界；`omitted_scale` 检验隐藏七音层。 | <a id="accepted-48-1"></a>[命题](PLAN4-Index.md#item-48-1) |
| 48.2 | [Implication](Math/Expectation/Implication.lean)、[Rescaling](Math/Expectation/Rescaling.lean) | `profile_neg`、`profile_ratio` 逐项比较同时反号与倍率改变，前后均取整数半音。`ratio_three_halves` 检查非整数倍率。`preferences` 给非空有限候选的最优与并列条件，`FourNotes.local_failure` 给单切点邻域的反例。 | <a id="accepted-48-2"></a>[命题](PLAN4-Index.md#item-48-2) |
| 48.3 | [InfoTheory](Math/Cognition/InfoTheory.lean)、[Processing](Math/Cognition/Processing.lean)、[Conditioning](Math/Cognition/Conditioning.lean)、[Inference](Math/Expectation/Inference.lean) | `entropy_max_iff`、`conditional_chain`、`mutual_nonneg`、`mutual_processing_eq` 给熵界等号、三观察链式法则和信息处理条件。`surprise_top_iff`、`kl_top_iff`、`kl_processing_iff` 分辨零概率与支集遗漏。`listening_information` 比较音程、删音区和合并时值。 | <a id="accepted-48-3"></a>[命题](PLAN4-Index.md#item-48-3) |
| 48.6 | [Xenakis](Math/Expectation/Xenakis.lean)、[MarkedClock](Math/Expectation/MarkedClock.lean)、[Integration](Math/Expectation/Integration.lean) | `enumerate`、`expectations` 取本窗起音、独立同分布时长，窗尾存活积分乘强度为 m，三期望为 λT、m、m²/2。`superpose` 要求同窗两声部独立、互不相交窗之间的计数对独立。`texture`、`boundary`、`copy_event`、`fixed_total` 给离散谱例、零边界与两种依赖。 | <a id="accepted-48-6"></a>[命题](PLAN4-Index.md#item-48-6) |
| 51.5 | [Projection](Math/Cognition/Projection.lean)、[Inference](Math/Expectation/Inference.lean)、[SharedScore](Syntax/Bridges/SharedScore.lean) | `project` 在有限像上给总质量、条件熵损失与无损条件。`mode_iff`、`mode_image_iff` 允许并列，`common_fibres`、`same_statistics` 比较七种观察。`reversal` 中质量 4/12 与 3/12 的两种解释合并后超过 5/12。 | <a id="accepted-51-5"></a>[命题](PLAN4-Index.md#item-51-5) |

第二十三批六项采用 [`528affc`](https://github.com/UynajGI/Musiclib/commit/528affc3e39f9ae5ec45e300a05973d9c86bffaa)。218 增量 2,646 项、整库 4,312 项，公理审计 339 个模块、26,802 条声明。去除验证脚本读取 CI 文件时的回车符后，在同一目录续验，负对照检出 `foreignAssumption`，Vuza、蓝图渲染和 2,636 处引用通过。[GitHub Actions 49158228345](https://github.com/UynajGI/Musiclib/actions/runs/49158228345) 同一提交成功。各版本分别见[合奏来源](Syntax/Traditions/Sources.md)与[形式语义来源](Math/Topos/Sources.md)。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 44.1 | [Gamelan](Math/Global/Gamelan.lean)、[Ensembles](Syntax/Traditions/Ensembles.lean)、[JavaCycle](Syntax/Traditions/JavaCycle.lean) | `complementary_iff`、`splits_iff`、`split_count` 给发声格唯一与 s 个休止格的 2^s 种掩码。`instrument`、`indistinguishable` 分离调律与 pathet，lima 与 nem 共用键位。`skeleton`、`kenong_origin`、`extra` 证明正整数细分后段界可还原，新增格可在骨干层之外。 | <a id="accepted-44-1"></a>[命题](PLAN4-Index.md#item-44-1) |
| 44.2 | [WestAfrica](Syntax/Traditions/WestAfrica.lean)、[Ensembles](Syntax/Traditions/Ensembles.lean)、[VoiceCycles](Syntax/Traditions/VoiceCycles.lean) | `Timeline.coincidence` 判三层同击。`Response.unique` 要求许可移位族中逐声部之差属领句稳定子的两向量必相同，`attack`、`ambiguous` 检验来源与歧义。`Aka.labels`、`Bagana.distinction`、`strings`、`Shumba.recover` 比较交换、同音弦与加声部后相位恢复。未录入的 kiñit 音表外给。 | <a id="accepted-44-2"></a>[命题](PLAN4-Index.md#item-44-2) |
| 49.2 | [ModuleAddress](Math/Topos/ModuleAddress.lean)、[EmptyAddress](Math/Topos/EmptyAddress.lean) | `same_points_distinct_scalars`、`named_pull_yoneda` 比较点函数与具名变址。`Indexed.fromEmpty`、`no_incoming`、`scalar_comp`、`named_pull` 按环区分空地址并确定箭头和复合，`distinct`、`zeroEquiv`、`enharmonic` 比较两个投影、零模取点和异名同音。 | <a id="accepted-49-2"></a>[命题](PLAN4-Index.md#item-49-2) |
| 49.3 | [Diagram](Math/Topos/Diagram.lean)、[Forms](Math/Topos/Forms.lean) | `Body.frame`、`identifier_iff`、`singleIso`、`Entry.recover` 比较五类框架与后记的单点图改名。`Program.existsUnique`、`independent`、`revise_resolves` 对有限无环依赖及全定义构造给解释与排序无关性。`PitchExample.swapped`、`self_reference`、`missing_coordinate` 检验顺序、自环和缺项。时间窗四构造另列。 | <a id="accepted-49-3"></a>[命题](PLAN4-Index.md#item-49-3) |
| 49.5 | [Recursion](Math/Topos/Recursion.lean) | `Program.wellFounded_unique`、`Named.wellFounded_unique` 处理良基方程。`initialAlgebra`、`terminalCoalgebra`、`initialIso`、`terminalIso` 取相应链的余极限或极限及函子保持条件，`Named.initial`、`Named.terminal` 逐名组装。`Sequence.terminal`、`Duet.period` 给预层族流和两声部例，`no_solution`、`multiple_solutions` 给两种自指。 | <a id="accepted-49-5"></a>[命题](PLAN4-Index.md#item-49-5) |
| 49.6 | [Descent](Math/Topos/Descent.lean) | `Transition.cocycle_iff`、`localEquiv`、`global_iff` 给三重交与重叠读数判据。`realize` 在覆盖和公共坐标下回到原层，`exact_names`、`distinct_names`、`unique_class` 区分三种名称条件。`ThreeBeatExample.corrected` 与 `wrong_key` 比较三拍作品校正前后的可粘合性。 | <a id="accepted-49-6"></a>[命题](PLAN4-Index.md#item-49-6) |

第二十四批两项采用 [`cb44bc4`](https://github.com/UynajGI/Musiclib/commit/cb44bc4c02c298fdaf4e8bba989ef8af2149fa7b)。218 增量 2,427 项、整库 4,325 项，公理审计 352 个模块、28,107 条声明，负对照检出 `foreignAssumption`，Vuza、蓝图渲染和 2,878 处引用通过。[GitHub Actions 49167659422](https://github.com/UynajGI/Musiclib/actions/runs/49167659422) 同一提交成功。原文及版本见[中国律学分册](PLAN4-Chapters39-44.md)与[朱载堉数表](PLAN4-Zhu.md)。

| 验收项 | 模块 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 39.2 | [Chinese](Math/Global/Chinese.lean)、[Lu](Math/Global/Lu.lean)、[ZhuMeasure](Math/Global/ZhuMeasure.lean)、[ZhuCents](Math/Global/ZhuCents.lean) | `jingfang_octaves`、`twelve_step`、`fifths_open`、`root_octave` 比较十二律、六十律相生与等比十二步。`successive_roots`、`zhu25_digits`、`historical_gap` 区分精确根式和原书截位。`exact_floor`、`total_error` 给逐次截位误差。`zhu_cents` 在精度单位数、步数、初始和截位后管长均为正时给出音分界。`collapsed` 检验长度归零的边界。 | <a id="accepted-39-2"></a>[命题](PLAN4-Index.md#item-39-2) |
| 39.3 | [Lu](Math/Global/Lu.lean)、[Zheng](Math/Global/Zheng.lean) | `change_mode`、`shift_roles`、`orbit_iff` 刻画同宫换调、移调和旋宫。`Repertory.different_tonic` 比较五声、清乐、雅乐、燕乐四表。依 Wang 等（2022）的五正音限制，`valid_iff`、`valid_count`、`same_set_other_tonic` 给每表 60 个位置及同集异主音的充要条件。`common_example` 对照雅乐与燕乐，`run_excluded` 排除以闰作主音。 | <a id="accepted-39-3"></a>[命题](PLAN4-Index.md#item-39-3) |

### 第二十五批与文献验收

第二十五批七项采用正式源码与蓝图 [`0a37669`](https://github.com/UynajGI/Musiclib/commit/0a37669a2435375c8aee29b89a1aa3cbad9a38e7)。218 增量构建 2,438 项、整库构建 4,335 项，公理审计通过 362 个模块、28,797 条声明。负对照检出 `hiddenDependency` 对 `foreignAssumption` 的间接依赖。Vuza 最小阶 72 的公理核对、蓝图渲染和 3,099 处声明引用检查通过。[GitHub Actions 49175904097](https://github.com/UynajGI/Musiclib/actions/runs/49175904097) 在同一提交完成，构建成功，部署跳过。

来源清单初次冻结于 `42f5244`，截至 [`105ac39`](https://github.com/UynajGI/Musiclib/commit/105ac39d9948316f6af95fc4732a73e91a92276f) 的后续校订仅涉及 Markdown。第 52 阶段验收本版选用章节和规则的登记工作，表中所引声明是核对对象。未获原页、仅有摘要、版次或年代未明的资料按各册所记范围使用。

| 验收项 | 模块与依据 | 主要声明与适用范围 | 索引 |
| --- | --- | --- | --- |
| 36.2 | [四类规则编号](PLAN4-GTTM.md#四类规则的编号与条件)、[GroupIntervals](Syntax/Analysis/GroupIntervals.lean)、[Projectivity](Syntax/Analysis/Projectivity.lean)、[RuleCriteria](Syntax/Analysis/RuleCriteria.lean)、[RegionCandidates](Syntax/Analysis/RegionCandidates.lean) | `four_layers_iff`、`joint_stability` 区分四层良构与联合偏好。`projective_of_ordered`、`projective_of_weak` 证明严格递增、非降起音均满足严格内点投射性。逐次出现需不同序号时可按叶序编号，`numbered_projective`、`tied_order` 对照同刻四音与交换中间编号的失败例。`checkTree_iff` 检查全部并列最高内点。特殊归约许可与部分结构角色外给，编号及读法依所列转引版本。 | <a id="accepted-36-2"></a>[命题](PLAN4-Index.md#item-36-2) |
| 43.4 | [RoutesWest](Syntax/Traditions/RoutesWest.lean)、[MuqamTransfer](Syntax/Traditions/MuqamTransfer.lean)、[Dastan](Syntax/Traditions/Dastan.lean)、[Segah](Syntax/Traditions/Segah.lean)、[版本与拍号](PLAN4-Muqam-Check.md) | `ordered`、`Suite.finish`、`accepted_iff`、`accepted_end` 给展开顺序、唯一解码及末曲条件。`transfer_iff` 在两套正周期下刻画木卡姆到 Shashmaqom 的普遍替换：按段位改名且目标周期逐段整除来源周期。`terminal`、`finish_iff` 分别核末支 mergul 和 Ufari。`incompatible` 在保留两首歌曲邻接时排除把布哈拉选段嵌入达斯坦交替式。[喀什 Segah](PLAN4-Muqam-Names.md) 只核曲名。 | <a id="accepted-43-4"></a>[命题](PLAN4-Index.md#item-43-4) |
| 44.4 | [Oral](Syntax/Traditions/Oral.lean)、[Singing](Syntax/Traditions/Singing.lean)、[WaiataBreaks](Syntax/Traditions/WaiataBreaks.lean)、[WaiataDavies](Syntax/Traditions/WaiataDavies.lean) | Katajjait 的 `duet_iff` 按个人发声序号判偶周期和一格延迟，`duo_iff` 按共同时间格判偶周期及初相相容。固定半拍、严格反转和闭圈是模型条件。Waiata 的 `shared_iff`、`unique_iff` 判两节共用停顿及其唯一性；`score_iff` 要求展平音列同移、逐音时值相等、各音节音符数相等。[Davies 第 329 页](PLAN4-Waiata.md#第一例的逐音配词)前两小节见 `opening`，`cut_matters`、`duration_matters` 分别给改分界、改时值的反例。 | <a id="accepted-44-4"></a>[命题](PLAN4-Index.md#item-44-4) |
| 52.1 | [首批六项](PLAN4-Sources.md#首批六项)、[23–29](PLAN4-Chapters23-29.md)、[30–38](PLAN4-Chapters30-38.md)、[39–44](PLAN4-Chapters39-44.md)、[45–50](PLAN4-Chapters45-50.md) | 四册正文按原编号分别登记 28、38、26、29 项。区分底本、电子转录、卷期和录音年代。例：[Chinese](Math/Global/Chinese.lean) 的 `octave_equiv_iff` 采用自然步递推；`jingfang_octaves` 限六十律。唐宋七商表的越调首末异读见 39.4。 | <a id="accepted-52-1"></a>[命题](PLAN4-Index.md#item-52-1) |
| 52.2 | [逐号索引](PLAN4-Index.md)、[Language](Syntax/Language.lean)、[Myhill](Math/Tuning/Myhill.lean) | 按采用的章节拆分对象、条件、方向和反例。32.1 的 `tonic_iff`、`mem_analyses`、`parses_iff` 分判词形、单树与存在性。25.1 的 `wellFormed_of_myhill` 与 `noncoprime_myhill` 分开登记良构结论和原周期互素反例。各册末表列未得正文与仅据转引的范围。 | <a id="accepted-52-2"></a>[命题](PLAN4-Index.md#item-52-2) |
| 52.3 | [公共入口](Musiclib.lean)、[证明范围与开放问题](PLAN4-Sources.md#证明范围与开放问题)、[VoiceCycles](Syntax/Traditions/VoiceCycles.lean)、[SharedScore](Syntax/Bridges/SharedScore.lean) | 126 个理论编号逐项对应导入模块和蓝图声明，另列最小待证陈述与依赖。44.2 的 `Response.unique` 要求能单独观察回答，仅见并集时的延迟唯一性另列待证。51.5 的 `reversal` 给合并同谱读法后众数改变的实例。 | <a id="accepted-52-3"></a>[命题](PLAN4-Index.md#item-52-3) |
| 52.4 | [目录与来源范围](PLAN4-Sources.md#目录与来源范围)、[历史候选](PLAN4-Sources.md#历史候选)、[Observation](Math/Observation.lean)、[Transmission](Syntax/EastAsia/Transmission.lean) | 对照课程、历史理论、研究组和各传统资料。`unique_factor_iff` 给观察恢复的条件；`relay_feasible`、`separate_pairs` 区分逐对与整体可行。52.4a–d 分列低视力读谱、交互音乐、巴厘合奏和教学先修次序的拟议命题，作为历史候选保留，未列入本版任务。 | <a id="accepted-52-4"></a>[命题](PLAN4-Index.md#item-52-4) |

### 早期源码位置

| 提交 | 源码范围 |
| --- | --- |
| `f1d79d7`、`b391bf2` | 23.1 书写坐标与移调、39.1 三分损益与八度等价 |
| `7928793` | 24–29 中的调律、音阶截取、傅里叶分析、变换映射、声部匹配和固定重数覆盖 |
| `740c607` | 30.1 有限层相位、45.2 公约频率、46.1 两谱导数界、48.3 熵上界等号 |
| `8daabd4`、`57e8ac6` | 31–38 的主题、功能词形与解析、配置交集、归约树和偶数阶音列 |
| `ef44c1b` | 40–44 的谱字、版本、回归、旋法与互锁，47.4 变速复合 |
| `5359997` | 49.1 标识像恢复、50.1 意图解码、51.1 观察分解 |

## 领域目录与文献范围

先用 [Open Music Theory](https://viva.pressbooks.pub/openmusictheory/) 的课程目录查基础乐理，用 [The Cambridge History of Western Music Theory](https://www.cambridge.org/core/books/cambridge-history-of-western-music-theory/1E331E53DC92BE497C74D40DE195105A) 的章节查历史理论，再以 [SMT 研究组](https://societymusictheory.org/interest-groups)、ICTMD 的[非洲音乐与舞蹈](https://ictmusic.org/studygroup/africa)及[Maqām](http://ictmusic.org/studygroup/maqam)等目录查漏。目录用于发现分支。具体命题以原著、谱论、论文或明确列出的分析规则为依据。每个传统另立自身的术语、音高组织、时间结构、记谱和解释规则。

| 研究领域 | 主要阶段 | 首先要回答的问题 |
| --- | --- | --- |
| 记谱与数学音乐理论 | 23、27、28、49 | 忽略哪些信息后，两份谱仍可视为同一对象？ |
| 律制、微分音、音阶与调式 | 24、25、39、42、43 | 调律映射消去了哪些音差，哪些音级关系可以恢复？ |
| 集合、变换与声部空间 | 26–28 | 哪些不变量能区分轨道，哪种距离对应哪种声部配置？ |
| 节奏、节拍与多层时间 | 29、30、44、47 | 哪些周期层能同时对齐，哪些变速会保持这种对齐？ |
| 旋律、调性与和声 | 31–33 | 给定音列或低音，允许哪些调性分析、终止与和声解释？ |
| 对位与复调 | 34 | 各对声部都合规时，还缺哪些整体条件？ |
| 曲式、归约与层级句法 | 35、36 | 哪些派生生成同一表层，哪些结构由表层唯一确定？ |
| 爵士、流行与现当代技法 | 37、38 | 哪些替换、重排和过程保留指定结构？ |
| 中国传统音乐理论 | 39、40 | 律高、宫调、谱字、骨干音和支声如何相互约束？ |
| 各地独立音乐传统 | 41–44 | 一个传统内部的合法路径、分声和变体由哪些条件决定？ |
| 音乐声学与心理声学 | 45、46 | 频谱、空间与时间假设如何决定模型结论？ |
| 配器、演奏、认知与信息 | 47、48 | 哪些解释可以实现，哪些观察足以区分模型？ |
| 音乐拓扑斯、符号与意义 | 49、50 | 局部坐标、表层迹象和解释之间何时存在唯一对应？ |
| 跨理论比较与文献核对 | 51、52 | 哪些规则可以互译，哪些命题仍无对应形式？ |

## 首批六项与依赖关系

| 编号 | 输入与验收实例 | 可复用的后续结果 |
| --- | --- | --- |
| 23.1 | C4 到 C♯4、D♭4 的半音数都为 1，字母级距分别为 0、1。另验负八度与重升重降 | 书写移调、守调答题、调性拼写、移调乐器 |
| 26.1 | 在十二音级上比较 `{0,1,4,6}` 与 `{0,1,3,7}`。零位计 4，六半音位计 2，其余各计 1 | 集合同音程关系、循环铺砌、频谱重构 |
| 30.1 | 周期 4、6、9，相位 1、3、0 时共同击点为 `9 + 36ℤ`。把第三相位改成 1 后无解 | 复节拍、交叉节奏、循环终止和多层回归 |
| 32.1 | 现有调性语法接受 IV–V–I，拒绝 IV–I。I–I 的两个不同中心选择均须保留 | 和声句法的可靠性、完备性及歧义分析 |
| 39.1 | 将三分损益的零步、十二步与六十步放入同一命题，比较精确频率比与折合八度的结果 | 中国律学、音差、调律映射的核 |
| 49.1 | 标识像只含框架坐标 0 和 1。单条锥腿能区分这两个坐标，却把 2 和 1 映到同一值。检验能否从观察值唯一恢复原对象 | 限制观察、局部作品恢复、符号解释的可辨识性 |

下列各阶段按研究领域排列。每个方框保留立项时的任务原文。查阅相应结果时，按编号核对[已证明的方向和适用条件](PLAN4-Index.md)。

## Stage 23　音高拼写、事件与乐谱等价

已有 [拼写音高](Core/Pitch.lean) 的 `Interval.between_applyTo`、[时间与声部](Core/Time.lean)、[分声部解释](Core/ScoreTree.lean)及[按轨接续](Core/AlgebraicScore.lean)的时长保持定理。两种谱树解释对接续声部的处理不同。

- [x] **23.1** 在升降号和八度取任意整数的定义下，构造 `SpelledPitch ≃ ℤ × ℤ`，两坐标为字母级数和绝对半音数。证明任意两音之间恰有一个书写音程把前者送到后者，连续移调对应坐标相加。刻画只保留键号、只保留音级时的两个等价关系。
- [x] **23.2** 对[逐声部对齐](Syntax/RuleSet.lean)的 `timeline` 和 `align`，证明输出恰为两个事件表中所有正长的半开区间交集，每对原事件只出现一次。处理休止、同拍结束、空声部、零时值和长短不等的结尾。
- [x] **23.3** 为正时值谱树定义带起音、时长、拼写的音符多重集。证明忘掉轨号和休止事件、保留总时长后，两种 `interpret` 的结果相同。用连续两个单音展示保留轨号时的差异，再证明这种等价对顺序与并行组合封闭。
- [x] **23.4** 定义连音线合并、同音重奏、装饰音和重复段展开的事件语义。证明指定连音链合并有唯一正规形，保持发声区间，区分发声相同与起音相同。给出反复记号与一、二房的终止条件及展开后位置到原位置的映射。

## Stage 24　纯律、律制、微分音与调律误差

已有 [频率与音分](Core/Frequency.lean)的 `cents_mul`、[素数指数](Math/Tuning/Basic.lean)的 `valuation_primeProduct`、[等分律](Math/Tuning/EqualTemperament.lean)的 `meantone19_syntonic` 和[误差权重区间](Math/Tuning/WeightedRanges.lean)。

- [x] **24.1** 在五限纯律中以 `(x,y,z) ∈ ℤ³` 表示 `2ˣ3ʸ5ᶻ`。对非零整数调律向量 `(a,b,c)`，定义步数映射 `v(x,y,z) = ax + by + cz`。证明其像为 `gcd(a,b,c)ℤ`，核为秩 2 的自由阿贝尔群。再证明核的饱和性，对任意 `u ∈ ℤ³` 和正整数 `m`，若 `m·u` 属于核，则 `u` 也属于核。证明 `v` 消去 `81/80` 当且仅当 `4b = 4a + c`。推广到有限素数集及多生成元律制。
- [x] **24.2** 用整数矩阵刻画正规律制的音差子群。给定音差表，比较其整数张成、饱和子群和商群的挠元。证明整数基变换保持调律关系，给出只按有理线性相关会遗漏挠元的例子。
- [x] **24.3** 统一八度、三倍频等任意大于 1 的周期比。证明对数坐标下的最近等分步误差不超过半步，刻画等距时的两解。对有限候选、非负权重求完整最优区间，保留并列最优解，比较无界候选的下确界与最小值。
- [x] **24.4** 用各五度的精确偏差表达毕达哥拉斯律、中全音律和指定良律的闭合条件。证明沿五度圈的偏差总和与音差的关系，推导固定若干纯五度后剩余五度的误差下界。自适应纯律另证明和弦转换环路无累积音高漂移的条件。

## Stage 25　音阶构造、调式与历史记谱

已有[音阶](Math/Tuning/Scale.lean)、[十二音调式轨道](Math/Tuning/TwelveTone.lean)和[有限移位调式](Math/Transformational/Messiaen.lean)。文献从 Euclid 传统的《正典分割》、Guido 的《Micrologus》、Carey 与 Clampitt 的良构音阶研究及 Messiaen 的《我的音乐语言技法》分别入手。

- [x] **25.1** 对循环群中的生成步长、截取长度与起点，刻画无重复条件及循环相邻步长。分开定义最大均匀、良构、每种级距恰有两种大小等性质，逐对证明蕴含成立的参数范围或给出最小反例。
- [x] **25.2** 对带主音的非空音阶分别定义旋转、移调与倒影。以移调为等价关系，证明依次取各音为主音得到的互异调式数等于循环步长序列的最小正周期。由非平凡平移稳定子推出有限移位条件，保留梅西安所列七种调式之外的集合。
- [x] **25.3** 区分古希腊四音列的边界音程、内部划分、接合与分离。对指定律比表证明复合音域的乘积公式，列出同一外框下不同内部音程排列。另按版本处理中古教会调式的终止音、音域、吟诵音与变音，证明这些条件何时仍允许多种调式。
- [x] **25.4** 为六声音阶唱名转换和变音记谱建立有限关系，证明给定谱线上的全部合法唱名路径可判定。为有量记谱的比例、二分与三分、减值和增值规定上下文，证明限定语法下的时值解释与现代有理拍表示相容，展示省略上下文造成的歧义。

## Stage 26　音级集合、同音程关系与离散傅里叶分析

已有 [Mandereau 等的四音集合例](Math/SetTheory/Basic.lean) `directed_tetrachords`、[Forte 分类](Math/SetTheory/Forte.lean)及[六音组合性](Math/SetTheory/HexachordalCombinatoriality.lean)。

- [x] **26.1** 对 `n > 0`、`A ⊆ ℤ/nℤ`，定义 `r_A(t) = ∑ₓ 1_A(x)1_A(x+t)`。用未归一化的离散傅里叶变换证明 `r_A` 的变换是 `1_A` 的变换模平方。由反演证明两集合逐差计数相同当且仅当逐频率等模。专门证明 `n = 12` 时与 `directedCount` 一致。
- [x] **26.2** 区分移调轨道、移调与倒影轨道、仿射轨道和同音程关系。证明规范代表相等的充要条件，分别处理空集、全集、对称集和互补集。用轨道计数重建指定基数的分类，另核对 Forte 编号的排列约定。
- [x] **26.3** 推出补集公式 `r_{Aᶜ}(t) = n − 2·|A| + r_A(t)`，在整数中计算。区分半数基数时的同音程现象和实际可由变换送到补集的组合性。推广到含重音或重复音的加权自相关。
- [x] **26.4** 研究由二阶、三阶相关重构音集。先在有限循环群且所有傅里叶系数非零时证明三阶相关确定平移轨道，再分析谱零点如何影响相位恢复。用已有四音集验证二阶信息的局限。

## Stage 27　广义音程系统、变换网络与新里曼理论

已有 [GIS](Math/Transformational/GIS.lean) 的 `gisEquiv`、[K-net](Math/Transformational/KNet.lean) 的 `path_sound` 和[三和弦对偶群](Math/NeoRiemannian/Duality.lean)的 `dualCentralizers`。对照 Lewin 的 *Generalized Musical Intervals and Transformations*、[Fiore 等](https://doi.org/10.1080/17459737.2013.785724)及 [Buchler 对 K-net 的讨论](https://www.mtosmt.org/issues/mto.07.13.2/mto.07.13.2.buchler.html)。

- [x] **27.1** 对两个非空 GIS 及给定音程群同态，证明保音程映射与相应的右等变映射等价。指定一个基点的像后证明映射存在且唯一，推导复合律和左右作用的转换。证明映射可逆当且仅当所给群同态为同构，保留非交换群例子。
- [x] **27.2** 从带可逆变换标签、尚未赋音的有限弱连通图出发。选根和生成树，逆行取逆变换，证明存在赋音当且仅当所有基本回路在根处有公共不动点。证明解集与公共不动点集一一对应。`I₀` 自环可取音级 0 或 6，故要求回路变换全为恒等会漏解。
- [x] **27.3** 在指定三和弦或七和弦词汇中比较 P、L、R、上下文倒影与移调倒影群。证明作用何时封闭、传递或单传递。给出稳定子非平凡时音程唯一性失败的例子，并判定哪些变换保持共同音数。对负和声选定十二音级上的反射 `I_a(x) = a − x`，证明同轴反射两次复原，先后施行 `I_a`、`I_b` 等于移调 `b − a`。另按第 32 阶段的功能规则检验反射后能否保留原终止类型。
- [x] **27.4** 对 [Tonnetz](Math/NeoRiemannian/Tonnetz.lean) 的生成音程求格点投影的核与商。给出最短变换词与图距离的对应。对有限群作用的置换表示，证明不变函数维数与轨道数相等，并据此比较不同标记下的分类。

## Stage 28　和弦空间、度量与声部进行

已有[声部进行](Math/Geometry/VoiceLeading.lean)、[稳定子](Math/Geometry/Stabilizer.lean)、[局部图册](Math/Geometry/Atlas.lean)和[有限指数的测地线](Math/Geometry/Geodesics.lean)。对照 Tymoczko 的 *A Geometry of Music*，明确每次取商所遗忘的信息。

- [x] **28.1** 分步处理八度、声部置换、整体移调与倒影等价。证明所选距离能下降到商空间的条件、商距离为零的判据，分析重复音与额外对称性对稳定子的影响。
- [x] **28.2** 对两组等声部数的和弦、阈值 `r ≥ 0`，以距离不超过 `r` 的音对建二分图。证明最大声部位移可控制在 `r` 内当且仅当 Hall 条件成立。重复音按出现位置区分，保留匹配失败的子集证据。
- [x] **28.3** 补上最大范数的常速测地线。刻画最优配对和八度提升的并列情况，证明单声部从 0 到 6 有两条等长最短弧。比较最小总位移与最小最大位移的最优解集。
- [x] **28.4** 给定多和弦路径，分别研究无记忆配对和带固定声部、音域、交叉约束的配对。证明独立逐段最优可拼接的条件，构造加上跨段约束后局部最优不可拼接的实例。声部增减时须显式定义进入与退出代价。

## Stage 29　循环节奏、节奏卡农与铺砌

已有 [Bjorklund 算法](Math/Rhythm/Bjorklund.lean)的 `word_maximallyEven`，以及 [Vuza 全阶分类](Math/Rhythm/Classification.lean) `exists_vuza_iff_not_goodShape`，后者适用于所有 `n > 1`。本阶段研究每个阶内的结构。

- [x] **29.1** 对 `0 < k ≤ n` 的欧几里得节奏，证明最小正周期为 `n / gcd(n,k)`，平移稳定子阶为 `gcd(n,k)`。证明与按相同参数构造的最大均匀音阶之间的旋转对应，另列全休止与全击点。
- [x] **29.2** 复用 26.1 的变换约定。对有限循环群的两个子集 `A,B`，证明每个位置恰有一种和表示当且仅当 `|A|·|B| = n` 且每个非零频率处两指示函数的傅里叶变换乘积为零。推广到固定重数的覆盖。
- [x] **29.3** 对模 `n` 的铺砌对，允许两因子独立平移、同时乘以同一个模 `n` 的可逆剩余类以及互换次序。证明这些操作保持铺砌及非周期性。选取每条轨道中字典序最小的编码，证明规范代表的唯一性，分析因子大小相同但不等价的卡农。
- [x] **29.4** 研究节奏因子分解、局部替换与复合。证明替换保持唯一覆盖的充要条件，区分保持覆盖与保持非周期性。对多因子卡农给出两两检查通过而整体重叠的反例。

## Stage 30　节拍层级、切分与速度

已有 [拍格与周期层](Math/Meter/Layers.lean)的 `coincidence`、`joint_advance`、`joint_period` 及 [Krebs 节拍不协和的来源和定义](Math/Meter/Sources.md)。

- [x] **30.1** 给定有限非空族 `t ≡ aᵢ (mod pᵢ)`，其中 `pᵢ > 0`、`aᵢ ∈ ℤ`。证明有共同击点当且仅当每对周期的最大公约数整除相位差。给出全部解、指定起点后的首解，以及共同击点的最小正周期。
- [x] **30.2** 对简单拍、复合拍、加法拍、连音组与弱起定义有根分组树。证明有理时值共同细分的最小网格，说明相同起音格可支持不同强弱层级。变拍时明确小节边界属于哪一侧。
- [x] **30.3** 分开定义跨强拍延音、强拍休止、分组冲突与位移冲突。证明哪些切分量在按比例细分后保持，构造同一发声区间因连音与重奏而得到不同切分判定的例子。
- [x] **30.4** 对有限拍段上分段连续且有正下界的每拍秒数函数，积分得到拍到秒的映射。证明连续性、严格单调性、在像上的可逆性及拼接律。用每拍秒数为零的区间检验单射假设，另把延长停顿表示为时间跳跃，检查逆映射的定义域。

## Stage 31　旋律、动机、装饰与歌词

已有 [动机窗口](Syntax/Phrase/Motive.lean)的 `occurrence_iff`、[旋律](Syntax/Phrase/Melody.lean)和[装饰](Syntax/Phrase/Ornament.lean)。从[乐句文献](Syntax/Phrase/Sources.md)中分别提取 Schoenberg 的动机发展与各类装饰规则。

- [x] **31.1** 比较音高轮廓、相邻音程列、相对首音音程列和节奏比例。对非空正时值旋律证明整体书写移调与正比例伸缩存在唯一的充要条件。给出相同轮廓而音程列不同的最短例子，处理同音与休止分段。
- [x] **31.2** 将模进、倒影、逆行、增减值、截短、扩充与插入定义成带位置对应的关系。证明可逆变换的复合律，计算给定动机的稳定子，并证明有界编辑代价下全部匹配的判定正确。
- [x] **31.3** 按所选风格区分经过、邻接、倚音、回音和延留。证明删除装饰音的终止性，检查两处可删音互相影响时能否得到相同骨干。保留不合流的最小乐句及两条完整归约路径。
- [x] **31.4** 表达一字一音、一字多音、衬词、重读音节与跨拍延长。对两个有序位置列证明保序分配的存在和唯一条件。分别处理语音重音与声调轮廓，给出满足节奏重音却破坏指定声调走向的实例。

## Stage 32　调性功能、半音和声与调区

[功能推导](Syntax/Functional.lean)取 Rohrmeier [§3.2.1 的规则 4–10](https://doi.org/10.1080/17459737.2011.573676)和限定的终端词汇。[`recognize_iff`](Syntax/Grammar.lean) 的输入包含分析树。下列第一项目标从和弦序列出发。

- [x] **32.1** 固定大调 `k`，每个输入三和弦按 `Realizes` 属于密集原位 I、IV、V 之一。证明存在 `t` 满足 `t.surface = xs ∧ Derives k .tonic t`，当且仅当序列含 I 且每一极大连续 IV 段后紧接 V。先证明各功能可生成的词形，再按 IV 段构造推导。枚举有序二叉分割，证明产生的所有带中心标记的树恰为全部合法分析，覆盖空列与多解。
- [x] **32.2** 分别加入大小调、转位、七和弦、离调属及调式混合。每次扩展都证明原有合法推导可嵌入，检验旧词汇上的新增读法。对照[另一套终止判据](Syntax/Harmony/Chromatic.lean)解释 IV–I 在两套规则中的差异。
- [x] **32.3** 以实际拼写和解决方向区分增六、属七、减七、那不勒斯和弦与等音转调。对每类规定允许的重复、省略和低音，求哪些后继会消除歧义。给出同一键号列在两套拼写下具有不同合法解决的实例。
- [x] **32.4** 在[调区路径](Syntax/Harmony/Routes.lean)中区分短时主音化、经过调区与结构性转调。定义枢纽和弦和终止证据，证明给定连续乐句的全部合法调区划分恰为带边界条件的图路径。给出唯一划分、并列划分和无解三种情况。

## Stage 33　数字低音、Partimento、和声配置与终止

已有 [Partimento](Syntax/Harmony/Partimento.lean) 的 `only_three_changes`、[数字低音](Syntax/Harmony/FiguredBass.lean)及[四部题目](Syntax/EnsembleChecks.lean)的 `inner_parts_matter`。依据 [The Art of Partimento 及相关来源](Syntax/Harmony/Sources.md)，区分数字表、配置许可与声部连接。

- [x] **33.1** 推导上行、下行八度规则的交集。先在固定大调自然低音、同一配置已满足一表的条件下，判定反向也成立的级数。逐一检验第 4、6、7 级，区分数字表不同与允许的配置不相交。
- [x] **33.2** 对有限音域、指定声部数和固定低音，证明数字、变音、重复、省略及声部次序的联合判据与合法配置集合等价。把跨拍延留、准备、解决写为跨列条件，给出每列可配而全句无解的反例。
- [x] **33.3** 分别定义外声部终止、全和弦终止和句法终止。证明带终止低音、旋律位置、导音与七音解决等假设的蕴含关系，给出逆命题反例。覆盖正格、变格、半终止、阻碍、回避与终止重叠。
- [x] **33.4** 比较罗马数字、功能标签、根音低音与实奏低音。固定理论版本后，刻画一种标记能唯一还原另一种标记的条件。在通奏低音和古典惯用音型中证明移调、替换及插入经过低音时哪些约束保持。

## Stage 34　各类对位、卡农、赋格与多声部约束

已有 [种类对位](Syntax/Species.lean)、[自由对位](Syntax/Polyphony/Free.lean)、[卡农](Syntax/Polyphony/Canon.lean)的 `Canon.overlap` 和[赋格答题](Syntax/Counterpoint/Fugue.lean)的 `dominant_adjusted`。按 [复调文献](Syntax/Polyphony/Sources.md)分别处理教学体系与风格化规则。

- [x] **34.1** 对 Fux 五类对位逐类定义节奏骨架、强弱位协和、经过和挂留的许可条件。证明检查结果与独立陈述的规则逐条等价。跨小节延音与同高重奏须产生不同起音证据，冲突时指出最小事件区间。
- [x] **34.2** 对八、十、十二度及一般复音程交换，推导交换前后纵向音程、平行与声部交叉的关系。证明允许多次交换和转位时的联合判据。对三个以上声部给出两两合法、整体和弦或音域条件失败的例子。
- [x] **34.3** 在 `Canon.Valid` 下，对先行部和 `n` 个等间隔追随部，证明所有主题存在正长共同交集当且仅当 `n·delay < elapsed subject`。推广到不同进入时刻与增减值，另列逆行、倒影及循环卡农的闭合条件。
- [x] **34.4** 对当前守调答题规则证明，非空主题中相对首音的全部书写音程保持，当且仅当主题全为属音级或完全没有属音级。比较守音答题，再给出对题、密接、插部和多重赋格的入口匹配与全体同时成立的判据。
- [x] **34.5** 将有限声部选择写成约束满足问题。对有限树上的二元约束，证明存在整体解当且仅当双向弧一致性算法终止时每个变量的候选域均非空，给出有环反例。对连续多个窗口证明按边界状态拼接的充要条件，说明需要保存哪些历史信息。

## Stage 35　曲式、形式功能与风格语法

已有[乐句发展](Syntax/Phrase/Development.lean)、[曲式覆盖](Syntax/Phrase/Coverage.lean)与[副题回归](Syntax/Form/Sonata.lean)的 `secondary_return`。分别对照 Caplin 的 *Classical Form*、Hepokoski 与 Darcy 的 *Elements of Sonata Theory* 及[库内来源](Syntax/Phrase/Sources.md)。

- [x] **35.1** 建立乐句、乐段、乐句型、混合型、呈示、继续和终止功能的独立判据。证明固定主音且每步只在规定内部位置扩缩时终止类别保持。比较延长内部材料与移动终止点的差异。
- [x] **35.2** 为二部、三部、变奏、回旋、复三部、通作形式及协奏曲的 ritornello 结构规定材料关系、调性次序和可省略段落。证明派生树与带来源的段落覆盖之间的双向关系，处理重叠、嵌套与反复回读。
- [x] **35.3** 对非空副题，证明何时存在唯一书写移调同时保持相对音程、时值和相对调性位置。将奏鸣曲的旋转、过渡、中间休止、结束、展开及再现分列，给出五种类型中同一材料次序仍可出现多种划界的反例。
- [x] **35.4** 给不同形式功能理论建立各自的派生语法。限定有限输入和无空循环条件，证明解析终止及全部读法的完备性。对同一串材料证明哪些分段可互译、哪些分歧来自终止或回归定义。

## Stage 36　申克分析、GTTM 与多层结构

已有[申克层级](Syntax/Analysis/Hierarchy.lean)的 `Reading.endpoints`、[全曲归约](Syntax/Analysis/FullScore.lean)和 [GTTM](Syntax/Analysis/Reduction.lean) 的 `connected`。以 *Der freie Satz* 和 *A Generative Theory of Tonal Music* 的指定版本为目录，沿用[现有来源](Syntax/Analysis/Sources.md)。

- [x] **36.1** 从基本线、低音琶音化、分解与线性进行出发，逐条表达音区转移、耦合、展开、中断和延长。证明任意合法归约链保留哪些起源、先后与支撑关系。分开证明固定音区下的唯一性和允许音区转移后的歧义。
- [x] **36.2** 将 GTTM 的分组、节拍、时间跨度、延长四类规则按原编号列出。分别形式化良构条件、偏好与相互依赖。先对叶时刻严格递增的二叉树证明 `branches` 满足现有 `Projective`，再找出同时起音需要的额外次序。
- [x] **36.3** 在有限读法集合上区分硬约束、偏好序、词典序和加权评分。证明严格改善关系无环时存在极大读法，给出并列与偏好冲突的见证。推导权重改变而最优读法集合不变的条件。
- [x] **36.4** 固定同一批起音和声部，比较申克保留音与 GTTM 中心的对应。证明哪些额外假设能使两种层级投影交换，给出只满足其中一套规则的最小反例。将跨传统使用 GTTM 的假设另列，参照 [Clarke 对 ālāp 的分析](https://mtosmt.org/issues/mto.17.23.3/mto.17.23.3.clarke.html)。

## Stage 37　爵士、即兴、蓝调与流行音乐

已有[爵士](Syntax/Jazz.lean)、[现代爵士](Syntax/Styles/ModernJazz.lean)的 `common_melody`、[蓝调](Syntax/Styles/Blues.lean)、[流行](Syntax/Styles/Pop.lean)和[摇滚](Syntax/Styles/Rock.lean)。按[风格来源](Syntax/Styles/Sources.md)及 [Adams 的说唱节奏分析](https://www.mtosmt.org/issues/mto.09.15.5/mto.09.15.5.adams.html)分别提出命题。

- [x] **37.1** 对属七、扩展音与省略规则，证明三全音替代前后三音与七音的交换关系。固定实际配置的许可条件，求一条旋律同时适用于两和弦的充要条件。比较仅有骨架音、加入升十一音和加入其他扩展音时允许集合的差别。
- [x] **37.2** 把 ii–V–I、次属链、调式借用与大三度循环写成带目标调区的替换关系。证明循环回归所需步数、调区终点保持和连续替换的条件。对 Bebop 趋近、包围、导向音与行走低音给出落点约束及无解情形。
- [x] **37.3** 分开描述蓝调的呼应、蓝音的连续音高范围、固定低音型与和弦循环。对主歌、副歌、桥段和循环和声证明带段首重音或歌词边界的旋转等价条件。用同和弦循环、不同形式功能的两种读法检验信息损失。
- [x] **37.4** 在带音节、韵脚、重音与伴奏击点的序列上定义说唱的相位、跨小节延续及韵组。对摇滚与金属的吉他、鼓与人声分别给出周期，证明改变记谱小节或拍格后哪些对齐量仍保持。

## Stage 38　十二音、序列、频谱、偶然与电子音乐

已有[十二音](Math/Transformational/Serialism.lean)的 `all_interval_exists`、[全参数序列](Math/Transformational/TotalSerialism.lean)、[频谱技法](Math/Acoustics/Spectralism.lean)、[随机声群](Math/Expectation/Xenakis.lean)及[电子音乐](Syntax/Styles/Electronic.lean)。

- [x] **38.1** 对 `n > 1`，要求音列遍历 `ℤ/nℤ` 一次且 `n−1` 个相邻有向音程恰遍历全部非零元，不计尾首。证明存在当且仅当 `n` 为偶数，此时末首差为 `n/2`。必要性用差分求和，充分性用 `0,1,−1,2,−2,…` 截取 `n` 项。回到 `n = 12` 核对现有音列。
- [x] **38.2** 分别刻画原形、倒影、逆行、逆行倒影、循环置换及分割组合的群作用。对多参数序列证明各参数独立重排保持边缘计数的条件，构造联合配对改变的例子。给出参数周期同步与相位音乐逐次错位的首个回归时刻。
- [x] **38.3** 从谐波、非谐和分音、频率调制边带与音高量化建立和声材料。限定频带与误差，证明量化何时保持频率次序、何时合并不同分音。对离散采样给出混叠的等价类及可辨识条件。
- [x] **38.4** 将开放曲式、机会操作、有限随机过程和规则作曲作为数学对象。证明有限状态过程的可达性和终止概率条件，区分终止概率为 1 与步数有统一上界。对独立与相关声群分别推导总起音数的方差。
- [x] **38.5** 对磁带剪接、倒放、延迟反馈、循环叠加、颗粒与动态增益定义时间和信号算子。证明时移、伸缩和卷积的交换条件、因果性及线性反馈的稳定界，给出信号控制增益破坏线性叠加的例子。

## Stage 39　中国律学、宫调与旋法

已有[中国律学](Math/Global/Chinese.lean)的 `pythagorean`、`jingfang_distinct` 与[五声旋法](Syntax/EastAsia/Melody.lean)的 `cadence_rotate`。依[《后汉书·律历上》《新唐书·礼乐十二》](Math/Global/Sources.md)区分律名次序、宫调名与律高。朱载堉的新法密率按《律吕精义》另立命题。

- [x] **39.1** 对任意自然数 `i,j`，取三分损益管长的倒数 `fᵢ,fⱼ`，证明 `∃ k : ℤ, fᵢ / fⱼ = 2ᵏ` 当且仅当 `i = j`。从 `pythagorean` 消去折合八度的因子，再用 3 的赋值区分步号。把六十律互异作为有限推论。
- [x] **39.2** 分别表达十二律相生、京房六十律及新法密率的构造。证明等比十二步恰成八度与纯五度十二次相生不闭合的原因。区分精确根式、原书近似数和现代音分表示，推导截位误差的累积界。
- [x] **39.3** 对宫、商、角、徵、羽及清角、变徵、变宫等音，分别定义律位、宫位、调式主音和音级职能。比较五声、清乐、雅乐、燕乐的指定版本。证明旋宫、同宫换调和移调在各自坐标上的作用，列出保持音集却改变主音的情形。
- [x] **39.4** 对十二律与五声或七声的组合计数，分别求带名位置数和忘去部分信息后的轨道数。对燕乐二十八调保留原名映射的多种假设，给出在指定假设下可推出的关系与不可唯一恢复的律高。以骨干音、终止音和偏音限制研究犯调和转调的可分辨条件。

## Stage 40　中国谱学、琴律、戏曲与多声部传统

已有[工尺谱](Syntax/EastAsia/Gongche.lean)的 `shared_readings`、[琴律](Syntax/EastAsia/Qin.lean)的 `mirror_harmonic`、`pressed_length` 和[戏曲](Syntax/EastAsia/Opera.lean)的 `stretch_xipi`。依据[《梅庵琴谱》、曲谱和分支读法](Syntax/EastAsia/Sources.md)分别限定规则。

- [x] **40.1** 给定两张谱字表，证明两份逐字译谱相差一次整体移调的充要条件是所用谱字的译音差恒定。固定相同的「上」字音高，对昆曲和粤曲两表都能译的非空工尺字串，证明能将昆曲译谱整体移到粤曲译谱当且仅当全为「乙」或不含「乙」，移调量分别为 −12 和 0 个半音。空串的移调量不唯一。再处理借字、异体字和有歧义的指法。
- [x] **40.2** 在同弦、理想弦长倒数和十三正徽条件下，证明镜像按音同高当且仅当位于七徽，与镜像泛音比较。对散、按、泛、调弦、滑移和减字谱指法建立多值关系，判定同音异位和给定音列可否由一条合法指法路径实现。
- [x] **40.3** 按指定曲种分别定义曲牌联套、句格、字位、板眼、板腔和转板。把二倍扩拍推广到任意正整数，证明相位、起止、句界和落板条件何时共同保持。对加花和减字分别检验可逆性。
- [x] **40.4** 从[单音加饰](Syntax/EastAsia/Melody.lean)的 `reduce_grace` 推广到整句。保留各组边界和本音标记，每组加一个时值严格介于零和原时值之间的上倚音，证明逐组归约恢复骨干音序与原时值。去掉标记后另求唯一恢复的条件。对南音润腔和丝竹支声分别规定加饰规则，构造骨干一致、总长相等而骨干起音错位的两条支声。
- [x] **40.5** 为[侗族大歌](https://ich.unesco.org/en/RL/grand-song-of-the-dong-ethnic-group-00202)等多声部传统分别查找公开的本地理论与分析。选定一套有明文依据的声部进入和持续关系，证明声部相互衔接能否由共同时间线实现。将领唱、众和与持续声部的区别保留在对象中。

## Stage 41　日本与韩国的谱字、调弦与段落结构

已有[版本关系](Syntax/EastAsia/Editions.lean)的 `transfer_phrases`、`origins_iff`、`origins_expand` 和 `alignment_iff`。参照[各流派的记谱与调式依据](Syntax/EastAsia/Sources.md)，区别同一音、同一指法、同一段落和同一流派版本。

- [x] **41.1** 对[雅乐](Syntax/EastAsia/Gagaku.lean)的指定换调规则，证明逐段移调与反复展开何时交换。以《越天乐》为特例，固定律类、目标调和遍数，分析目标版本的存在与唯一条件。
- [x] **41.2** 对[尺八](Syntax/EastAsia/Shakuhachi.lean)与[三味线](Syntax/EastAsia/Shamisen.lean)分别引入指法、调弦和音高修饰。证明同一开孔序列可对应不同音高轨迹的条件。对都节类音阶求不同核音或分组选择导致的分析差异。
- [x] **41.3** 依据《乐学轨范》及[玄琴模型](Syntax/EastAsia/Gugak.lean)区分弦、徽位、音名与调式。对井间谱建立格内细分的有理时值解释，证明细分合并保持哪些拍点与起音，同格并记时给出次序歧义。
- [x] **41.4** 对[散调](Syntax/EastAsia/Sanjo.lean)的长短周期、调式转换与反复规定，求两种划段展开为相同演奏序列的充要条件。比较七段、八段读法中可恢复的段号和被合并的边界，区分逐音相等与段落来源相同。

## Stage 42　南亚的音级、拉格、塔拉与装饰

已有[印度音级与节奏](Math/Global/Indian.lean)的 `shruti_grid` 与 `fixed_gap_mod`、[拉格路径](Syntax/Global/Raga.lean)的 `path_sound`。现有[音级表和 Bhimpalasi 例子](Math/Global/Sources.md)各自有选定的版本。古典论著、北印度和南印度体系分别建模。

- [x] **42.1** 分开整理《舞论》及后世版本的 śruti、svara、grāma 与现代音准表。对给定比值表证明区间次序、跨度和转换关系，检验哪些说法只依赖次序，哪些依赖具体音程。保留非等距与滑音。
- [x] **42.2** 从上行、下行、曲折、禁行、停驻与特征句构造带状态的拉格语法。对有限规则片段证明接受与存在合法路径等价。给出音级集合相同、允许走向不同的两个模型，并证明丢失方向会合并哪些读法。
- [x] **42.3** 对卡纳提克音乐分别处理 mēḷakarta 音级位置限制、派生拉格及 gamaka。证明选定分组公理下 72 种母音阶的穷尽性和互异性，再比较按实际音高或音名记同一位置时的计数。对持续音高轨迹定义可保持骨干的等价关系。
- [x] **42.4** 对 `N,r > 0`、固定间隔 `G ≥ 0`，沿用库中末击计数，证明存在正整数句长 `L` 满足 `rL + (r−1)G ≡ 1 (mod N)` 当且仅当 `gcd(r,N)` 整除整数 `1−(r−1)G`。`r=3` 恢复 tihāī 结果。另按南印度 tāḷa 的分组和细分规则证明回归条件，不共用未经核对的句末约定。

## Stage 43　阿拉伯、土耳其、波斯与中亚的旋法

已有 [Maqām 音级](Math/Global/Maqam.lean)、[Sayr](Syntax/Global/Sayr.lean)、[土耳其 seyir](Syntax/Traditions/Turkish.lean)、[波斯旋法](Syntax/Traditions/Persian.lean)及[演奏例](Syntax/Traditions/Performance.lean)。音级表、乐句规则与曲式依据见[旋法文献](Syntax/Traditions/Sources.md)。

- [x] **43.1** 给每个 jins 指定音级、中心和可连接位置。证明合法转接必有相应枢纽音，给出共同音存在而走向或终止约束失败的反例。比较 24 格、53 格和直接比值模型，求能保留合法路径的映射条件。
- [x] **43.2** 分开处理土耳其 makam 的 seyir 与 usul。由 `rast_pitches` 和首段必经音推出，现有相同主音的 53 格模型中，土耳其 Rast 首段必经 17，而阿拉伯 `rast53` 不含 17。求允许改变音级映射后的共同路径，限定结论适用的两张音表。
- [x] **43.3** 对波斯 dastgāh、radif、guše 与 forud，区分音级走向、停驻和回归。证明主音及音列同移、时值不变时指定返回规则保持。用相同音集、不同回归路径研究读法何时可区分。
- [x] **43.4** 从中亚 Shashmaqom、维吾尔木卡姆等各自的公开理论中选定套曲层次、段间转接与节奏型规则。分别证明段落展开保持顺序及终止条件，给出同名术语在两套规则下无法直接替换的具体条件。

## Stage 44　东南亚、非洲、美洲与大洋洲的合奏和歌唱结构

已有[甘美兰](Math/Global/Gamelan.lean)的 `kotekan` 与 `pulse_iff`、[西非应答](Syntax/Traditions/WestAfrica.lean)、[古巴 clave](Syntax/Traditions/Clave.lean)和[南美伴奏](Syntax/Traditions/Accompaniment.lean)。新增传统先选具体曲种和理论来源，再写数学条件。下列各地的子问题分别记进度。

- [x] **44.1** 对既有巴厘互锁模型，证明每个互补分声均由布尔掩码生成，掩码在发声格唯一，在休止格任取。若有 `s` 个休止格，求固定分声的原像数。另对爪哇甘美兰的调律、pathet 与锣周期建立独立关系，比较骨干层和细分层的边界。
- [x] **44.2** 对西非指定钟型和领答分别处理时间线、交叉节奏与回答的来源。复用 30.1 处理多层击点，再证明固定领句与轮换规则下答句分解何时唯一。为中非交织复调、埃塞俄比亚调式和南部非洲循环另立理论条目，逐项检验移位与声部交换。
- [x] **44.3** 对指定 son、rumba、samba、bossa nova 与探戈型分别求循环轨道和稳定子，区分保留段首与允许任意旋转。构造相邻间隔多重集相同但循环词不等价的例子。另按[安第斯乐器资料](https://guides.loc.gov/indigenous-andes-folklife/music)选定排箫分声规则，检验可演奏音域怎样限制互锁分配。
- [x] **44.4** 分别以 [Inuit katajjait 的结构研究](https://www.cambridge.org/core/journals/canadian-journal-of-linguistics-revue-canadienne-de-linguistique/article/abs/morphology-and-phonology-of-katajjait-inuit-throat-games/C5ACC4D4136999DE159B3020B1138AF4)和 [Māori waiata 的文献入口](https://teara.govt.nz/en/1966/maori-music/page-4)扩展歌唱理论。选取公开的呼吸交替和音节配旋律规则，分别证明交替关系可满足的条件、分节变体保持共同旋律的条件。各自保留当地术语和分析单位。
- [x] **44.5** 为本阶段其余分支建立独立清单，优先补大陆东南亚乐队的时值层、太平洋多声歌唱、澳大利亚原住民公开歌种分析与美洲原住民的节奏分组。每个分支至少提出一对可区分的结构解释并形式化其成立条件。只用公开可引用的理论描述，未经来源支持的假设标为库内模型。

## Stage 45　音乐声学、共振与音色

已有[振动模态](Math/Sound/Modes.lean)、[音色](Math/Sound/Timbre.lean)、[空间传播](Math/Sound/Spatial.lean)、[房间响应](Math/Sound/Room.lean)与[缺失基频](Math/Sound/VirtualPitch.lean)的 `fundamental_of_spacing`。参数与物理假设分别见[声学文献](Math/Sound/Sources.md)。

- [x] **45.1** 从固定端弦、开管、闭管的波动方程和边界条件出发，证明候选模态满足方程与正交性。在指定函数空间中另证展开完备性和能量公式。加入弦刚度、阻尼和耦合时分别推导频率偏移、能量衰减与模态分裂的条件。
- [x] **45.2** 对正频率 `f` 和有限非空正整数阶集合 `N`，证明谱 `{nf | n ∈ N}` 的最大公约频率为 `gcd(N)·f`。以 `{2,3}`、`{2,4}`、`{6,10,15}` 区分相邻阶、全体互素和两两互素。再定义有误差界时相容基频的集合。
- [x] **45.3** 分开处理声压、能量、功率、强度与对数级。证明线性模态叠加的条件和相干声源的交叉项，用反相抵消说明直接相加强度的适用范围。刻画频谱质心、带宽与包络对增益、时移及频率伸缩的响应。
- [x] **45.4** 从自由场球面传播扩至带方向增益与反射的线性系统。证明有限路径模型与脉冲响应卷积的一致性、衰减级数收敛及截断误差界。对扩散场近似下的混响时间，推导吸声参数变化的单调性和公式失效的边界。

## Stage 46　协和性、心理声学与听觉组织

已有 [Sethares 模型](Math/Acoustics/Sethares.lean)的 `alignment_minimum`、`single_partial_counterexample`、[听觉滤波](Math/Sound/Hearing.lean)及[时间掩蔽](Math/Sound/Scene.lean)。核对 [Sethares 原文](https://doi.org/10.1121/1.408175)及[听觉模型的来源](Math/Sound/Sources.md)，将每个结论限于相应模型。

- [x] **46.1** 从同谱推广到两个不同的有限正频、正振幅频谱。固定粗糙度核的参数范围，在正频率比处至少一对分音重合时，研究频带充分窄所给的严格局部极小。给出左右导数的显式界，并检查去掉重合或带宽条件时的反例。
- [x] **46.2** 分别建立粗糙度最小、谐和度最大、共同周期和调律误差最小的判据。对有限谱和紧致正频率比区间上的连续评分证明极值存在。对共同周期另列存在条件和可行域，比较各判据何时选出不同音程。无穷分音谱须另证一致收敛或提供尾项界。
- [x] **46.3** 在明确的听觉滤波器、响度压缩和掩蔽阈值下，证明强度重标定及频带重叠对判定的影响。区分同时、前向与后向掩蔽。用同谱、不同时间次序的例子说明何时无法从静态频谱恢复判定。
- [x] **46.4** 为缺失基频、双耳时差与级差、共同起音和音流分组给出各自的观察函数。证明确定声源、方向或声部划分所需的可辨识条件。对左右对称、前后混淆、倍频歧义和交叉音流分别构造多个可行解释。

## Stage 47　乐器、配器、织体与演奏解释

已有[呼吸](Syntax/Instruments/Breath.lean)、[配器与掩蔽](Syntax/Instruments/Orchestration.lean)、[节奏变形](Math/Performance/Groove.lean)的 `warp_inverse` 与 `warp_strict`，以及[演奏向量场](Math/Performance/VectorField.lean)的 `crescendoFlow`。参照 [Adler 及分乐器依据](Syntax/Instruments/Sources.md)。

- [x] **47.1** 对键盘指序和踏板、弦乐把位与弓向、管乐换气、打击乐换手、人声换声区分别定义状态和过渡。证明给定谱存在合法演奏当且仅当对应分层图有完整路径。以初始满气、允许间隔补满、耗气非负为例，证明按全部允许换气点切分后各段不超容量的充分必要性。
- [x] **47.2** 证明移调乐器的记谱与实音往返条件，处理八度记谱、倍奏、音域限制与非十二平均律调弦。对织体拆分与合并同时追踪主旋律、低音、配器和音符重数。给出相同和声、不同声部独立性的实例。
- [x] **47.3** 在主音单段持续、音内权重恒定、伴奏贡献非负的模型下，证明检验主音起点与期间全部伴奏起音即可覆盖全时段的最小余量。再逐时加上校准假设推导掩蔽结论。允许音内渐强后给出只查起音会漏判的例子。
- [x] **47.4** 对同一整数拍格上的 `a,b,c ∈ (0,1)`，证明 `W(b,c) ∘ W(a,b) = W(a,c)`，推广到有限有序折点。研究 rubato、swing、发音时长与力度变换的复合次序，判定何时保留句末、同时起音与重奏边界。
- [x] **47.5** 将渐强流扩至具有明确光滑性和定义域的演奏向量场。分别证明局部解、全局存在的充分条件和不同控制量的流可交换条件。把离散事件变换与连续轨迹的采样联系起来，刻画同一演奏采样对应多条轨迹的情形。

## Stage 48　调性认知、期待、概率语法与信息论

已有 [TPS](Math/Cognition/TPS.lean) 的 `tps_triangle_inequality`、[信息论](Math/Cognition/InfoTheory.lean)的 `entropy_eq_zero_iff`、[有限吉布斯分布](Math/Cognition/Ensemble.lean)的 `free_energy_minimum` 及[条件选择](Syntax/Conditional.lean)的 `mode_iff_optimal`。参照 Lerdahl、Narmour、Pearce 及[相应来源](Math/Expectation/Sources.md)。

- [x] **48.1** 在现有十二大调、各七个调内级数的空间中，证明五度坐标整体加 `k`、音级加 `7k` 时距离、吸引力和层级张力的变换律。扩至小调和混合调式时，分别检查零距判据、对称性与三角不等式，记录何时只得到伪度量。
- [x] **48.2** 从[暗示与实现](Math/Expectation/Implication.lean)的 `assess_transpose` 出发，检验音程同时反号和等比例扩大对各项评分的影响。对多条偏好共存的旋律分段，证明最佳分段存在、并列条件和局部最优无法推出全局最优的例子。
- [x] **48.3** 对有限字母表补齐熵上界等号、条件熵链式法则、互信息非负、数据处理不等式与等号条件。对惊奇度和相对熵显式区分零概率事件及支集不包含的情形。把结果应用到保留音程、删除音区、合并节奏类别三种观察。
- [x] **48.4** 对有限非空允许集、实值固定代价、正温度及支集合法的分布，证明自由能极小值唯一。证明温度从正侧趋于零时概率收敛到全体最低代价解上的均匀分布。比较先按分析树赋权再投影与直接按乐谱赋权，刻画多重分析带来的差异。
- [x] **48.5** 对有限阶马尔可夫链、变长上下文和多视角条件模型证明归一化、回退终止、条件独立及混合的界。对概率语法证明给定终止条件下所有有限派生的总质量为 1。以同一旋律的多棵分析树为例，区分最概然派生与最概然表层。
- [x] **48.6** 区分离散事件、连续时间点过程和带时长的随机音群。对有限强度的齐次泊松起音过程，给定独立同分布且独立于起音的正时长，推导有限时间窗内的起音数、指定时刻同时发声的音数和音对数的期望，并证明独立泊松声部的叠加定理。对相关声部和条件化的固定总音数给出独立性失效的反例。

## Stage 49　音乐拓扑斯、形式语义与局部作品

[PLAN3 的定义对照](Services/Formalization/README.md#音乐拓扑斯的定义与证明)已核对作者稿和正式发表同文。[标识与协调图](Math/Topos/Coordination.lean)的 `Identifier.mono_iff`、`Family.limitEquiv`、`Presentation.existsUnique_iff` 分别处理单态射、求值图极限和给定族的唯一恢复。[2002 年专著第 6 章](https://doi.org/10.1007/978-3-0348-8141-8_6)已核 §6.2.1–2 第 62–64 页、§6.5 第 86 页，另核附录 E.3 第 1090–1091 页。各版差异及库内推广见[来源对照](Math/Topos/Sources.md)，其余章节仅作目录定位。

- [x] **49.1** 对固定地址 `A` 和给定 `Presentation`，证明 `observe` 单射当且仅当各锥腿在标识像上联合单射。现有在整个框架上联合单射的假设可作推论。以框架 `{0,1,2}`、标识像 `{0,1}`、单腿取值 `(0,1,1)` 证明新条件严格较弱。再刻画全部相容族都能恢复的满射条件。
- [x] **49.2** 把[模地址映射](Math/Topos/ModuleAddress.lean)组成范畴，明确相同点函数与相同态射数据的区别。证明[具名坐标](Math/Topos/Denotator.lean)的 Yoneda 对应和变址在此范畴上的特化。原著特设的空模另作对象，逐项核实允许的箭头与复合。
- [x] **49.3** 按有版本标记的形式语义组织非空名、类型、标识和协调图。先处理有限无环依赖，证明解释与拓扑排序无关。分别给出 Simple、Syn、Power、Limit、Colimit 的框架及标识条件。说明单点图如何表达改名，区分原有五类、后记四类与[本库时间窗四种构造](Math/Topos/Forms.lean)。
- [x] **49.4** 构造预层的内部幂对象并证明 `Hom(H, Ω^F) ≃ Sub(H × F)` 关于 `H` 自然。另在层范畴比较内部幂对象与 `rawPower` 的层化。取开集为 `∅、{1}、X` 的两点空间和终对象层，检验前者的整体截面有 3 个、后者有 2 个。证明离散底空间上的对应条件。
- [x] **49.5** 对可递归的形式与具名对象，分别研究良基递归、递归方程的初代数与余递归的终余代数。限定函子范畴、大小及保持性假设后证明存在与唯一到同构。用无解或多解的自指方程检验所列条件。
- [x] **49.6** 将局部作品、覆盖限制和坐标变换组成相容图。研究重叠上的过渡映射与三重交集的复合条件，证明何时可下降成整体对象。逐项说明固定名称、逐窗改名和只取同构类时唯一性的区别。

## Stage 50　音乐符号学、叙事、手势与多媒体时间

已有[符号解释](Syntax/Analysis/Semiotics.lean)的 `obstructs_decoding`、[音乐时间](Syntax/Analysis/MusicalTime.lean)的 `simultaneous_return` 和[画面播放次序](Syntax/Styles/Media.lean)的 `Screening.displayed_order`。对照 [Nattiez、Agawu、Kramer 等原文定位](Syntax/Analysis/Sources.md)。

- [x] **50.1** 对允许的生成过程、可观察痕迹和意图，证明在可实现痕迹上存在正确的单值解码当且仅当相同痕迹的所有过程意图相同。引入语境后证明歧义如何收缩，比较生成者意图与接受者解释的不同关系。
- [x] **50.2** 分开表达音乐话题、修辞音型、引用、指涉、期待与叙事功能。给定惯例与段落位置，证明解释关系对增加线索、增加许可和增加排斥条件各自的单调性或反例。为审美偏好和情绪解释保留多个相容评价序。
- [x] **50.3** 区分谱面次序、演奏时间、叙事时间、画面帧及循环时间。证明非严格单调变换保持弱序的条件、严格次序何时丢失，以及有限帧量化和观察截断产生的碰撞。对[媒体结构](Syntax/Styles/Media.lean)给出主题回归与叙事回归不相随的例子。
- [x] **50.4** 以带参数的路径表示手势、指挥、舞步和演奏动作。定义保向重参数化和同步约束，证明分段连接、反向及合奏同步的条件。允许视觉、触觉和听觉采用不同的观察映射，分析哪些节奏结构能从任一通道恢复。

## Stage 51　跨理论的等价、保留与冲突

同一份乐谱可以保留字母拼写、绝对音高、音级、频率比、声部身份、节拍位置和演奏参数。每次比较都先给出两个模型之间的映射，注明遗忘的信息。以下五项分别验收一般定理及其音乐实例。

- [x] **51.1** 给定观察 `q : X → Y` 与属性 `P : X → Z`，证明 `P` 可以唯一地经 `q` 的像分解，当且仅当 `q x = q x'` 蕴含 `P x = P x'`。用于等音拼写与终止、集合与轨道、曲谱与意图、声源与听觉观察。每项给出能恢复和无法恢复的属性各一项。
- [x] **51.2** 连接 24、25、26、29、39。对有限循环群的音阶与节奏，证明支集平移、稳定子、差分计数和谱模在同构下的变换律。再用调律商映射构造合并不同音差的实例，比较按集合投影与按重数投影所得的差异。
- [x] **51.3** 连接 27、28、31–36。对一份带拼写的多声部片段，比较群作用、和弦空间最短路径、对位许可与功能推导。给出几何最短但对位不合法、外声部终止相同但内声部解决不同、相同表层有两个层级中心的见证。证明增加哪些约束后结论可传递。
- [x] **51.4** 连接 30、40–44、47、50。证明节奏细分、反复展开与单调演奏变换按不同次序执行时的相容条件。至少分别处理一个有板眼的乐句、一个 tāla 终止和一个互锁声部。保留原理论的强拍、循环原点及重音定义。
- [x] **51.5** 连接 32、36、45–50。对含多种推导的乐谱，将有限概率分布沿遗忘映射求和。证明投影后的总概率守恒、条件熵的损失公式和最大概率选择可否与投影交换。用两个不同代价的解释合并后反超单个最优解释的例子，说明比较对象的影响。

## Stage 52　按原著核对理论范围，补充新分支

本阶段核对原著版本、规则与证明对应关系。定位方法见[文献对应表](Services/Formalization/README.md#论文覆盖核对)。原有七份人工审阅记录单独保存。52.4 中关于修订的表述沿用原任务文字，52.4a–d 仅存作历史候选。

按原编号查阅[第 23–29 阶段](PLAN4-Chapters23-29.md)、[第 30–38 阶段](PLAN4-Chapters30-38.md)、[第 39–44 阶段](PLAN4-Chapters39-44.md)、[第 45–50 阶段](PLAN4-Chapters45-50.md)。各册末尾单列未核正文、最小待证陈述及依赖。[本版清单](PLAN4-Sources.md#本版清单)记录冲突条件、跨理论比较和历史候选。

- [x] **52.1** 给 23–50 各阶段列出来源目录，标记版本、学派、年代、原文术语和章节边界。优先清点六个首批命题的依据。凡属库内推广，列出原定义及新增假设。对于史料中不同的读法，分别列明所用版本。
- [x] **52.2** 对每部纳入本版的著作按章节拆分对象、定义、规则、命题和反例。为每条理论判断登记原量词、参数、假设、结论及其 Lean 对应。拆分复合命题的各个方向。尚未取得正文的章节单列，目录页只作定位。
- [x] **52.3** 对照已经导入的正式模块，逐条确定已有证明能覆盖的范围。对尚未解决的命题给出最小待证陈述和依赖。对解释性、历史性或经验性论述，提取其中可检验的逻辑关系并列出所需前提，保留原论述与模型的区别。
- [x] **52.4** 对照本版领域目录、独立传统的理论著作和当期研究方向查漏。对发现的新领域按相同规则增加编号、代表问题与证明目标。每次结项冻结当次清单，列出仍未覆盖的来源、冲突假设和开放问题，沿用原编号追踪下一次修订。

## 研究依赖与原定顺序

这些依赖解释为何同一批验收会出现不同领域的编号。例如 26.1 的循环自相关可用于 29.2，30.1 的相位相容条件可用于多层节拍。实际提交按上文各批记录查询。

| 原定顺序 | 相关条目 | 目标与依赖 |
| --- | --- | --- |
| 一 | 23.1、26.1、30.1、32.1、39.1、49.1，同步做 52.1–52.3 的对应条目 | 六条一般命题或经过反驳修订的陈述，各有可复用的 Lean 证明和音乐实例 |
| 二 | 23 的事件与谱树、24–29 的代数几何、30 的时间、31 的音列、39–44 的独立传统、45 的声学、49 的形式语义 | 共同对象与映射的正确性。26.1 先于 29.2，23.2 先于跨声部的事件判据，30.1 先于多层同余应用 |
| 三 | 32–38 的和声、曲式、风格与层级理论，46–48 的听觉、表演与概率，50 的解释与时间 | 每套理论分别给出适用域、派生或判定的正确性、多解或无解条件。需要声学前提的结论引用 45，依赖表层解析的结论引用 32.1 |
| 四 | 51 的五组跨理论命题，52.4 的本版清点 | 每组至少给出一种可传递的性质、一处信息损失或冲突。按来源公布已证、受限、反驳与待证条目 |

23.1 以 `SpelledPitch.diatonic_ofCoordinates` 和 `SpelledPitch.chromatic_ofCoordinates` 为基础，证明书写坐标往返，再由坐标加法得到移调作用、逆元和唯一音程。C♯4 与 D♭4 给出舍去拼写的例子。31.1、34.4、35.3、47.2 和 51.1 均可复用此结果。

## 命题登记与验收

### 如何记录一条命题

| 字段 | 以 32.1 为例 |
| --- | --- |
| 原文及版本 | Rohrmeier（2011）§3.2.1 规则 4–10，§3.3.2 选取终端词汇。具体选取见 [Functional.lean](Syntax/Functional.lean) |
| 库内模型 | 单一大调，密集原位大三和弦 I、IV、V，分析树带左右中心。语言刻画是本库提出的推广 |
| 已有证明 | `recognize_iff` 在树已给定时判定推导。树的 `surface` 按时间顺序串接叶子 |
| 原定命题 | 对任意合规输入列 `xs`，判定是否存在主功能树，给出构造与逆向证明。保留所有合法中心选择 |
| 判别实例 | IV–V–I 有解。IV–I 和空串无解。I–I 的两个中心给出不同推导树。只看是否出现 I 会误收 IV–I |
| 有限检验 | 枚举 I、IV、V 组成的长度 1 至 8 的全部 9,840 个序列。按 `Derives` 的生成规则自底向上计算每个连续子串的可推导功能，得到 2,328 个可推导为主功能的序列，与 32.1 的判据逐一吻合 |
| 当前状态 | [Language.lean](Syntax/Language.lean) 的 `tonic_iff`、`mem_analyses` 和 `parses_iff` 分别处理词形、单树入选和解析存在性。蓝图 `thm:functional-language`。初稿 `8daabd4`、`57e8ac6`，`2c67035` 已在 218 和 GitHub Actions 通过 |

### 如何判定完成

1. **定义。** 写清对象的类型、坐标方向、单位、等价关系和量词。有限与无限、连续与离散、音名与音高、必要与充分分开。使用新增假设时说明该假设排除了哪些情形。
2. **一般结果。** 一般命题须绑定任意输入。全称命题被反例推翻时，保留原陈述的否定证明并给出修订后可证的范围。存在、唯一、分类、可计算性分别验收。只有特例或单向蕴含的任务保留未勾选。
3. **算法与证明。** 识别器须对应独立定义的关系。声称完整判定时证明可靠性、完备性和终止性。声称分类穷尽时证明覆盖及同类判据。声称最优时说明候选域、目标函数、空域和并列解的处理。穷举用于有限定义域时另证枚举覆盖。
4. **实例。** 用一个音乐实例演示定理如何使用，再给出边界情形、反例或删去假设后的失败见证。允许使用已有谱例和数学构造。涉及多个传统的方框须逐个列出完成情况。
5. **源码与复验。** 共用的音高、时间和谱面对象放入 [Core](Core.lean)，一般数学结构与证明放入 [Math](Math.lean)，具体理论的语法、规则与推导放入 [Syntax](Syntax.lean)。正式声明从 `import Musiclib` 可达，独立于 `Services`。复用 Mathlib 和已有定理。禁止以 `sorry`、`admit`、新公理或未经内核核验的计算代替证明。
6. **记录。** 在对应来源说明和[蓝图](Blueprint/src/content.tex)登记定义、假设、定理、反例和声明名。每次勾选附模块、定理、提交、218 及 CI 结果。记录原文与 Lean 的对应程度，单独列出新增推论。证明发生修改时重验受影响的陈述和依赖。

### 远端验证

Windows 工作区处理源码、配置、文档与 Git。218 和 GitHub Actions 按提交号分别登记整库构建、公共接口检查、蓝图渲染与[公理审计](scripts/README.md)结果。[项目 CI](.github/workflows/ci.yml)对正式声明只允许传递依赖 `propext`、`Classical.choice`、`Quot.sound` 三项公理，另设负对照。

[本版清单](PLAN4-Sources.md#本版清单)分别列出已证命题、模型限制、反例、开放问题和未得原文。任务验收与原著逐章校勘的范围可据此分别核对。
