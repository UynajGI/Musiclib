from .bank import KINDS

AXES = {
    'ability': ['pitch_interval','mode','rhythm_meter','melody','harmony','counterpoint','modulation',
                'motif_theme','form','texture','orchestration','playability'],
    'tradition': ['western_tonal','historical_modes','jazz','atonal_twelve_tone','chinese','raga_tala',
                  'maqam','makam','gamelan'],
    'task': ['free_generation',*KINDS,'infill','harmonization','melodization','voice_completion',
             'variation','style_transfer','orchestration','error_detection','error_repair'],
    'extent': ['notes_chords','bars','phrase','section','form','work'],
    'voices': ['solo','duo','four','ensemble'],
    'level': ['L1','L2','L3','L4','L5','L6','L7']}

PILOT_CORE = [dict(ability='melody', tradition='western_tonal', task=k, extent='bars', voices='solo', level=l)
              for k in KINDS for l in ('L1','L3')]

CHECKS = {
    'D1': ['music_reviewers','expert and listener judgments','alpha and adjudication intervals'],
    'D2': ['statistician','retest and parallel forms','absolute ICC and clustered intervals'],
    'D3': ['calibrator','independent lineages, sources and simulations','IRT recovery, stability and prediction'],
    'D4': ['curator','source graph and task registry','coverage by split'],
    'D5': ['external_practitioner','licensed application frame','marginal total variation'],
    'D6': ['evaluator','common prompts and inference records','budget checks and DIF'],
    'D7': ['checker_auditor','legal and degenerate scores','misses and false rejections'],
    'D8': ['custodian','rights, source groups and private ledger','replay and competing submissions'],
    'D9': ['independent_auditor','frozen archive and runtime','independent discrete and numerical replay'],
    'D10': ['diagnostician','injections, natural errors and feedback','locations, F1 and regressions']}

REGISTRY = dict(baseline='2bf4e08', axes=AXES, pilot_core=PILOT_CORE, checks=CHECKS,
                tracks=['raw','sampling','feedback_repair','tool_assisted'],
                external_resources=['rights','weights','application_frame','experts','listeners','custodians','independent_replay'],
                scale='melody', primary='first-assigned-response', resamples=5000,
                thresholds=dict(icc=.85, icc_lower=.75, overall_half_width=.05, subgroup_half_width=.10,
                                alpha=.80, sensitivity_lower=.90, specificity_lower=.90,
                                actual_source_share=.50, maximum_collection_share=.40, total_variation=.10,
                                independent_sources_per_cell=20, independent_sources_per_scale=100,
                                degenerate_sources=30, false_accept_upper=.05, diagnostic_f1=.90))


def coverage_gaps(cells):
    observed = [r['axes'] for r in cells if r['counts'].get('reference', 0) and r['counts'].get('target', 0)]
    missing = {key:sorted(set(labels)-{r[key] for r in observed}) for key,labels in AXES.items()}
    return dict(missing=missing, core_cells=len(cells),
                met=sum(not any(r['deficit'].values()) for r in cells),
                scale_deficit={k:max(0,100-sum(r['counts'].get(k,0) for r in cells)) for k in ('reference','target')})
