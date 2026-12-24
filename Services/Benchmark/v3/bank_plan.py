from collections import Counter

from ..benchmark import digest
from .registry import AXES, REGISTRY


CORE = '''
M01 melody western_tonal continuation bars solo L1 prefix,development
M02 melody western_tonal constrained_generation bars solo L2 melodic_direction
M03 melody western_tonal local_edit bars solo L3 locks,leap_recovery
M04 melody western_tonal continuation phrase solo L5 phrase,cadence,development
M05 melody western_tonal infill phrase solo L5 bilateral_context,connection
C01 counterpoint western_tonal constrained_generation bars duo L4 independence,consonance
C02 counterpoint western_tonal continuation bars duo L4 prefix,parallel_motion
C03 counterpoint western_tonal local_edit bars duo L4 locks,voice_leading
C04 counterpoint western_tonal voice_completion phrase duo L5 fixed_voice,counterpoint,cadence
C05 counterpoint western_tonal infill section duo L6 cross_phrase,section_boundary
H01 harmony western_tonal constrained_generation bars four L4 sonority,voicing
H02 harmony western_tonal continuation bars four L4 sonority,connection
H03 harmony western_tonal local_edit bars four L4 locks,resolution
H04 harmony western_tonal harmonization phrase four L5 fixed_melody,function,cadence
H05 harmony western_tonal voice_completion section four L6 fixed_trio,cross_phrase_harmony
X01 pitch_interval western_tonal error_detection notes_chords duo L2 spelling,category,location
X02 mode historical_modes free_generation phrase solo L2 mode,cadence,independent_listening
X03 rhythm_meter raga_tala infill section duo L3 cycle_position,rhythm_boundary
X04 modulation jazz error_repair phrase duo L5 tonal_center,repair,regression
X05 motif_theme chinese variation section solo L5 tradition,motif,transformation
X06 form atonal_twelve_tone constrained_generation work four L7 complete_work,structure,series
X07 texture gamelan voice_completion form ensemble L6 tradition,cycle,part_layers
X08 orchestration western_tonal orchestration section ensemble L7 instruments,range,material
X09 playability makam melodization phrase solo L3 instrument,tuning,technique
X10 mode maqam style_transfer phrase solo L5 mode,progression,source_relation
'''
FORMS = ('reference', 'target')


def registration():
    limits = REGISTRY['thresholds']
    quota = limits['independent_sources_per_cell']
    scale_minimum = limits['independent_sources_per_scale']
    cells, requirements = [], {}
    for line in CORE.strip().splitlines():
        name, *values, checks = line.split()
        cell = dict(zip(AXES, values, strict=True))
        cells.append(cell)
        if name in requirements:
            raise ValueError('duplicate cell id')
        requirements[name] = dict(axes=cell, scale=cell['ability'] if name[0] != 'X' else None,
                                  required=checks.split(','), reviewer_role='music_reviewer',
                                  rule_binding=None, difficulty_rubric=None, evidence='pending',
                                  difficulty={form: {'standard': quota//2, 'advanced': quota-quota//2}
                                              for form in FORMS})
    challenge = [dict(ability='orchestration', tradition='western_tonal', task='orchestration',
                      extent='work', voices='ensemble', level='L7')]
    excluded = [dict(cell=dict(cells[5], voices='solo'), reason='simultaneous independent voices required')]
    all_cells = cells + challenge + [r['cell'] for r in excluded]
    if len(set(map(digest, all_cells))) != len(all_cells):
        raise ValueError('overlapping cell definitions')
    for axis, labels in AXES.items():
        if {c[axis] for c in cells} != set(labels) or any(c[axis] not in labels for c in all_cells):
            raise ValueError('invalid core coverage: '+axis)
    counts = Counter(c['ability'] for c in cells)
    per_scale = {k: max(n*quota, scale_minimum) for k, n in counts.items()}
    return dict(schema='musiclib.benchmark.p0.registry.1', status='draft', axes=AXES, core=cells,
                challenge=challenge, inapplicable=excluded, requirements=requirements,
                minimum=dict(per_cell=quota, per_scale=scale_minimum, per_form=len(cells)*quota,
                             all_scales=per_scale, per_form_all_scales=sum(per_scale.values())),
                thresholds=limits, independent_frame=None, approval=None)
