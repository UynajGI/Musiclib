import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter

from Services.Composer import (Note, Plan, build_score, current, learn_style, read_project,
                               recheck, reopen, solve, verify, verify_plan, write_project)


SECTIONS = [
    ('I', 'theme', 'C major', 'I I IV II V I V I', [(2, 2), (1, 1, 2)]),
    ('I', 'answer', 'G major', 'I VI II V I IV V I', [(3, 1), (2, 2), (4,)]),
    ('I', 'development', 'F major', 'I II V VI IV II V I', [(1, 1, 1, 1), (1, 2, 1)]),
    ('I', 'close', 'C major', 'I IV II V VI II V I', [(2, 1, 1), (3, 1), (4,)]),
    ('II', 'contrast', 'A minor', 'I VI IV V I II V I', [(4,), (1, 3)]),
    ('II', 'bridge', 'G major', 'I IV V VI II V I I', [(1, 1, 1, 1), (3, 1)]),
    ('II', 'return', 'C major', 'I I IV II V I V I', [(2, 2), (1, 1, 2)]),
    ('II', 'coda', 'C major', 'I VI IV II V I V I', [(2, 2), (4,), (1, 1, 2)]),
]


def composition(seed: int) -> tuple[Plan, list[list[list[Note]]]]:
    movements: dict[str, dict[str, dict[str, int]]] = {'I': {}, 'II': {}}
    slots: list[tuple[int, str]] = []
    keys, bars = {}, []
    for movement, name, key, progression, rhythms in SECTIONS:
        movements[movement][name] = {'a': 8, 'b': 8}
        keys[f'{movement}/{name}'] = key
        slots.extend((4, symbol) for symbol in progression.split() * 2)
        root = {'C': 60, 'G': 67, 'A': 69, 'F': 65}[key[0]]
        scale = (0, 2, 3, 5, 7, 8, 10) if key.endswith('minor') else (0, 2, 4, 5, 7, 9, 11)
        pitches = [root + step for step in scale]
        for i in range(16):
            row: tuple[int | Fraction, ...] = rhythms[i % len(rhythms)]
            if name == 'development' and i == 0:
                row = (1, 1, Fraction(1, 2), Fraction(1, 2), 1)
            bars.append([[Note(pitches, duration) for duration in row]])
    plan = Plan.movements(key='C major', meter=(4, 4), movements=movements,
                          parts={'lead': (60, 79), 'bass': (43, 54)})
    plan = plan.progression(slots, keys=keys, cadence='perfectAuthentic').rhythm_map('lead', bars)
    sample = build_score([[60, 64, 62, 67, 65, 64, 62, 60, 67, 69, 71, 74, 72, 69, 67, 72]])
    model = learn_style(sample, license='CC0', version='movements-1', phrases=[8], harmony=['I', 'IV', 'V', 'I'])
    plan = plan.style(model).share('lead', source='I/theme', target='II/return', fields=['theme'])
    plan = plan.develop('lead', (0, 8), at=128, transpose=5, stretch=Fraction(1, 2))
    plan = plan.density('lead', 'I/development', minimum=57, maximum=57)
    plan = plan.tempo(96).perform(seed=seed, tempi=[(256, 120)])
    return plan.media(fps=24, cues=[('lead', 256, 3840, 0), ('lead', 384, 5376, 0)],
                      edges=[('II/coda', 'II/coda')], path=['II/coda', 'II/coda']), bars


def timeline(line):
    beat = Fraction(0)
    events = {}
    for event in line:
        events[beat] = event
        beat += Fraction(*event['duration'])
    if beat != 512:
        raise ValueError('unexpected duration')
    return events


def check_revision(plan, candidate, expected):
    delta = recheck(plan, candidate.score, candidate.harmony)
    if delta['report'] != verify_plan(plan, candidate.score, candidate.harmony) or delta['report']['status'] != 'passed':
        raise ValueError('inconsistent revision')
    parent = plan.data['edit']
    if parent['harmony'] != candidate.harmony or parent['score']['voices'][1] != candidate.score['voices'][1]:
        raise ValueError('changed harmony or bass')
    old, new = (timeline(score['voices'][0]) for score in (parent['score'], candidate.score))
    changed = {t for t in old.keys() | new.keys() if old.get(t) != new.get(t)}
    if changed != expected:
        raise ValueError(f'unexpected changed onsets {changed}')
    return delta['dependencies']['affected_sections']


def negative_checks(plan, candidate):
    failures = []
    for kind, voice, beat in [('return', 0, 386), ('motive', 0, 129), ('actual_inversion', 1, 256),
                              ('transition_0', 0, 448), ('form_length', 1, 508), ('frame_0', 0, 256)]:
        score = deepcopy(candidate.score)
        event = timeline(score['voices'][voice])[beat]
        if kind == 'form_length':
            event['duration'] = [3, 1]
        elif kind == 'frame_0':
            event['pitch'] = None
        else:
            event['pitch']['alter'] += 1
        report = verify_plan(plan, score, candidate.harmony)
        if recheck(plan, score, candidate.harmony)['report'] != report or kind not in {v['kind'] for v in report['violations']}:
            raise ValueError(f'missed {kind}')
        failures.append(kind)
    return failures


def run(seed, path):
    start = perf_counter()
    plan, bars = composition(seed)
    result = solve(plan, seed=seed, order='segmented', max_solutions=2)
    if len(result.candidates) != 2 or result.candidates[0].score == result.candidates[1].score:
        raise ValueError(f'expected two scores, stop={result.record["stop"]}')
    selected = result.select(result.candidates[0])
    project = selected.commit()
    parent = deepcopy(current(project))
    generated = perf_counter()
    edit = selected.reopen(part='lead', beats=(2, 4), fields=['pitch'])
    for beats in [(129, 130), (386, 388)]:
        edit = reopen(edit, part='lead', beats=beats, fields=['pitch'])
    revised = solve(edit, seed=seed, max_solutions=2)
    variant = next(c for c in revised.candidates if c.score != parent['score'])
    affected = check_revision(edit, variant, {2, 129, 386})
    chosen = revised.select(variant)
    chosen.commit(project)
    theme = perf_counter()
    rhythm = chosen.reopen(part='lead', beats=(340, 344), fields=['rhythm'])
    bars[85] = [[Note(bars[85][0][0].pitch, duration) for duration in (1, 1, 2)]]
    rhythm = rhythm.rhythm_map('lead', bars)
    final = solve(rhythm, seed=seed, max_solutions=1)
    candidate, = final.candidates
    local = check_revision(rhythm, candidate, {340, 341, 342, 343})
    final.select(candidate).commit(project)
    rewritten = perf_counter()
    failures = negative_checks(rhythm, candidate)
    if current(project, parent['version_id']) != parent:
        raise ValueError('changed parent')
    write_project(project, path)
    saved = read_project(path)
    if len(saved['versions']) != 3 or saved != json.loads(json.dumps(project)):
        raise ValueError('project round trip failed')
    for version in saved['versions']:
        if verify(version['score'], version['spec'])['status'] != 'passed':
            raise ValueError('saved version failed verification')
    return dict(seed=seed, events=[len(v) for v in candidate.score['voices']], theme=affected, rhythm=local,
                rejected=failures, versions=[v['score_sha256'] for v in saved['versions']],
                generate_s=generated-start, theme_s=theme-generated, rhythm_s=rewritten-theme,
                total_s=perf_counter()-start)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.seed, args.path)))
