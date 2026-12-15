from copy import deepcopy
from fractions import Fraction


FAMILIES = {'long-form', 'song', 'mode', 'serial', 'film', 'game'}


def part(name, program, low, high):
    return dict(name=name, program=program, range=[low, high])


CHAMBER = [part('Violin', 40, 55, 100), part('Viola', 41, 48, 84), part('Cello', 42, 36, 76)]
ORCHESTRA = [part('Flute', 73, 60, 96), part('Oboe', 68, 58, 91), part('Bassoon', 70, 34, 75),
             part('Horn', 60, 40, 77), part('Violin II', 40, 55, 100), part('Double bass', 43, 28, 67)]


def key(pitch):
    return 12 * (pitch['octave'] + 1) + [0, 2, 4, 5, 7, 9, 11]['CDEFGAB'.index(pitch['letter'])] + pitch['alter']


def event(midi, vi, beat, note, source):
    return dict(id=f'part-{vi}-at-{beat}', pitch=note(midi) if midi is not None else None,
                duration=[1, 1], source=dict(event_id=source, beat=beat))


def sections(names, width):
    return [dict(id=name, start=[i*width,1], end=[(i+1)*width,1]) for i, name in enumerate(names)]


def range_rule(parts):
    return dict(id='instrument-range', ranges={str(i): p['range'] for i, p in enumerate(parts)})


def chamber(material, seed, note):
    theme = material['theme']
    voices = [[], [], []]
    for beat in range(192):
        movement, local = divmod(beat, 64)
        index = (7 - local % 8) if movement == 1 else local % 8
        source = f'input-{index}'
        pitch = theme[index]
        if local >= 8:
            pitch += [0, 2, -2, 5][(seed + local // 8) % 4]
        if local == 63:
            pitch = theme[0]
        inner = 55 + ((pitch + seed + beat // 4) % 12)
        low = 40 + ((theme[(local // 4) % 8] + seed) % 12)
        for vi, value in enumerate((pitch, inner, low)):
            voices[vi].append(event(value, vi, beat, note, source))
    return voices, CHAMBER, [dict(id='form', segments=sections(['I', 'II', 'III'], 64)),
                             dict(id='movement-themes', entries=[0,64,128], returns=[0,128], cadences=[63,127,191], theme=theme)]


def orchestrate(score, spec, note):
    if spec.get('family') != 'long-form' or len(score['voices']) != 3:
        raise ValueError('orchestrate requires the chamber version')
    parts = spec['instruments'] + deepcopy(ORCHESTRA)
    mapping = []
    for vi, (parent, shift) in enumerate(((0,0), (1,12), (2,0), (1,0), (0,0), (2,-12)), start=3):
        line = []
        for beat, original in enumerate(score['voices'][parent]):
            sounding = beat < 64 or beat >= 128 or (vi + beat) % 3 != 0
            pitch = key(original['pitch']) + shift if sounding else None
            line.append(event(pitch, vi, beat, note, original['id']))
        score['voices'].append(line)
        mapping.append(dict(source=parent, target=vi, semitones=shift))
    spec['instruments'] = parts
    spec['rules'] = [r for r in spec['rules'] if r['id'] not in ('instrument-range','doubling')]
    spec['rules'] += [range_rule(parts), dict(id='doubling', mapping=mapping)]
    return mapping


def inputs(family, material, defaults):
    if family not in FAMILIES:
        raise ValueError('unknown generation family: ' + family)
    if 'voices' in material:
        material = dict(theme=[key(e['pitch']) for e in material['voices'][0]])
    result = {**deepcopy(defaults), **deepcopy(material)}
    if len(result['theme']) != 8:
        raise ValueError('eight theme pitches required')
    return result


def proposal(request, note, engine):
    spec = deepcopy(request['spec'])
    family, seed = spec['family'], request['seed']
    material = spec['material']
    if family == 'long-form':
        voices, parts, rules = chamber(material, seed, note)
    else:
        raise ValueError('unknown family: ' + family)
    spec['instruments'] = deepcopy(parts)
    spec['rules'] = [r for r in spec['rules'] if r['id'] not in {rule['id'] for rule in rules} | {'instrument-range'}]
    spec['rules'] += rules + [range_rule(parts)]
    spec['source_materials'] = [dict(id='source', source='input', data=material)]
    return dict(patch=dict(score=dict(version=1, voices=voices), spec=spec), materials=spec['source_materials'],
                parameters=dict(seed=seed, family=family, engine=engine), stop_reason='form complete')


CHECKS = {'movement-themes', 'doubling'}


def inspect(score, spec, rule):
    kind = rule['id']
    lines = score['voices']
    errors = []
    if kind == 'movement-themes':
        notes = [key(e['pitch']) if e['pitch'] else None for e in lines[0]]
        for start in rule['entries']:
            expected = rule['theme'] if start in rule['returns'] else rule['theme'][::-1]
            if notes[start:start+8] != expected:
                errors.append(dict(kind='movement_theme_mismatch', voice=0, beat=start, expected=expected))
        for beat in rule['cadences']:
            if notes[beat:beat+1] != rule['theme'][:1]:
                errors.append(dict(kind='movement_cadence_mismatch', voice=0, beat=beat))
    if kind == 'doubling':
        for assignment in rule['mapping']:
            source, target = assignment['source'], assignment['target']
            for beat, (a, b) in enumerate(zip(lines[source], lines[target])):
                if b['pitch'] is None and 64 <= beat < 128:
                    continue
                if not a['pitch'] or not b['pitch'] or key(b['pitch']) - key(a['pitch']) != assignment['semitones']:
                    errors.append(dict(kind='invalid_doubling', voice=target, beat=beat, event_id=b['id']))
    return errors, dict(checked=kind, passed=not errors)
