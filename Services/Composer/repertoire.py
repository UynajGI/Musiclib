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
    if family == 'song' and 'chords' in material and 'theme' not in material:
        roots = material['chords']
        if len(roots) != 8:
            raise ValueError('song requires eight pitch-class roots')
        result['theme'] = [60 + roots[2+i//4] + [0,4,7,4][i%4] for i in range(8)]
    if len(result['theme']) != 8:
        raise ValueError('eight theme pitches required')
    return result


def proposal(request, note, engine):
    spec = deepcopy(request['spec'])
    family, seed = spec['family'], request['seed']
    material = spec['material']
    if family == 'long-form':
        voices, parts, rules = chamber(material, seed, note)
    elif family == 'song':
        voices, parts, rules = song(material, seed, note)
    elif family == 'mode':
        voices, parts, rules = mode(material, seed, note)
    elif family == 'serial':
        voices, parts, rules = serial(material, seed, note)
    else:
        bpm = next((r['value'] for r in spec['rules'] if r['id'] == 'tempo'), 96)
        voices, parts, rules = media(material, seed, note, family, bpm)
    spec['instruments'] = deepcopy(parts)
    spec['rules'] = [r for r in spec['rules'] if r['id'] not in {rule['id'] for rule in rules} | {'instrument-range'}]
    spec['rules'] += rules + [range_rule(parts)]
    spec['source_materials'] = [dict(id='source', source='input', data=material)]
    return dict(patch=dict(score=dict(version=1, voices=voices), spec=spec), materials=spec['source_materials'],
                parameters=dict(seed=seed, family=family, engine=engine), stop_reason='form complete')


def song(material, seed, note):
    roots = material['chords']
    if len(roots) != 8 or any(root not in range(12) for root in roots):
        raise ValueError('song requires eight pitch-class roots')
    melody = material['theme']
    lyrics = list(material['lyrics'])
    if len(lyrics) != len(melody):
        raise ValueError('one lyric syllable per chorus note required')
    parts = [part('Voice', 53, 48, 88), part('Piano', 0, 36, 96), part('Bass', 33, 28, 67),
             dict(name='Drums', drums=True, program=0, range=[35,81])]
    names = ['verse', 'chorus', 'bridge', 'final-chorus', 'outro']
    expanded = [roots[i] for i in (0,1,2,3,4,5,2,3,6,7)]
    lines = [[], [], [], []]
    for beat in range(40):
        section, index = divmod(beat, 8)
        root = expanded[beat // 4]
        lead = melody[index] if section in (1,3) else 60 + root + [0,4,7,4][(index + seed) % 4]
        accompaniment = 48 + root + [0,4,7,12][(beat + seed) % 4 if beat % 4 else 0]
        if section in (2,3) and seed % 2 and beat % 2:
            accompaniment = None
        for vi, midi in enumerate((lead, accompaniment, 36 + root, [36,42,38,42][beat % 4])):
            record = event(midi, vi, beat, note, f'input-{index}')
            if vi == 0 and section in (1,3):
                record['source']['syllable'] = lyrics[index]
            lines[vi].append(record)
    return lines, parts, [dict(id='form', segments=sections(names, 8)),
                          dict(id='chord-bass', voice=2, roots=expanded),
                          dict(id='band', lyrics=lyrics, entries=[8,24], melody=melody, chords=expanded)]


def mode(material, seed, note):
    route = material['route']
    if len(route) != 8:
        raise ValueError('eight degrees required')
    lines = [[], []]
    durations = [[1,1]] * 8 if seed % 2 == 0 else [[1,2],[3,2]] * 4
    for index in range(32):
        degree = route[index % 8]
        for vi, midi in enumerate((62 + degree, 50)):
            record = event(midi, vi, index, note, f'degree-{index % 8}')
            record['duration'] = durations[index % 8]
            lines[vi].append(record)
    rules = [dict(id='form', segments=sections(['A','B','C','D'],8)),
             dict(id='rhythm-cycle', durations=durations),
             dict(id='bhupali', version=1, tonic=62, route=route, degree_set=[0,2,4,7,9],
                  ratios=[[1,1],[9,8],[5,4],[3,2],[5,3]], cycle='Keharwa', beats=8)]
    return lines, [part('Flute',73,60,96), part('Drone',104,36,84)], rules


def row_form(row, transform):
    values = [(2 * row[0] - n) % 12 for n in row] if 'I' in transform else row[:]
    return values[::-1] if 'R' in transform else values


def serial(material, seed, note):
    row = material['row']
    if sorted(row) != list(range(12)):
        raise ValueError('row must be a permutation of pitch classes')
    width = [3,4,6][seed % 3]
    transforms = ['P','I','R','RI'] if seed % 2 else ['P','R','I','RI']
    lines = [[], []]
    for order, transform in enumerate(transforms):
        for i, pc in enumerate(row_form(row, transform)):
            beat = order * 12 + i
            for vi in (0,1):
                midi = 60 + pc - 12 * vi if vi == (beat // width) % 2 else None
                lines[vi].append(event(midi, vi, beat, note, f'row-{11-i if "R" in transform else i}'))
    return lines, CHAMBER[:2], [dict(id='form', segments=sections(transforms,12)),
                               dict(id='row-groups', row=row, transforms=transforms, width=width)]


def media(material, seed, note, family, bpm):
    theme = material['theme']
    names = ['calm','transition','tension','return']
    form = sections(names,16)
    rules = [dict(id='form', segments=form)]
    if family == 'film':
        fps = material.get('fps', [24,1])
        cues = material.get('cues', [dict(id=name, beat=i*16, frame=round(Fraction(i*16*60,bpm) * Fraction(*fps)),
                                           tolerance_frames=0.5) for i, name in enumerate(names)])
        rules.append(dict(id='cue-timing', bpm=bpm, fps=fps, cues=cues, theme=theme))
        starts = [cue['beat'] for cue in cues]
        if any(not 0 <= t <= 56 for t in starts) or any(b-a < 8 for a,b in zip(starts,starts[1:])):
            raise ValueError('cue outside score or overlapping theme entries')
    else:
        edges = material.get('edges', [dict(**{'from':a, 'to':b}, max_gap=[0,1], state='tonic') for a,b in
                             [('calm','calm'),('calm','transition'),('transition','tension'),('tension','tension'),
                              ('tension','return'),('return','calm')]])
        rules.append(dict(id='transition-edges', sections=form, edges=edges, tonic=theme[0]))
        starts = [0,16,32,48]
    lines = [[], []]
    for beat in range(64):
        entry = next((t for t in starts if t <= beat < t+8), None)
        index = beat-entry if entry is not None else (beat+seed)%8
        lead = theme[index] if family == 'film' or beat%16 != 15 else theme[0]
        bass = 48 + theme[0] % 12 if beat%16 in (0,15) else 48 + (theme[index]+seed)%12
        for vi, midi in enumerate((lead,bass)):
            lines[vi].append(event(midi,vi,beat,note,f'input-{index}'))
    return lines, [part('Strings',48,48,96), part('Bass',42,36,76)], rules


CHECKS = {'movement-themes', 'doubling', 'band', 'bhupali', 'row-groups'}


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
    if kind == 'band':
        for entry in rule['entries']:
            segment = lines[0][entry:entry+8]
            if [key(e['pitch']) if e['pitch'] else None for e in segment] != rule['melody'] or [e.get('source',{}).get('syllable') for e in segment] != rule['lyrics']:
                errors.append(dict(kind='chorus_mismatch', beat=entry))
        for beat, e in enumerate(lines[3]):
            if not e['pitch'] or key(e['pitch']) != [36,42,38,42][beat % 4]:
                errors.append(dict(kind='drum_mismatch', beat=beat, voice=3, event_id=e['id']))
        for i, root in enumerate(rule['chords']):
            if 4*i >= len(lines[1]) or not lines[1][4*i]['pitch'] or key(lines[1][4*i]['pitch']) % 12 != root:
                errors.append(dict(kind='chord_mismatch', beat=4*i, voice=1))
    if kind == 'bhupali':
        degrees = rule['degree_set']
        route = rule['route']
        if any(n not in degrees for n in route) or route[0] != 0 or 4 not in route or 7 not in route:
            errors.append(dict(kind='invalid_route', route=route))
        elif any(abs(degrees.index(a)-degrees.index(b)) > 1 for a,b in zip(route, route[1:]+[0])):
            errors.append(dict(kind='invalid_route', route=route))
        for i, e in enumerate(lines[0]):
            if not e['pitch'] or key(e['pitch']) != rule['tonic'] + route[i % 8]:
                errors.append(dict(kind='invalid_route', index=i, event_id=e['id']))
    if kind == 'row-groups':
        row = rule['row']
        if row != spec['material']['row'] or sorted(row) != list(range(12)):
            errors.append(dict(kind='invalid_prime_row'))
        for i, transform in enumerate(rule['transforms']):
            for j, expected in enumerate(row_form(row,transform)):
                beat = 12*i + j
                actual = [(vi, key(line[beat]['pitch']) % 12) for vi, line in enumerate(lines) if beat < len(line) and line[beat]['pitch']]
                if actual != [((beat // rule['width']) % 2, expected)]:
                    errors.append(dict(kind='row_mismatch', beat=beat, expected=expected, actual=[list(a) for a in actual]))
    return errors, dict(checked=kind, passed=not errors)
