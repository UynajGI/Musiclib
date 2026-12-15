from copy import deepcopy
from fractions import Fraction


STRINGS = [dict(name=name, program=program, range=bounds) for name, program, bounds in (
    ('Violin I', 40, [55, 100]), ('Violin II', 40, [55, 100]),
    ('Viola', 41, [48, 88]), ('Cello', 42, [36, 76]))]
FORM = [dict(id=name, start=[a, 1], end=[b, 1]) for name, a, b in (
    ('opening', 0, 32), ('development', 32, 96), ('return', 96, 128))]


def pitch(degree):
    letter = 'DEFGABC'[degree % 7]
    return dict(letter=letter, alter=int(letter in 'FC'), octave=5 + (degree + 1) // 7)


def degrees(theme):
    if len(theme) != 8 or any(not e['pitch'] or Fraction(*e['duration']) != 1 for e in theme):
        raise ValueError('quartet-32 needs eight pitched quarter notes')
    values = []
    for event in theme:
        note = event['pitch']
        index = (note['octave'] - 5) * 7 + 'CDEFGAB'.index(note['letter']) - 1
        if pitch(index) != note or not -1 <= index <= 7:
            raise ValueError(f"quartet theme outside C#5–D6 in D major: {event['id']}")
        values.append(index)
    return values


def settings(spec, theme):
    degrees(theme)
    result = deepcopy(spec)
    controls = result['controls']
    for item in controls['hard']:
        if item.get('kind') == 'key' and item.get('value') != 'D major':
            raise ValueError(f"hard_constraint_conflict: {item['id']} specifies {item.get('value')}; quartet-32 requires D major")
    options = {r['id']:r['value'] for r in result['rules'] if r['id'] in ('meter','tempo')}
    options.update({r['kind']: r['value'] for r in controls['hard'] if 'value' in r})
    if options.get('meter',[4,4]) != [4,4]:
        raise ValueError('quartet-32 requires 4/4 meter')
    for key, value in [('meter', [4, 4]), ('length', 32), ('key', 'D major'), ('tempo', 96)]:
        if key not in options:
            item = dict(id='quartet-' + key, kind=key, value=value, source=dict(kind='quartet-32', version=1))
            if not any(x['id'] == item['id'] for x in controls['defaults']):
                controls['defaults'].append(item)
    result['family'] = 'quartet-32'
    result['instruments'] = deepcopy(STRINGS)
    result['source_materials'] = [dict(id='opening-motive', source='input', bars=[1, 2], events=deepcopy(theme))]
    result['rules'] = [r for r in result['rules'] if r['id'] not in ('quartet', 'meter', 'tempo', 'form', 'instrument-range')]
    result['rules'] += [dict(id='quartet', version=2), dict(id='meter', value=[4, 4]),
                        dict(id='tempo', value=options.get('tempo', 96)), dict(id='form', segments=deepcopy(FORM)),
                        dict(id='instrument-range', ranges={str(i): p['range'] for i, p in enumerate(STRINGS)})]
    return result


def voicing(values, beat, style, seed):
    phrase, step = divmod(beat, 8)
    source = (7 - step) if phrase % 3 == 2 else step
    d = values[source]
    top = d + ((phrase + seed) % 3 - 1 if phrase else 0)
    second = -3 - style % 2 + d % 2
    viola = -7 + d % 3 - style // 2
    bass = -14 + (d + 2 * style) % 5 - 2
    if 4 <= phrase < 12:
        viola = values[step] - 9
        second = max(second, viola + 1)
        top = max(top, second + 2)
    if beat in (31, 95, 127):
        return [0, -3, -5, -14], source
    if beat == 126:
        return [-1, -3, -6, -10], source
    return [top, min(top - 1, second), viola, bass], source


def select_style(rows, engine, request, offset):
    feasible = [i for i, row in enumerate(rows) if row['valid']]
    if not feasible:
        raise ValueError(f'no feasible voicing at beat {offset}: {rows}')
    if engine == 'rule':
        return feasible[0], 'first feasible in seeded order'
    best = min(feasible, key=lambda i: (rows[i]['motion'], i))
    if 'replay_solver' in request:
        return best, f"Z3 {request['replay_solver']} minimum motion in listed eight-beat domain"
    import z3
    optimizer = z3.Optimize()
    optimizer.set(timeout=request['budget']['timeout_ms'])
    variable = z3.Int(f'voicing_{offset}')
    optimizer.add(z3.Or(*[variable == i for i in feasible]))
    cost = z3.Sum([z3.If(variable == i, row['motion'], 0) for i, row in enumerate(rows)])
    target = optimizer.minimize(cost)
    optimizer.minimize(variable)
    if optimizer.check() != z3.sat or str(target.lower()) != str(target.upper()):
        raise RuntimeError('Z3 unknown or budget exhausted at beat ' + str(offset))
    choice = optimizer.model().eval(variable).as_long()
    if choice != best:
        raise ValueError('inconsistent Z3 objective')
    return choice, f'Z3 {z3.get_version_string()} minimum motion in listed eight-beat domain'


def generate(request, engine):
    theme = request['score']['voices'][0][:8]
    values = degrees(theme)
    spec = settings(request['spec'], theme)
    seed = request['seed']
    lines = [[] for _ in STRINGS]
    decisions = []
    prior = [0, -3, -5, -14]
    for offset in range(0, 128, 8):
        if offset == 96:
            for line in lines:
                for index, event in enumerate(line[:8]):
                    copy = deepcopy(event)
                    copy.update(id=f"return-{event['id']}", source=dict(event_id=event['id'], transform='identity'))
                    line.append(copy)
            prior = decisions[0]['domain'][decisions[0]['choice']]['degrees'][-1]
            continue
        domain = []
        for i in range(min(4, request['budget']['width'])):
            style = (seed + offset // 8 + i) % 4
            block = [voicing(values, beat, style, seed) for beat in range(offset, offset + 8)]
            chords = [notes for notes, _ in block]
            motion = sum(abs(a-b) for x, y in zip([prior] + chords, chords) for a, b in zip(x, y))
            valid = all(a > b > c > d and d >= -22 for a, b, c, d in chords)
            domain.append(dict(style=style, degrees=chords, valid=valid, motion=motion))
        choice, reason = select_style(domain, engine, request, offset)
        decisions.append(dict(offset=offset, choice=choice, domain=domain, objective=reason, entry=prior))
        prior = domain[choice]['degrees'][-1]
        for step, chord in enumerate(domain[choice]['degrees']):
            beat = offset + step
            _, src = voicing(values, beat, domain[choice]['style'], seed)
            for vi, degree in enumerate(chord):
                if vi == 0 and beat < 8:
                    lines[vi].append(deepcopy(theme[beat]))
                    continue
                transformed = vi == 2 and 32 <= beat < 95
                origin = theme[step if transformed else src]['id']
                source = dict(event_id=origin, transform='diatonic-transpose' if transformed else 'voicing',
                              degrees=-9 if transformed else degree - values[src], decision_beat=offset)
                velocity = 64 if beat < 32 else 58 + (beat - 32) // 2 if beat < 96 else 72 - (beat - 96)
                lines[vi].append(dict(id=f'q{vi+1}-e{beat+1:03d}', pitch=pitch(degree), duration=[1, 1],
                                      source=source, velocity=velocity))
    parameters = dict(strategy=engine, seed=seed, budget=request['budget'], decisions=decisions)
    if engine == 'constraint':
        if 'replay_solver' in request:
            parameters['solver'] = request['replay_solver']
        else:
            import z3
            parameters['solver'] = z3.get_version_string()
    return dict(patch=dict(score=dict(version=1, voices=lines), spec=spec), materials=spec['source_materials'],
                parameters=parameters,
                stop_reason='15 local decisions and one exact reprise', optimality_scope='local enumerated blocks only' if engine == 'constraint' else 'feasible')


def invert(score, spec):
    values = degrees(spec['source_materials'][0]['events'])
    for beat in range(32, 95):
        index = beat % 8
        imitation = beat >= 40 and beat // 8 % 2 == 1
        vi = 0 if imitation else 2
        target = score['voices'][vi][beat]
        target['pitch'] = pitch((7 if imitation else -7) - values[index])
        source = spec['source_materials'][0]['events'][index]
        target['source'] = dict(transform='diatonic-inversion', event_id=source['id'], axis='D5',
                                octaves=1 if imitation else -1, delay_beats=8 if imitation else 0)
        if not imitation:
            score['voices'][1][beat]['pitch'] = pitch(-3)
            score['voices'][3][beat]['pitch'] = pitch(-18 + values[index] % 3)
        else:
            score['voices'][1][beat]['pitch'] = pitch(-3)
            score['voices'][2][beat]['pitch'] = pitch(-7)
    next(r for r in spec['rules'] if r['id'] == 'quartet')['inversion'] = True


def inspect(score, spec, rule, midi):
    voices = score['voices']
    errors = []
    if len(voices) != 4 or any(len(line) != 128 or any(not e['pitch'] or Fraction(*e['duration']) != 1 for e in line) for line in voices):
        return [dict(kind='invalid_quartet_grid')], {}
    reference = spec['source_materials'][0]['events']
    if voices[0][:8] != reference:
        errors.append(dict(kind='opening_changed', voice=0, start=0))
    if next(r['segments'] for r in spec['rules'] if r['id'] == 'form') != FORM:
        errors.append(dict(kind='quartet_form_changed'))
    for beat in (32, 96):
        for vi, line in enumerate(voices):
            a, b = line[beat-1:beat+1]
            if a.get('tie') or abs(midi(a['pitch'])-midi(b['pitch'])) > 12 or midi(a['pitch']) % 12 not in (2, 6, 9):
                errors.append(dict(kind='invalid_section_connection', voice=vi, beat=beat, events=[a['id'], b['id']]))
    for beat, chord in [(126, [-1,-3,-6,-10]), (127, [0,-3,-5,-14])]:
        if [line[beat]['pitch'] for line in voices] != list(map(pitch, chord)):
            errors.append(dict(kind='invalid_cadence', beat=beat))
    if rule.get('inversion'):
        values = degrees(reference)
        for beat in range(32, 95):
            vi = 0 if beat // 8 % 2 else 2
            if voices[vi][beat]['pitch'] != pitch((7 if vi == 0 else -7) - values[beat % 8]):
                errors.append(dict(kind='inversion_mismatch', voice=vi, beat=beat))
    return errors, dict(cadence_beats=[126,127], connection_beats=[32,96], inversion=rule.get('inversion', False))
