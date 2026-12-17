from __future__ import annotations

from fractions import Fraction

from . import composer as c


def music_rule(name, kind, *parts, allowed=None, modulo_octave=False, section=None, weight=None):
    if kind == 'sonority' and allowed is not None:
        allowed = [list(row) for row in sorted(set(map(tuple, allowed)))]
    elif allowed is not None:
        allowed = sorted(set(allowed))
    rule = dict(id=name, version=1, kind=kind, parts=list(parts), section=section,
                severity='hard', modulo_octave=modulo_octave, allowed=allowed)
    if weight is not None:
        rule = weighted(rule, weight)
    return rule


def species_rules(part, cantus):
    vertical = [s*i for i in (3,4,7,8,9,12,15,16) for s in (-1,1)]
    melodic = [s*i for i in (1,2,3,4,5,7,12) for s in (-1,1)]
    return [music_rule('species_consonance','vertical',part,cantus,allowed=vertical),
            music_rule('species_interval','melodic',part,allowed=melodic)]


def weighted(rule, weight):
    value = weight if isinstance(weight, Fraction) else c._weight(weight)
    if value < 0:
        raise ValueError('negative rule weight')
    return dict(rule, severity='soft', weight=[value.numerator, value.denominator])


def parallel_rules(data):
    return [r for r in data['rules'] if r['id'] == 'parallel-perfect']


def formal_rules(data):
    return [r for r in data['rules'] if r['id'] != 'parallel-perfect']


def validate_rules(data):
    names = set()
    sections = {s for s, _ in data['sections']} | {g['path'] for g in data.get('groups', [])}
    for rule in data['rules']:
        name = rule.get('id') if isinstance(rule, dict) else None
        if not isinstance(name, str) or not name.strip() or name in names:
            raise ValueError('missing or duplicate rule id')
        names.add(name)
        if name == 'parallel-perfect':
            if set(rule) - {'id', 'version', 'severity', 'profile', 'weight'}:
                raise ValueError('unsupported parallel rule parameters')
            c._parallel_weight(rule)
            continue
        fields = {'id', 'kind', 'parts', 'section', 'version', 'severity', 'allowed', 'modulo_octave'}
        if rule.get('severity') == 'soft':
            fields.add('weight')
        if (set(rule) != fields or type(rule['version']) is not int or rule['version'] != 1
                or rule['severity'] not in ('hard', 'soft') or type(rule['modulo_octave']) is not bool):
            raise ValueError('invalid formal rule: ' + name)
        if 'weight' in rule and c.rational(rule['weight']) < 0:
            raise ValueError('negative rule weight')
        kind, parts = rule['kind'], rule['parts']
        if (kind not in ('pitch', 'melodic', 'vertical', 'leap-recovery', 'sonority')
                or not isinstance(parts, list) or not parts or any(p not in data['names'] for p in parts)
                or len(set(parts)) != len(parts)
                or kind != 'sonority' and len(parts) != (2 if kind == 'vertical' else 1)
                or rule['section'] is not None and rule['section'] not in sections):
            raise ValueError('unknown rule kind or scope: ' + name)
        allowed = rule['allowed']
        if kind == 'leap-recovery':
            if allowed is not None or rule['modulo_octave']:
                raise ValueError('leap-recovery uses spelled pitches')
            continue
        if not isinstance(allowed, list) or not allowed:
            raise ValueError('empty rule domain: ' + name)
        if kind == 'sonority':
            if any(not isinstance(row, list) or len(row) != len(parts) for row in allowed):
                raise ValueError('expected one pitch per part: ' + name)
            allowed = [x for row in allowed for x in row]
        lower = -127 if kind in ('vertical', 'melodic') else 0
        limits = range(12) if rule['modulo_octave'] else range(lower, 128)
        if any(type(x) is not int or x not in limits for x in allowed):
            raise ValueError('invalid allowed values: ' + name)

    if 'priorities' in data:
        groups = data['priorities']
        if not isinstance(groups,list) or not groups or any(not isinstance(g,list) or not g for g in groups):
            raise ValueError('nonempty priority levels required')
        order = [name for group in groups for name in group]
        soft = {r['id'] for r in formal_rules(data) if r['severity']=='soft'}
        if any(c._parallel_weight(r) is not None for r in parallel_rules(data)):
            soft.add('parallel-perfect')
        if data['preferences']:
            if 'motion' in soft:
                raise ValueError('motion is ambiguous in priorities')
            soft.add('motion')
        if any(not isinstance(k,str) for k in order) or len(order)!=len(soft) or set(order)!=soft:
            raise ValueError('priorities must cover each soft rule once')


def bounds(data, rule):
    from .generator_structure import section_span
    return section_span(data, rule['section'])


def instances(data, rule, lines):
    start, end = bounds(data, rule)
    line = lines[rule['parts'][0]]
    kind = rule['kind']
    if kind in ('vertical', 'sonority'):
        streams = [iter(lines[p]) for p in rule['parts']]
        active = [next(s, None) for s in streams]
        while all(active):
            onset = max(start, max(a for a, _, _ in active))
            stop = min(b for _, b, _ in active)
            notes = tuple(x for _, _, x in active)
            if onset < min(end, stop) and None not in notes:
                yield onset, notes
            if stop >= end:
                break
            for i, (_, b, _) in enumerate(active):
                if b == stop:
                    active[i] = next(streams[i], None)
        return
    for i, (a, b, note) in enumerate(line):
        if note is None:
            continue
        if kind == 'pitch':
            if a < end and start < b:
                yield max(start, a), (note,)
            continue
        if not start <= a < end or not i or line[i - 1][2] is None:
            continue
        notes = (line[i - 1][2], note)
        if kind == 'leap-recovery' and i + 1 < len(line) and line[i + 1][2] is not None:
            notes += (line[i + 1][2],)
        yield a, notes


def accepts(rule, pitches):
    keys = [c._midi_pitch(p) for p in pitches]
    kind = rule['kind']
    if kind == 'sonority':
        return ([k % 12 for k in keys] if rule['modulo_octave'] else keys) in rule['allowed']
    if kind == 'leap-recovery':
        degrees = [7 * p['octave'] + 'CDEFGAB'.index(p['letter']) for p in pitches]
        for sign in (1, -1):
            if (degrees[1] - degrees[0]) * sign >= 3 and (keys[1] - keys[0]) * sign >= 3:
                return (len(keys) == 3 and degrees[1] - degrees[2] == sign
                        and 1 <= (keys[1] - keys[2]) * sign <= 2)
        return True
    value = keys[0]
    if kind == 'melodic':
        value = keys[1] - keys[0]
    if kind == 'vertical':
        value = keys[0] - keys[1]
    return (value % 12 if rule['modulo_octave'] else value) in rule['allowed']
