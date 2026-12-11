"""Absolute Dutch pitch names and explicit quarter-note multiples in parallel staves."""

import re
from fractions import Fraction

HEADER = '\\version "2.24.0"\n\\language "nederlands"\n\\score { <<'
SIGNS = {-2: 'eses', -1: 'es', 0: '', 1: 'is', 2: 'isis'}
ALTERATIONS = {sign: amount for amount, sign in SIGNS.items()}
EVENT = re.compile(
    r"(?:(?P<rest>r)|(?P<letter>[a-g])(?P<alter>isis|eses|is|es)?(?P<octave>'+|,+)?)"
    r"4(?:\*(?P<n>[1-9][0-9]*)/(?P<d>[1-9][0-9]*))?"
)
WRAPPER = re.compile(
    r'\s*\\version\s+"2\.24\.0"\s*\\language\s+"nederlands"'
    r'\s*\\score\s*\{\s*<<(.*?)>>\s*\}\s*', re.DOTALL,
)
STAFF = re.compile(r'\s*\\new\s+Staff\s*\{([^{}]*)\}', re.DOTALL)


def write(score):
    if not score['voices']:
        raise ValueError('LilyPond subset requires at least one staff')
    lines = [HEADER]
    for events in score['voices']:
        tokens = []
        for event in events:
            n, d = event['duration']
            if not n:
                raise ValueError('LilyPond subset requires positive durations')
            p = event['pitch']
            name = 'r'
            if p is not None:
                if p['alter'] not in SIGNS or not 0 <= p['octave'] <= 9:
                    raise ValueError('LilyPond subset supports alterations -2..2 and octaves 0..9')
                shift = p['octave'] - 3
                marks = "'" * shift if shift >= 0 else ',' * -shift
                name = p['letter'].lower() + SIGNS[p['alter']] + marks
            tokens.append(name + '4' + (f'*{n}/{d}' if (n, d) != (1, 1) else ''))
        lines.append('  \\new Staff { ' + ' '.join(tokens) + ' }')
    return ('\n'.join([*lines, '>> }', ''])).encode()


def read(data):
    match = WRAPPER.fullmatch(data.decode('utf-8'))
    if not match:
        raise ValueError('unsupported LilyPond version, language or score expression')
    body = match[1].rstrip()
    voices = []
    pos = 0
    while pos < len(body):
        staff = STAFF.match(body, pos)
        if not staff:
            raise ValueError('expected a complete explicit Staff block')
        events = []
        for token in staff[1].split():
            note = EVENT.fullmatch(token)
            if not note:
                raise ValueError(f'unsupported LilyPond event: {token}')
            duration = Fraction(int(note['n'] or 1), int(note['d'] or 1))
            p = None
            if not note['rest']:
                marks = note['octave'] or ''
                octave = 3 + marks.count("'") - marks.count(',')
                if not 0 <= octave <= 9:
                    raise ValueError('LilyPond octave outside supported range')
                alter = ALTERATIONS[note['alter'] or '']
                p = dict(letter=note['letter'].upper(), alter=alter, octave=octave)
            events.append(dict(pitch=p, duration=[duration.numerator, duration.denominator]))
        voices.append(events)
        pos = staff.end()
    if not voices:
        raise ValueError('expected at least one staff')
    return dict(version=1, voices=voices)
