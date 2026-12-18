import argparse
from pathlib import Path
from xml.etree import ElementTree

from Services.Composer import (Chord, Note, Plan, Rest, bass_on_root, chord_tone_on_downbeat,
                               current, exchange, expand_ensemble, read_project, solve, verify_plan, write_project)
from Services.IO.musicxml import read_with_part_meters


THEME = (72, 74, 76, 77, 76, 72, 74, 76, 71, 72, 67, 72)
CHORDS = ('I', 'IV', 'V', 'I')
STRINGS = {'violin1': (60, 81), 'violin2': (55, 74), 'viola': (48, 67), 'cello': (36, 60)}
WINDS = {'flute1': ['flute'], 'oboe': ['oboe'], 'clarinet1': ['clarinet_bb'], 'bassoon': ['bassoon']}
ORCHESTRA = {'flute2': ['flute'], 'clarinet2': ['clarinet_bb'], 'horn1': ['horn_f'],
             'horn2': ['horn_f'], 'trumpet': ['trumpet_bb'], 'trombone': ['trombone'],
             'tuba': ['tuba'], 'contrabass': [dict(instrument='double_bass', technique='pizzicato')]}


def quartet(theme, tempo):
    plan = Plan(key='C major', meter=(4, 4), sections=[('call', 2), ('answer', 2)], parts=STRINGS)
    plan = plan.tempo(tempo).progression([(4, chord) for chord in CHORDS])
    melody = [Note(p, d) for p, d in zip(theme, (1, 1, 2) * 3 + (1, 1, 1), strict=True)]
    plan = plan.line('violin1', [*melody, Rest()]).lock('violin1', ['pitch', 'onset', 'duration', 'rest'])
    plan = plan.line('violin2', [Note(k, 2) for k in (64, 67, 65, 69, 67, 62, 64, 60)])
    plan = plan.line('viola', [Note(k, 4) for k in (55, 57, 59, 60)])
    plan = plan.line('cello', [Note(k, 4) for k in (48, 53, 55, 48)])
    plan = plan.require(bass_on_root('cello')).require(chord_tone_on_downbeat('violin1'))
    return plan.ensemble({'violin1': 'violin', 'violin2': 'violin', 'viola': 'viola', 'cello': 'cello'})


def response(chords, degrees):
    if len(degrees) != 2 or not set(degrees) <= {1, 2, 3}:
        raise ValueError('expected two triad degrees')
    line = []
    for symbol in chords:
        tones = Chord(symbol).tones('C major')
        line.extend([Rest(2), *(Note(60 + tones[n-1]) for n in degrees)])
    return line


def expand(project, choices, seed, **material):
    version = current(project)
    frozen = version['spec']['generator']
    result, report = expand_ensemble(Plan.restore(frozen['plan']), version['score'], frozen['harmony'],
                                     choices, seed=seed, **material)
    if result is None:
        raise ValueError(f"{report['status']}: {report['attempts']}")
    return result.select(result.candidates[0]).commit()


def run(seed, *, theme=THEME, tempo=108, answer=(3, 1)):
    result = solve(quartet(theme, tempo), seed=seed, max_solutions=1)
    if not result.feasible:
        raise ValueError(f"quartet: {result.record['status']}")
    strings = result.select(result.candidates[0]).commit()
    chamber = expand(strings, WINDS, seed, doublings={'flute1': ('violin1', 1), 'clarinet1': ('viola', 0)},
                     lines={'oboe': response(CHORDS, (2, 1)),
                            'bassoon': [e for k in (55, 60, 62, 55) for e in (Note(k, 3), Rest())]})
    orchestra = expand(chamber, ORCHESTRA, seed,
                       doublings={'flute2': ('oboe', 1), 'clarinet2': ('bassoon', 1),
                                  'horn1': ('viola', 0), 'contrabass': ('cello', -1)},
                       replacements={'oboe': response(CHORDS, answer)},
                       lines={'horn2': [Note(60, 3), Rest(), Rest(4), Note(62, 3), Rest(), Rest(4)],
                              'trumpet': [Rest(4), Note(65), Note(69), Note(72, 2), Rest(4), Note(72, 3), Rest()],
                              'trombone': [e for k in (52, 57, 59, 52) for e in (Rest(), Note(k, 2), Rest())],
                              'tuba': [e for k in (36, 41, 43, 36) for e in (Note(k, 2), Rest(2))]})
    return {'quartet': strings, 'chamber': chamber, 'orchestra': orchestra}


def verify_musicxml(path, version):
    data = path.read_bytes()
    try:
        score, _ = read_with_part_meters(data)
    except (ElementTree.ParseError, ValueError) as error:
        raise ValueError(f'{path.name}: {error}') from error
    root = ElementTree.fromstring(data)
    labels = root.findall('part-list/score-part/part-name')
    parts = root.findall('part')
    expected = version['score']['voices']
    instruments = version['spec']['instruments']
    if len(parts) != len(expected) or len(score['voices']) != len(expected):
        raise ValueError(f'{path.name}: unexpected part or voice count')
    for label, part, instrument, line, decoded in zip(labels, parts, instruments, expected, score['voices'], strict=True):
        location = f"{path.name} {part.get('id')} {instrument['name']}"
        if label.text != instrument['name']:
            raise ValueError(f'{location}: instrument mismatch')
        shift = instrument['written_shift']
        transposes = part.findall('measure/attributes/transpose')
        if len(transposes) != int(shift != 0):
            raise ValueError(f'{location}: unexpected transposition declaration')
        if shift:
            transpose = part.find('measure[1]/attributes/transpose')
            if transpose is None:
                raise ValueError(f'{location}: missing initial transposition')
            semitones = int(transpose.findtext('chromatic', '0'))
            octaves = int(transpose.findtext('octave-change', '0'))
            if semitones + 12 * octaves != -shift:
                raise ValueError(f'{location}: transposition mismatch')
        if len(decoded) != len(line):
            raise ValueError(f'{location}: event count mismatch')
        for index, (event, actual) in enumerate(zip(line, decoded, strict=True), 1):
            for field in ('pitch', 'duration'):
                if actual[field] != event[field]:
                    raise ValueError(f'{location} event {index}: {field} mismatch')


def write_musicxml(path, version):
    path.write_bytes(exchange(version, 'musicxml')[0])
    verify_musicxml(path, version)


def individual_parts(version):
    spec = version['spec']
    names = spec['generator']['plan']['names']
    for name, voice, instrument in zip(names, version['score']['voices'], spec['instruments'], strict=True):
        yield name, dict(score=dict(version=1, voices=[voice]), spec=dict(rules=spec['rules'], instruments=[instrument]))


def export(projects, folder):
    folder.mkdir(parents=True, exist_ok=True)
    for stage, project in projects.items():
        path = folder / f'{stage}.json'
        write_project(project, path)
        version = current(read_project(path))
        score, spec = version['score'], version['spec']
        frozen = spec['generator']
        plan = Plan.restore(frozen['plan'])
        if verify_plan(plan, score, frozen['harmony']) != frozen['evidence']:
            raise ValueError('score verification failed: ' + stage)
        write_musicxml(folder / f'{stage}.musicxml', version)
    for name, part in individual_parts(current(projects['orchestra'])):
        write_musicxml(folder / f'{name}.musicxml', part)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--theme', type=int, nargs=12, default=THEME)
    parser.add_argument('--answer', type=int, nargs=2, default=(3, 1))
    parser.add_argument('--tempo', type=int, default=108)
    args = parser.parse_args()
    try:
        export(run(args.seed, theme=args.theme, tempo=args.tempo, answer=args.answer), args.folder)
    except ValueError as error:
        parser.error(str(error))
