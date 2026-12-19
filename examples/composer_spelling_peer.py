import argparse
import json
from pathlib import Path
import platform
import random
from time import perf_counter_ns
from xml.etree import ElementTree as ET

from examples.composer_peers import digest, summarize


INSTRUMENTS = {
    'piano': ('Piano', 0, 0),
    'clarinet_bb': ('Clarinet', 1, 2),
    'trumpet_bb': ('Trumpet', 1, 2),
    'horn_f': ('Horn', 4, 7),
    'bass': ('Contrabass', 7, 12),
}
NATURALS = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
STAFF = [(letter, octave) for octave in range(10) for letter in NATURALS]
ENGINES = ('musiclib', 'music21')


def inputs(seed):
    rng = random.Random(seed)
    name = tuple(INSTRUMENTS)[seed % len(INSTRUMENTS)]
    octave = 3 if name == 'bass' else 4
    pairs = [('B', 1, 'C', 0), ('B', 0, 'C', -1), ('C', 1, 'D', -1),
             ('E', 1, 'F', 0), ('E', 0, 'F', -1), ('F', 1, 'G', -1),
             ('G', 1, 'A', -1), rng.choice([('A', 1, 'B', -1), ('D', 1, 'E', -1)])]
    rng.shuffle(pairs)
    notes = []
    for i, (a, x, b, y) in enumerate(pairs):
        low = octave - int(a == 'B')
        notes.append([a, x, low, 1] if i % 2 else [b, y, octave, -1])
    return dict(seed=seed, instrument=name, notes=notes)


def expected(case):
    _, steps, semitones = INSTRUMENTS[case['instrument']]
    written, concert = [], []
    for letter, alter, octave, direction in case['notes']:
        midi = 12 * (octave + 1) + NATURALS[letter] + alter
        source = STAFF.index((letter, octave))
        for index in (source, source + direction):
            for line, position, key in ((concert, index, midi), (written, index + steps, midi + semitones)):
                name, register = STAFF[position]
                line.append([name, key - 12 * (register + 1) - NATURALS[name], register])
    return dict(written=written, sounding=concert, to_sounding=-semitones, diatonic=-steps)


def symbolic_spelling(case):
    from Services.Composer.ensemble import _MODELS
    from Services.Composer.spelling import enharmonic
    from Services.IO.musicxml import transpose_pitch, written_interval

    shift = _MODELS[case['instrument']]['written_shift']
    octaves, steps, _ = written_interval(shift)
    steps += 7 * octaves
    written, sounding = [], []
    for letter, alter, octave, direction in case['notes']:
        source = dict(letter=letter, alter=alter, octave=octave)
        for pitch in (source, enharmonic(source, direction=direction)):
            note = transpose_pitch(pitch, steps, shift)
            original = transpose_pitch(note, -steps, -shift)
            written.append([note['letter'], note['alter'], note['octave']])
            sounding.append([original['letter'], original['alter'], original['octave']])
    return dict(written=written, sounding=sounding, to_sounding=-shift, diatonic=-steps)


def musiclib_renderer():
    from Services.Composer import Plan, build_score, exchange
    from Services.Composer.composer import decode_score
    from Services.Composer.spelling import enharmonic

    def render(case):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 4)], parts={'x': (48, 72)})
        assignment = dict(instrument='piano', hand='right') if case['instrument'] == 'piano' else case['instrument']
        model = plan.ensemble({'x': assignment}).data['ensemble']['x']['model']
        line = []
        for letter, alter, octave, direction in case['notes']:
            pitch = dict(letter=letter, alter=alter, octave=octave)
            line.extend([pitch, enharmonic(pitch, direction=direction)])
        score = build_score([line])
        raw, _ = exchange(dict(score=score, spec=dict(rules=[], instruments=[model])), 'musicxml')
        part = ET.fromstring(raw).find('part')
        shift = part.find('measure/attributes/transpose')
        octaves = 0 if shift is None else int(shift.findtext('octave-change', '0'))
        semitones = 0 if shift is None else int(shift.findtext('chromatic')) + 12 * octaves
        steps = 0 if shift is None else int(shift.findtext('diatonic')) + 7 * octaves
        written = [[p.findtext('step'), int(p.findtext('alter', '0')), int(p.findtext('octave'))]
                   for p in part.findall('measure/note/pitch')]
        voice, = decode_score(raw, 'musicxml')['voices']
        sounding = [[p['letter'], p['alter'], p['octave']] for p in (event['pitch'] for event in voice)]
        return dict(written=written, sounding=sounding, to_sounding=semitones, diatonic=steps)
    return render


def music21_renderer():
    from music21 import instrument, note, pitch, stream

    def spell(part):
        return [[p.step, p.accidental.alter if p.accidental else 0, p.octave] for p in part.pitches]

    def render(case):
        part = stream.Part()
        part.atSoundingPitch = True
        part.insert(0, getattr(instrument, INSTRUMENTS[case['instrument']][0])())
        for letter, alter, octave, direction in case['notes']:
            source = pitch.Pitch(step=letter, accidental=alter, octave=octave)
            partner = source.getHigherEnharmonic() if direction == 1 else source.getLowerEnharmonic()
            part.append([note.Note(source), note.Note(partner)])
        written = part.toWrittenPitch()
        interval = written.getInstrument().transposition
        sounding = written.toSoundingPitch()
        return dict(written=spell(written), sounding=spell(sounding), to_sounding=interval.semitones if interval else 0,
                    diatonic=interval.generic.staffDistance if interval else 0)
    return render


def run(engine, start, count):
    import resource
    if engine == 'music21':
        from importlib.metadata import version
        release = version('music21')
        render = music21_renderer()
    else:
        release = next(line.split('"')[1] for line in (Path(__file__).resolve().parents[1] / 'pyproject.toml')
                       .read_text().splitlines() if line.startswith('version = '))
        render = symbolic_spelling
        exchange = musiclib_renderer()
    rows = []
    for seed in range(start, start + count):
        case = inputs(seed)
        t = perf_counter_ns()
        try:
            result = render(case)
            row = dict(elapsed_ns=perf_counter_ns() - t, output=result, passed=result == expected(case))
        except Exception as error:
            row = dict(elapsed_ns=perf_counter_ns() - t, error=repr(error), passed=False)
        rows.append(dict(case=case, **row))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if engine == 'musiclib':
        for row in rows:
            if 'error' in row:
                continue
            t = perf_counter_ns()
            try:
                row['xml_output'] = exchange(row['case'])
                row['xml_ns'] = perf_counter_ns() - t
                row['passed'] = row['passed'] and row['output'] == row['xml_output']
            except Exception as error:
                row.update(xml_ns=perf_counter_ns() - t, passed=False, error=repr(error))
    return dict(task='spelling', engine=engine, version=release, python=platform.python_version(),
                start=start, count=count, rows=rows, timing='symbolic_spelling', peak_rss=peak)


def compare(reports, start, count):
    for engine, report in zip(ENGINES, reports, strict=True):
        if report.get('timing') != 'symbolic_spelling':
            raise ValueError('incompatible spelling timing')
        if (report['task'], report['engine'], report['start'], report['count']) != ('spelling', engine, start, count):
            raise ValueError('mismatched spelling report')
        for seed, row in zip(range(start, start + count), report['rows'], strict=True):
            case = inputs(seed)
            valid = row.get('output') == expected(case)
            if engine == 'musiclib' and 'output' in row:
                if type(row.get('xml_ns')) is not int or row['xml_ns'] < 0:
                    raise ValueError('invalid MusicXML duration')
                valid = valid and row.get('xml_output') == row['output']
            if (row['case'] != case or row['passed'] is not valid
                    or type(row['elapsed_ns']) is not int or row['elapsed_ns'] < 0):
                raise ValueError(f'invalid spelling witness at {seed}')
    pairs = [dict(seed=a['case']['seed'], passed=a['passed'] and b['passed'], delta_ns=a['elapsed_ns'] - b['elapsed_ns'])
             for a, b in zip(reports[0]['rows'], reports[1]['rows'], strict=True)]
    return dict(task='spelling', hashes=list(map(digest, reports)), summary=list(map(summarize, reports)), pairs=pairs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('engine', choices=(*ENGINES, 'compare'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reports', type=Path, nargs=2)
    parser.add_argument('--start', type=int, default=700)
    parser.add_argument('--count', type=int, default=240)
    args = parser.parse_args()
    if args.count < 1 or (args.engine == 'compare') != bool(args.reports):
        parser.error('positive count and exactly two reports for comparison required')
    result = (compare([json.loads(path.read_bytes()) for path in args.reports], args.start, args.count)
              if args.reports else run(args.engine, args.start, args.count))
    with args.output.open('x', encoding='utf-8') as output:
        json.dump(result, output, separators=(',', ':'))
    summary = result['summary'] if args.reports else [summarize(result)]
    print(json.dumps(summary))
    return int(any(s['passed'] != s['count'] for s in summary))


if __name__ == '__main__':
    raise SystemExit(main())
