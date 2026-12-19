"""M4 双向 MusicXML 对照。时间以八分音符为单位，每小节 8 个单位。"""

import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path


def cases():
    for key, start, tail in product(range(60, 72), (0, 1, 2, 4, 6), (1, 2, 4, 6)):
        upper = [(None, 0, start)] if start else []
        upper.extend([(key, start, 16 + tail), (key, 16 + tail, 24)])
        entry = 8 if key % 2 == 0 else 10
        lower = [(None, 0, entry), (key, entry, 18), (key + 7, 18, 24)]
        yield [upper, lower]


def composer_xml(rows):
    from Services.Composer import Note, Plan, Rest, current, exchange, solve

    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'a': (48, 84), 'b': (48, 84)})
    for name, row in zip(('a', 'b'), rows, strict=True):
        events = []
        for key, start, end in row:
            length = Fraction(end - start, 2)
            events.append(Rest(length) if key is None else Note(key, length))
        plan = plan.line(name, events)
    result = solve(plan, max_solutions=1)
    version = current(result.select(result.candidates[0]).commit())
    return exchange(version, 'musicxml')


def music21_xml(rows):
    import music21 as m21

    part = m21.stream.Part()
    part.append(m21.meter.TimeSignature('4/4'))
    for index, row in enumerate(rows):
        voice = m21.stream.Voice(id=index)
        for key, start, end in row:
            event = m21.note.Rest() if key is None else m21.note.Note(key)
            event.quarterLength = Fraction(end - start, 2)
            voice.insert(Fraction(start, 2), event)
        part.insert(0, voice)
    return m21.musicxml.m21ToXml.GeneralObjectExporter(m21.stream.Score([part])).parse()


def segments(rows):
    result = []
    for row in rows:
        events = []
        for key, start, end in row:
            cuts = [start, *(b for b in (8, 16) if start < b < end), end]
            for a, b in zip(cuts, cuts[1:]):
                tie = None
                if key is not None and len(cuts) > 2:
                    tie = 'start' if a == start else 'stop' if b == end else 'continue'
                events.append((key, a, b, tie))
        result.append(events)
    return result


def music21_rows(score):
    import music21 as m21

    tracks = {}
    for part_index, part in enumerate(score.parts):
        for event in part.recurse().notesAndRests:
            voice = event.activeSite.id if isinstance(event.activeSite, m21.stream.Voice) else None
            start = 2 * Fraction(event.getOffsetInHierarchy(score))
            end = start + 2 * Fraction(event.quarterLength)
            key = None if event.isRest else event.pitch.midi
            tie = event.tie.type if event.tie else None
            tracks.setdefault((part_index, voice), []).append((key, start, end, tie))
    return list(tracks.values())


def composer_rows(data):
    from Services.Composer.composer import decode_score

    tracks = []
    for voice in decode_score(data, 'musicxml')['voices']:
        events = []
        start = 0
        for event in voice:
            p = event['pitch']
            key = None if p is None else 12 * (p['octave'] + 1) + 'C D EF G A B'.index(p['letter']) + p['alter']
            end = start + 2 * Fraction(*event['duration'])
            events.append((key, start, end))
            start = end
        tracks.append(events)
    return tracks


def check(rows):
    import music21 as m21

    source = segments(rows)
    merged = []
    for row, fragments in zip(rows, source, strict=True):
        rests = [(k, a, b) for k, a, b, _ in fragments if k is None]
        merged.append(rests + [event for event in row if event[0] is not None])
    composer, report = composer_xml(rows)
    checks = {}
    for engine, data in [('composer', composer), ('music21', music21_xml(rows))]:
        parsed = m21.converter.parseData(data, format='musicxml')
        actual = music21_rows(parsed)
        decoded = composer_rows(data)
        if actual != source or decoded != merged:
            raise ValueError((engine, rows, source, actual, merged, decoded))
        stripped = music21_rows(parsed.stripTies())
        separated = music21_rows(parsed.voicesToParts().stripTies()) if engine == 'music21' else stripped
        expected = [[(*event, None) for event in row] for row in merged]
        if separated != expected:
            raise ValueError((engine, 'per-voice stripTies', expected, separated))
        checks[engine] = dict(music21_segments=actual, composer_events=decoded,
                              music21_per_voice=separated, music21_strip_ties=stripped,
                              strip_matches=stripped == expected)
    split = merged != rows
    return dict(input=rows, routes=checks, losses=report['losses'], rest_split=split,
                missing_rest_loss=split and 'rest_segmentation' not in report['losses'])


def main():
    import music21 as m21

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    records = [check(rows) for rows in cases()]
    summary = dict(music21=m21.VERSION_STR, cases=len(records),
                   rest_splits=sum(r['rest_split'] for r in records),
                   missing_rest_loss=sum(r['missing_rest_loss'] for r in records),
                   false_rest_loss=sum(not r['rest_split'] and 'rest_segmentation' in r['losses'] for r in records),
                   strip_matches={name: sum(r['routes'][name]['strip_matches'] for r in records)
                                  for name in ('composer', 'music21')})
    args.output.write_text(json.dumps(dict(summary=summary, records=records), default=str) + '\n', encoding='utf-8')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
