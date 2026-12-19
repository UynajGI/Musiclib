"""M2 巴赫四声部原谱的跨小节抽取与逆行。时间按四分音符计，保留原谱延音分段。"""

import argparse
import json
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile


def score_data(path):
    with ZipFile(path) as archive:
        manifest = ET.fromstring(archive.read('META-INF/container.xml'))
        data = archive.read(manifest.find('.//{*}rootfile').get('full-path'))
    root = ET.fromstring(data)
    parts = root.findall('part')
    if len(parts) != 4 or any(root.find('.//' + tag) is not None for tag in
                              ('chord', 'backup', 'forward', 'grace', 'transpose', 'unpitched')):
        return None
    rows = []
    lengths = []
    for part in parts:
        bars = []
        divisions = None
        for bar in part.findall('measure'):
            divisions = bar.findtext('attributes/divisions', divisions)
            events = []
            for note in bar.findall('note'):
                pitch = note.find('pitch')
                key = None
                if pitch is not None:
                    step = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[pitch.findtext('step')]
                    key = 12 * (int(pitch.findtext('octave')) + 1) + step + int(pitch.findtext('alter', '0'))
                events.append((key, Fraction(int(note.findtext('duration')), int(divisions))))
            bars.append(events)
        widths = [sum(d for _, d in events) for events in bars]
        if len(widths) < 3 or min(widths) <= 0 or lengths and widths != lengths:
            return None
        lengths = widths
        rows.append(bars)
    return data, rows, lengths


def window(rows, lengths, seed):
    size = min(len(lengths) - 1, 2 + seed % 4)
    starts = range(len(lengths) - size + 1)
    rests = {i for row in rows for i, bar in enumerate(row) if any(k is None for k, _ in bar)}
    candidates = [a for a in starts if rests.intersection(range(a, a + size))] or starts
    start = candidates[seed % len(candidates)]
    return start, start + size


def timeline(events):
    offset = Fraction(0)
    for key, duration in events:
        yield offset, offset + duration, key
        offset += duration


def reference(rows, start, stop, duration):
    excerpt = [list(timeline(e for bar in row[start:stop] for e in bar)) for row in rows]
    retrograde = [sorted((duration - b, duration - a, key) for a, b, key in line) for line in excerpt]
    return excerpt, retrograde


def composer(rows, lengths, start, stop):
    from Services.Composer import Note, Plan, Rest, transform
    from Services.Composer.generator_structure import section_events

    groups = {}
    if start:
        groups['before'] = {'intro': start}
    groups['excerpt'] = {'first': 1, 'following': stop - start - 1}
    if stop < len(lengths):
        groups['after'] = {'ending': len(lengths) - stop}
    meters = [(width.numerator, 4 * width.denominator) for width in lengths]
    plan = Plan.movements(key='C major', movements={'score': groups}, parts={p: (0, 127) for p in 'SATB'},
                          meter=meters[0], meter_changes={i: m for i, m in enumerate(meters) if i and m != meters[i-1]})
    data = plan.data
    excerpt, retrograde = [], []
    for row in rows:
        events = timeline(e for bar in row for e in bar)
        selected = section_events(data, events, 'score/excerpt')
        excerpt.append(selected)
        line = [Rest(b - a) if k is None else Note(k, b - a) for a, b, k in selected]
        reversed_line = transform(line, reverse=True)
        retrograde.append(list(timeline((getattr(e, 'pitch', None), e.duration) for e in reversed_line)))
    return excerpt, retrograde


def stream_events(part):
    return [(Fraction(e.offset), Fraction(e.offset) + Fraction(e.quarterLength),
             None if e.isRest else e.pitch.midi) for e in part.flatten().notesAndRests]


def music21(data, start, stop):
    import music21 as m21

    return extract(m21.converter.parseData(data, format='musicxml'), start, stop)


def music21_events(rows, lengths, start, stop):
    import music21 as m21

    score = m21.stream.Score()
    for row in rows:
        part = m21.stream.Part()
        for index, bar in enumerate(row):
            measure = m21.stream.Measure(number=index + 1)
            measure.append([m21.note.Rest(quarterLength=d) if k is None else m21.note.Note(k, quarterLength=d)
                            for k, d in bar])
            part.append(measure)
        score.insert(0, part)
    return extract(score, start, stop)


def extract(score, start, stop):
    import music21 as m21

    selected = score.measures(start, stop, indicesNotNumbers=True)
    excerpt, retrograde = [], []
    for part in selected.parts:
        excerpt.append(stream_events(part))
        reverse = m21.stream.Part()
        reverse.append(list(reversed(list(part.flatten().notesAndRests))))
        retrograde.append(stream_events(reverse))
    return excerpt, retrograde


def excerpts():
    import music21 as m21

    seen = set()
    for path in sorted(m21.corpus.getComposer('bach')):
        if path.suffix != '.mxl' or (parsed := score_data(path)) is None:
            continue
        data, rows, lengths = parsed
        digest = sha256(data).hexdigest()
        start, stop = window(rows, lengths, int(digest[:8], 16))
        duration = sum(lengths[start:stop])
        expected = reference(rows, start, stop, duration)
        fingerprint = tuple(map(tuple, expected[0]))
        if fingerprint in seen:
            continue
        seen.add(fingerprint)
        yield path, digest, data, rows, lengths, start, stop, duration, expected


def run():
    records = []
    for path, digest, data, rows, lengths, start, stop, duration, expected in excerpts():
        results = {'composer': composer(rows, lengths, start, stop), 'music21': music21(data, start, stop)}
        for engine, actual in results.items():
            if actual != expected:
                raise ValueError((path.name, start, stop, engine, actual, expected))
        records.append(dict(score=path.name, xml_sha256=digest, bars=[start, stop], duration=duration,
                            rests=sum(k is None for row in expected[0] for _, _, k in row),
                            events=sum(map(len, expected[0])), excerpt=expected[0], retrograde=expected[1]))
        if len(records) == 240:
            break
    if len(records) < 240 or not any(r['rests'] for r in records):
        raise ValueError('expected 240 distinct excerpts and rest coverage')
    return records


def main():
    import music21 as m21

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    records = run()
    summary = dict(music21=m21.VERSION_STR, scores=len(records), events=sum(r['events'] for r in records),
                   with_rests=sum(r['rests'] > 0 for r in records), rests=sum(r['rests'] for r in records))
    args.output.write_text(json.dumps(dict(summary=summary, records=records), default=str) + '\n', encoding='utf-8')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
