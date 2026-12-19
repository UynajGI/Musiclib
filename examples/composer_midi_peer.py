import argparse
from fractions import Fraction
from io import BytesIO
import json
from pathlib import Path

from examples.composer_tie_peer import cases


def midi_cases():
    for upper, lower in cases():
        key, _, end = upper[-2]
        third = [(key - 12, 0, 6), (None, 6, 8), (None, 8, 10), (key, 10, end)]
        if end < 24:
            third.append((None, end, 24))
        yield [upper, lower, third, [(key - 7, 0, 24)]]


def composer(rows):
    from Services.Composer import Note, Plan, Rest, current, exchange, solve

    parts = {f'v{i}': (36, 84) for i in range(len(rows))}
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts=parts)
    for name, row in zip(parts, rows, strict=True):
        events = []
        for key, a, b in row:
            duration = Fraction(b - a, 2)
            events.append(Rest(duration) if key is None else Note(key, duration))
        plan = plan.line(name, events)
    result = solve(plan, max_solutions=1)
    version = current(result.select(result.candidates[0]).commit())
    return exchange(version, 'midi')


def composer_score(rows):
    from Services.Composer import build_score

    score = build_score([[dict(pitch=key, duration=[b - a, 2]) for key, a, b in row] for row in rows])
    return score, [dict(program=i) for i in range(len(rows))]


def music21_score(rows):
    import music21 as m21

    score = m21.stream.Score()
    for i, row in enumerate(rows):
        part = m21.stream.Part()
        instrument = m21.instrument.Piano()
        instrument.midiProgram = i
        instrument.midiChannel = i
        part.insert(0, instrument)
        for key, a, b in row:
            event = m21.note.Rest() if key is None else m21.note.Note(key)
            event.quarterLength = Fraction(b - a, 2)
            part.insert(Fraction(a, 2), event)
        score.insert(0, part)
    return score


def music21(rows, delay):
    import music21 as m21

    return m21.midi.translate.streamToMidiFile(music21_score(rows), addEndDelay=delay).writestr()


def wire(data):
    import mido

    midi = mido.MidiFile(file=BytesIO(data))
    tracks = []
    routes = set()
    for index, track in enumerate(midi.tracks):
        time = 0
        events = []
        ports = set()
        active = None
        port = 0
        for msg in track:
            time += Fraction(2 * msg.time, midi.ticks_per_beat)
            if msg.type == 'midi_port':
                port = msg.port
            if msg.type not in ('note_on', 'note_off'):
                continue
            ports.add((port, msg.channel))
            if msg.type == 'note_on' and msg.velocity:
                if active is not None:
                    raise ValueError('overlap within one track')
                active = msg.note, time
            else:
                if not active or active[0] != msg.note or time <= active[1]:
                    raise ValueError('unmatched note-off')
                events.append((*active, time))
                active = None
        if active or track[-1].type != 'end_of_track':
            raise ValueError('unterminated MIDI track')
        if not events:
            continue
        if len(ports) != 1 or ports & routes or (port, 9) in ports:
            raise ValueError(('invalid channel assignment', index, ports))
        routes.update(ports)
        tracks.append(dict(track=index, route=ports.pop(), notes=events, end=time))
    return midi.ticks_per_beat, tracks


def composer_read(data):
    from Services.Composer.composer import decode_score

    notes, ends, rests = [], [], []
    for voice in decode_score(data, 'midi')['voices']:
        time = 0
        row, gaps = [], []
        for event in voice:
            end = time + 2 * Fraction(*event['duration'])
            pitch = event['pitch']
            if pitch:
                key = 12 * (pitch['octave'] + 1) + 'C D EF G A B'.index(pitch['letter']) + pitch['alter']
                row.append((key, time, end))
            else:
                gaps.append((time, end))
            time = end
        notes.append(row)
        rests.append(gaps)
        ends.append(time)
    return notes, ends, rests


def music21_read(data):
    import music21 as m21

    midi = m21.midi.MidiFile()
    midi.readstr(data)
    score = m21.midi.translate.midiFileToStream(midi, quantizePost=False)
    notes, ends = [], []
    for part in score.parts:
        row = []
        for event in part.stripTies().flatten().notes:
            start = 2 * Fraction(event.offset)
            row.append((event.pitch.midi, start, start + 2 * Fraction(event.quarterLength)))
        notes.append(row)
        ends.append(2 * Fraction(part.highestTime))
    return notes, ends


def check(rows):
    expected = [[e for e in row if e[0] is not None] for row in rows]
    original_ends = [row[-1][2] for row in rows]
    merged_rests = []
    for notes, end in zip(expected, original_ends, strict=True):
        boundaries = [0, *(t for _, a, b in notes for t in (a, b)), end]
        merged_rests.append([(a, b) for a, b in zip(boundaries[::2], boundaries[1::2], strict=True) if a < b])
    exported, report = composer(rows)
    routes = {}
    for name, data in [('composer', exported), ('music21', music21(rows, False)),
                       ('music21_delay', music21(rows, True))]:
        ppqn, tracks = wire(data)
        raw = [track['notes'] for track in tracks]
        ends = [track['end'] for track in tracks]
        decoded, composer_ends, gaps = composer_read(data)
        parsed, music21_ends = music21_read(data)
        if raw != expected or decoded != expected or parsed != expected or composer_ends != ends:
            raise ValueError((name, expected, raw, decoded, parsed, ends, composer_ends))
        if name == 'composer':
            if ends != original_ends or gaps != merged_rests or 'rest_segmentation' not in report['losses']:
                raise ValueError(('unexpected MIDI loss', ends, gaps, report))
        routes[name] = dict(ppqn=ppqn, tracks=tracks, composer_ends=composer_ends, composer_rests=gaps,
                            music21_ends=music21_ends, end_matches=ends == original_ends,
                            music21_end_matches=music21_ends == original_ends)
    return dict(input=rows, routes=routes, losses=report['losses'])


def main():
    import music21 as m21

    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    records = [check(rows) for rows in midi_cases()]
    summary = dict(music21_version=m21.VERSION_STR, cases=len(records), time_unit='eighth',
                   voices=sum(len(r['input']) for r in records),
                   notes=sum(k is not None for r in records for row in r['input'] for k, _, _ in row))
    for name in records[0]['routes']:
        summary[name] = {key: sum(r['routes'][name][key] for r in records)
                         for key in ('end_matches', 'music21_end_matches')}
    with args.output.open('x', encoding='utf-8') as output:
        json.dump(dict(summary=summary, records=records), output, default=str, separators=(',', ':'))
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
