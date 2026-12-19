from bisect import bisect_right
from fractions import Fraction
from io import BytesIO

from . import composer as c
from .ensemble import performance_times
from .generator_plan import Plan, pair, q


_PPQN = 9600


def _ticks(data, times):
    changes = [(0, data['bpm']), *data['performance']['tempi']]
    tempo: list[tuple[int, int]] = []
    seconds: list[Fraction] = []
    for beat, bpm in changes:
        micros = round(Fraction(60000000, bpm))
        if not 1 <= micros <= 0xffffff:
            raise ValueError('tempo outside MIDI range')
        t = times[q(beat)]
        if tempo:
            previous, rate = tempo[-1]
            tick = previous + round((t - seconds[-1]) * 1000000 * _PPQN / rate)
            if tick <= previous:
                raise ValueError('tempo changes too close for MIDI resolution')
            seconds.append(seconds[-1] + Fraction((tick - previous) * rate, 1000000 * _PPQN))
        else:
            tick = 0
            seconds.append(Fraction(0))
        tempo.append((tick, micros))
    ticks = {}
    errors = []
    for beat, time in times.items():
        i = bisect_right(seconds, time) - 1
        anchor, rate = tempo[i]
        delta = (time - seconds[i]) * 1000000
        offset = round(delta * _PPQN / rate)
        ticks[beat] = anchor + offset
        errors.append(abs(Fraction(offset * rate, _PPQN) - delta))
    ordered = [ticks[t] for t in sorted(ticks)]
    if any(a >= b for a, b in zip(ordered, ordered[1:])):
        raise ValueError('performance points collapse at MIDI resolution')
    return ticks, tempo, max(errors)


def _technique(data, part, instrument, channel):
    assignment = data.get('ensemble', {}).get(part) or data.get('orchestra', {}).get(part, {})
    technique = assignment.get('technique', 'ordinary')
    if technique == 'ordinary':
        return None
    name = instrument.get('name')
    strings = instrument.get('family') == 'strings' if 'family' in instrument else name in ('violin', 'viola', 'cello')
    program = 45 if channel != 9 and strings and technique == 'pizzicato' else None
    return dict(part=part, instrument=name, technique=technique, base_program=instrument['program'],
                program=program, status='mapped' if program is not None else 'unmapped')


def _program_changes(line, base, program):
    active = False
    for a, b, event in line:
        sounding = event['pitch'] is not None
        if active != sounding:
            yield a, program if sounding else base
            active = sounding
    if active:
        yield b, base


def _follow_path(data, lines, times, media):
    from .generator_structure import section_span
    if not media.get('path'):
        raise ValueError('expected a nonempty media path')
    settings = data['performance']
    rates = [(q(0), data['bpm']), *((q(t), rate) for t, rate in settings['tempi'])]
    changes: list[tuple[Fraction, int]] = []
    voices: dict[str, list[tuple[Fraction, Fraction, dict]]] = {part: [] for part in lines}
    sustain: dict[str, list[tuple[Fraction, Fraction]]] = {player: [] for player in settings.get('sustain', {})}
    clock, cues = {}, []
    beat = q(0)
    for index, step in enumerate(media['path']):
        a, b = section_span(data, step['section'])
        shift = beat - a
        offset = q(step['start']) - times[a]
        for t, seconds in times.items():
            if a <= t <= b:
                clock[t + shift] = seconds + offset
        for i, (t, rate) in enumerate(rates):
            if t >= b:
                break
            if i + 1 < len(rates) and rates[i + 1][0] <= a:
                continue
            if not changes or changes[-1][1] != rate:
                changes.append((max(a, t) + shift, rate))
        for part, line in lines.items():
            for x, y, event in line:
                if y <= a or x >= b:
                    continue
                if event['pitch'] is not None and (x < a or y > b):
                    raise ValueError(f'media path cuts an event in {part}')
                voices[part].append((max(a, x) + shift, min(b, y) + shift, event))
        for player, spans in settings.get('sustain', {}).items():
            for x, y in spans:
                start, stop = max(a, q(x)), min(b, q(y))
                if start < stop:
                    sustain[player].append((start + shift, stop + shift))
        for cue in media['cues']:
            t = q(cue['beat'])
            if a <= t < b:
                seconds = clock[t + shift]
                cues.append(dict(step=index, part=cue['part'], event=cue['event'], beat=pair(t + shift),
                                 seconds=pair(seconds), frame=pair(seconds * q(data['media']['fps']))))
        beat += b - a
    data['bpm'] = changes[0][1]
    data['performance'] = dict(settings, tempi=changes[1:], sustain=sustain)
    return voices, clock, cues


def performance_midi(version: dict, *, follow_path: bool = False) -> tuple[bytes, dict]:
    return _performance_midi(version, map_techniques=True, follow_path=follow_path)


def _performance_midi(version: dict, *, map_techniques: bool, follow_path: bool) -> tuple[bytes, dict]:
    import mido
    from .generator_proof import replay_evidence

    gen = version['spec'].get('generator')
    if not gen or 'performance' not in gen['plan']:
        raise ValueError('expected a committed Plan with performance settings')
    plan = Plan.restore(gen['plan'])
    data, score = plan.data, version['score']
    evidence, matches = replay_evidence(plan, score, gen)
    if evidence['status'] != 'passed' or not matches:
        raise ValueError('performance evidence mismatch')
    lines = {p: c._time_voice(line) for p, line in zip(data['names'], score['voices'], strict=True)}
    times = performance_times(data, lines)
    if follow_path:
        lines, times, cues = _follow_path(data, lines, times, evidence.get('media', {}))
    ticks, tempo, error = _ticks(data, times)
    midi = mido.MidiFile(type=1, ticks_per_beat=_PPQN)
    end = ticks[max(times)]
    conductor = midi.add_track()
    last = 0
    for tick, micros in tempo:
        conductor.append(mido.MetaMessage('set_tempo', tempo=micros, time=tick-last))
        last = tick
    conductor.append(mido.MetaMessage('end_of_track', time=end-last))
    routes = []
    techniques = []
    drums = 0
    velocities = {e['id']: e['velocity'] for e in evidence['performance']}
    for index, (part, instrument) in enumerate(zip(data['names'], c.instruments(version), strict=True)):
        port, channel = divmod(index, 15)
        if channel >= 9:
            channel += 1
        if instrument.get('drums') or part in data.get('drum_parts', []):
            port, channel = drums, 9
            drums += 1
        if port >= 128:
            raise ValueError('too many MIDI ports')
        track = midi.add_track()
        track.append(mido.MetaMessage('midi_port', port=port))
        if channel != 9:
            track.append(mido.Message('program_change', program=instrument['program'], channel=channel))
        events = []
        mapping = _technique(data, part, instrument, channel) if map_techniques else None
        if mapping:
            techniques.append(mapping)
            program = mapping['program']
            if program is not None and program != instrument['program']:
                for beat, value in _program_changes(lines[part], instrument['program'], program):
                    events.append((ticks[beat], 3, mido.Message('program_change', program=value, channel=channel)))
        player = data.get('ensemble', {}).get(part, {}).get('player')
        spans = data['performance'].get('sustain', {}).get(player, [])
        for a, b in spans:
            for beat, priority, value in ((a, 1, 127), (b, 0, 0)):
                events.append((ticks[q(beat)], priority, mido.Message('control_change', control=64,
                                                                     value=value, channel=channel)))
        for a, b, event in lines[part]:
            if event['pitch'] is None:
                continue
            key = c._midi_pitch(event['pitch'])
            events.append((ticks[a], 4, mido.Message('note_on', note=key, channel=channel,
                                                     velocity=velocities[event['id']])))
            events.append((ticks[b], 2, mido.Message('note_off', note=key, channel=channel, velocity=0)))
        last = 0
        for tick, _, msg in sorted(events, key=lambda item: item[:2]):
            track.append(msg.copy(time=tick-last))
            last = tick
        track.append(mido.MetaMessage('end_of_track', time=end-last))
        routes.append(dict(part=part, port=port, channel=channel, pedal_intervals=len(spans)))
    output = BytesIO()
    midi.save(file=output)
    report = dict(ppqn=_PPQN, end_tick=end, tracks=routes, max_error_us=pair(error),
                  tempo_changes=len(tempo)-1, score_sha256=evidence['score_sha256'])
    if techniques:
        report['techniques'] = techniques
    if follow_path:
        report['path'] = evidence['media']['path']
        report['path_cues'] = sorted((dict(cue, tick=ticks[q(cue['beat'])]) for cue in cues),
                                     key=lambda cue: cue['tick'])
    return output.getvalue(), report
