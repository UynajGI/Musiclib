"""将各声部写成 MIDI。读回时给出每次发声的键号、起止 tick 和文件的计时精度。"""

from io import BytesIO

from mido import Message, MetaMessage, MidiFile, MidiTrack

PPQN = 480
CHANNELS = [channel for channel in range(16) if channel != 9]
SEMITONES = dict(zip('CDEFGAB', (0, 2, 4, 5, 7, 9, 11)))
MAX_DELTA = 0x0fffffff


def write(score):
    voices = score['voices']
    if not 1 <= len(voices) <= len(CHANNELS):
        raise ValueError('MIDI subset requires 1..15 pitched voices')
    midi = MidiFile(type=1, ticks_per_beat=PPQN)
    for channel, events in zip(CHANNELS, voices):
        track = MidiTrack()
        midi.tracks.append(track)
        silence = 0
        for event in events:
            n, d = event['duration']
            ticks, remainder = divmod(n * PPQN, d)
            if remainder or ticks == 0:
                raise ValueError('MIDI duration must be a positive whole number of ticks at PPQN 480')
            p = event['pitch']
            if p is None:
                silence += ticks
            else:
                key = 12 * (p['octave'] + 1) + SEMITONES[p['letter']] + p['alter']
                if not 0 <= key <= 127:
                    raise ValueError('MIDI key outside 0..127')
                if ticks > MAX_DELTA:
                    raise ValueError('MIDI note duration exceeds the SMF delta-time limit')
                track.append(Message('note_on', channel=channel, note=key, velocity=64, time=silence))
                track.append(Message('note_off', channel=channel, note=key, time=ticks))
                silence = 0
            if silence > MAX_DELTA:
                raise ValueError('MIDI rest exceeds the SMF delta-time limit')
        track.append(MetaMessage('end_of_track', time=silence))
    output = BytesIO()
    midi.save(file=output)
    return output.getvalue()


def read(data):
    source = BytesIO(data)
    midi = MidiFile(file=source)
    if midi.type not in (0, 1) or midi.ticks_per_beat != PPQN:
        raise ValueError('expected synchronous MIDI with PPQN 480')
    if not 1 <= len(midi.tracks) <= len(CHANNELS) or (midi.type == 0 and len(midi.tracks) != 1):
        raise ValueError('unsupported MIDI track count')
    if source.tell() != len(data):
        raise ValueError('trailing bytes after MIDI tracks')
    notes = []
    tracks = []
    channels = set()
    tempo_seen = False
    for track_index, track in enumerate(midi.tracks):
        active = None
        channel = None
        tick = 0
        if not track or track[-1].type != 'end_of_track':
            raise ValueError('expected a final end_of_track')
        for index, message in enumerate(track):
            if not 0 <= message.time <= MAX_DELTA:
                raise ValueError('invalid MIDI delta time')
            tick += message.time
            if message.type == 'end_of_track' and index == len(track) - 1:
                break
            if message.type == 'set_tempo':
                if track_index != 0 or tick != 0 or tempo_seen or message.tempo <= 0:
                    raise ValueError('tempo change is only supported once at tick zero in the first track')
                tempo_seen = True
                continue
            if message.type not in ('note_on', 'note_off') or message.channel == 9:
                raise ValueError(f'unsupported MIDI message or percussion channel: {message.type}')
            if channel is None:
                channel = message.channel
                if channel in channels:
                    raise ValueError('expected a distinct MIDI channel per sounding track')
                channels.add(channel)
            if message.channel != channel:
                raise ValueError('channel change within track')
            if message.type == 'note_on' and message.velocity > 0:
                if active is not None:
                    raise ValueError('overlapping notes within a MIDI track')
                active = (message.note, tick)
            else:
                if active is None or active[0] != message.note or active[1] == tick:
                    raise ValueError('unmatched or zero-duration MIDI note')
                notes.append(dict(track=track_index, channel=message.channel,
                                  key=active[0], start=active[1], end=tick))
                active = None
        if active is not None:
            raise ValueError('unterminated MIDI note')
        tracks.append(dict(track=track_index, channel=channel, end_tick=tick))
    notes.sort(key=lambda n: (n['start'], n['key'], n['end'], n['track']))
    return dict(ppqn=PPQN, tracks=tracks, notes=notes)
