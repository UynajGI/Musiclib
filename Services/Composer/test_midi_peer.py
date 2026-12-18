from importlib.util import find_spec
from io import BytesIO
import unittest

from Services.Composer.composer import decode_score, export_score

if find_spec('mido'):
    import mido


@unittest.skipUnless(find_spec('mido'), 'requires mido')
class MidiTracks(unittest.TestCase):
    def test_unison_across_ports_and_silent_track(self):
        note = dict(id='note', pitch=dict(letter='D', alter=-1, octave=4), duration=[3, 2])
        voices = [[dict(note, id=f'n{i}')] for i in range(16)]
        voices.append([dict(id='rest', pitch=None, duration=[3, 2])])
        data = export_score(dict(version=1, voices=voices), 'midi')
        midi = mido.MidiFile(file=BytesIO(data))
        routes = []
        for track in midi.tracks[:-1]:
            port, = [m.port for m in track if m.type == 'midi_port']
            on, = [m for m in track if m.type == 'note_on' and m.velocity]
            self.assertEqual(on.note, 61)
            routes.append((port, on.channel))
        self.assertEqual(routes, [(0, c) for c in range(16) if c != 9] + [(1, 0)])
        decoded = decode_score(data, 'midi')['voices']
        self.assertEqual(len(decoded), 17)
        for i, (event,) in enumerate(decoded):
            self.assertEqual(event['source']['track'], i)
            self.assertEqual(event['duration'], [720, 480])
            self.assertEqual(event['pitch'] is None, i == 16)

    def test_reject_overlapping_notes_in_one_track(self):
        for second in (60, 64):
            with self.subTest(second=second):
                midi = mido.MidiFile(type=0, ticks_per_beat=480)
                track = midi.add_track()
                track.append(mido.Message('note_on', note=60, time=0))
                track.append(mido.Message('note_on', note=second, time=120))
                track.append(mido.Message('note_off', note=60, time=120))
                track.append(mido.Message('note_off', note=second, time=120))
                buffer = BytesIO()
                midi.save(file=buffer)
                with self.assertRaisesRegex(ValueError, 'overlapping'):
                    decode_score(buffer.getvalue(), 'midi')

    @unittest.skipUnless(find_spec('music21'), 'requires music21')
    def test_cross_read_unison_rearticulation_and_rests(self):
        from examples.composer_midi_peer import check, midi_cases
        record = check(next(midi_cases()))
        routes = record['routes']
        source = routes['composer']
        self.assertEqual(source['tracks'][0]['notes'], [(60, 0, 17), (60, 17, 24)])
        self.assertEqual(source['composer_rests'][2], [(6, 10), (17, 24)])
        self.assertIn('rest_segmentation', record['losses'])
        self.assertEqual(source['composer_ends'], [24] * 4)
        self.assertEqual(source['music21_ends'], [24] * 4)
        self.assertEqual(routes['music21']['composer_ends'], [24, 24, 17, 24])
        self.assertEqual(routes['music21_delay']['composer_ends'], [26, 26, 19, 26])
