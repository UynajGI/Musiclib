"""先构建 ScoreIO，再从命令行转换谱例，核对音名、时值以及 MIDI 的键号和起止时间。"""

import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from xml.etree import ElementTree as ET

from mido import Message, MetaMessage, MidiFile, MidiTrack

CLI = Path(__file__).with_name('score_io.py').resolve()


def event(letter=None, alter=0, octave=4, duration=(1, 1)):
    pitch = dict(letter=letter, alter=alter, octave=octave) if letter else None
    return dict(pitch=pitch, duration=list(duration))


EXAMPLE = dict(version=1, voices=[
    [event('C', 1), event('D', -1)], [event(), event('G', 0, 3)],
])


class Interchange(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.dir = Path(temp.name)

    def cli(self, *args, reject=None):
        result = subprocess.run([sys.executable, str(CLI), *args], cwd=self.dir,
                                capture_output=True, encoding='utf-8')
        if reject is None:
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(reject, result.stderr)
            self.assertFalse((self.dir / args[-1]).exists())

    def load(self, name):
        return json.loads((self.dir / name).read_bytes())

    def save(self, name, value):
        (self.dir / name).write_text(json.dumps(value), encoding='utf-8')

    def test_lean_fixture_and_three_formats(self):
        self.cli('example', 'source.json')
        self.assertEqual(self.load('source.json'), EXAMPLE)

        self.cli('export', 'musicxml', 'source.json', 'score.xml')
        root = ET.parse(self.dir / 'score.xml')
        self.assertEqual(len(root.findall('part')), 2)
        self.assertEqual([len(p.findall('measure/note')) for p in root.findall('part')], [2, 2])
        self.assertEqual(len(root.findall('.//note/rest')), 1)
        pitches = [(p.findtext('step'), p.findtext('alter'), p.findtext('octave'))
                   for p in root.findall('.//note/pitch')]
        self.assertEqual(pitches, [('C', '1', '4'), ('D', '-1', '4'), ('G', '0', '3')])
        for measure in root.findall('part/measure'):
            divisions = int(measure.findtext('attributes/divisions'))
            self.assertEqual([Fraction(int(n.text), divisions) for n in measure.findall('note/duration')], [1, 1])
        self.cli('import', 'musicxml', 'score.xml', 'xml.json')
        self.assertEqual(self.load('xml.json'), EXAMPLE)

        self.cli('export', 'midi', 'source.json', 'score.mid')
        midi = MidiFile(self.dir / 'score.mid')
        self.assertEqual((midi.type, midi.ticks_per_beat), (1, 480))
        tracks = []
        for track in midi.tracks:
            tick = 0
            edges = []
            for message in track:
                tick += message.time
                if message.type in ('note_on', 'note_off'):
                    edges.append((tick, message.type, message.note))
            tracks.append(edges)
        self.assertEqual(tracks, [[(0, 'note_on', 61), (480, 'note_off', 61),
                                  (480, 'note_on', 61), (960, 'note_off', 61)],
                                 [(480, 'note_on', 55), (960, 'note_off', 55)]])
        self.cli('import', 'midi', 'score.mid', 'notes.json')
        self.assertEqual(self.load('notes.json'), dict(ppqn=480,
            tracks=[dict(track=0, channel=0, end_tick=960), dict(track=1, channel=1, end_tick=960)],
            notes=[dict(track=0, channel=0, key=61, start=0, end=480),
                   dict(track=1, channel=1, key=55, start=480, end=960),
                   dict(track=0, channel=0, key=61, start=480, end=960)]))

        self.cli('export', 'lilypond', 'source.json', 'score.ly')
        lily = (self.dir / 'score.ly').read_text('utf-8')
        self.assertIn("\\new Staff { cis'4 des'4 }", lily)
        self.assertIn('\\new Staff { r4 g4 }', lily)
        self.cli('import', 'lilypond', 'score.ly', 'lily.json')
        self.assertEqual(self.load('lily.json'), EXAMPLE)

    def test_external_xml_and_fractional_duration(self):
        (self.dir / 'external.xml').write_text('''<score-partwise version="4.0"><part-list>
          <score-part id="Solo"><part-name>Solo</part-name></score-part></part-list>
          <part id="Solo"><measure number="1"><attributes><divisions>3</divisions></attributes>
          <note><pitch><step>A</step><octave>3</octave></pitch><duration>1</duration><voice>1</voice></note>
          <note><rest/><duration>2</duration></note></measure></part></score-partwise>''', encoding='utf-8')
        self.cli('import', 'musicxml', 'external.xml', 'score.json')
        expected = dict(version=1, voices=[[event('A', 0, 3, (1, 3)), event(duration=(2, 3))]])
        self.assertEqual(self.load('score.json'), expected)
        self.cli('export', 'lilypond', 'score.json', 'score.ly')
        self.assertIn('a4*1/3 r4*2/3', (self.dir / 'score.ly').read_text('utf-8'))
        self.cli('import', 'lilypond', 'score.ly', 'readback.json')
        self.assertEqual(self.load('readback.json'), expected)

    def test_published_musicxml_sources(self):
        fixtures = CLI.parent / 'fixtures'
        for name, voices in [
            ('hello-world', [[event('C', duration=(4, 1))]]),
            ('bwv269-pickup', [[event('G')], [event('D')], [event('B', octave=3)], [event('G', octave=2)]]),
        ]:
            with self.subTest(source=name):
                self.cli('import', 'musicxml', str(fixtures / f'{name}.musicxml'), 'score.json')
                self.assertEqual(self.load('score.json'), dict(version=1, voices=voices))

    def assert_import_matches_lean_duet(self, fixture):
        self.cli('example', 'lean.json')
        self.cli('import', 'musicxml', str(fixture), 'imported.json')
        self.assertEqual(self.load('lean.json'), EXAMPLE)
        self.assertEqual(self.load('imported.json'), self.load('lean.json'))

    def test_duet_in_one_part_with_two_beat_backup(self):
        fixture = CLI.parent / 'fixtures' / 'duet-shared-part.musicxml'
        root = ET.parse(fixture).getroot()
        self.assertEqual(len(root.findall('part')), 1)
        self.assertEqual(root.findtext('part/measure/attributes/divisions'), '1')
        self.assertEqual(root.findtext('part/measure/backup/duration'), '2')
        self.assertEqual([v.text for v in root.findall('.//note/voice')], ['1', '1', '2', '2'])
        self.assert_import_matches_lean_duet(fixture)

    def test_duet_voice_one_in_two_distinct_parts(self):
        fixture = CLI.parent / 'fixtures' / 'duet-two-parts.musicxml'
        parts = ET.parse(fixture).getroot().findall('part')
        self.assertEqual([p.get('id') for p in parts], ['Upper', 'Lower'])
        self.assertEqual([[v.text for v in p.findall('.//note/voice')] for p in parts],
                         [['1', '1'], ['1', '1']])
        self.assert_import_matches_lean_duet(fixture)

    def test_tied_unison_in_shared_part(self):
        source = '''<score-partwise version="4.0"><part-list>
          <score-part id="P"><part-name>Duet</part-name></score-part></part-list><part id="P">
          <measure number="1"><attributes><divisions>1</divisions></attributes>
          <note><pitch><step>C</step><octave>4</octave></pitch><duration>4</duration>
            <tie type="start"/><voice>0</voice><notations><tied type="start"/></notations></note>
          <backup><duration>4</duration></backup>
          <note><rest measure="yes"/><duration>4</duration><voice>1</voice></note></measure>
          <measure number="2">
          <note><pitch><step>C</step><octave>4</octave></pitch><duration>1</duration>
            <tie type="stop"/><voice>0</voice><notations><tied type="stop"/></notations></note>
          <note><pitch><step>C</step><octave>4</octave></pitch><duration>3</duration><voice>0</voice></note>
          <backup><duration>4</duration></backup>
          <note><pitch><step>C</step><octave>4</octave></pitch><duration>4</duration><voice>1</voice></note>
          <barline location="right"><bar-style>light-heavy</bar-style></barline>
          </measure></part></score-partwise>'''
        path = self.dir / 'tied.xml'
        path.write_text(source, encoding='utf-8')
        self.cli('import', 'musicxml', 'tied.xml', 'score.json')
        self.assertEqual(self.load('score.json')['voices'], [
            [event('C', duration=(5, 1)), event('C', duration=(3, 1))],
            [event(duration=(4, 1)), event('C', duration=(4, 1))],
        ])
        for before, after, reason in [
            ('measure="yes"', 'measure="maybe"', 'measure rest'),
            ('</barline>', '<repeat direction="backward"/></barline>', '<barline>'),
            ('<tied type="stop"/>', '<tied type="start"/>', 'inconsistent tie'),
            ('<tie type="stop"/><voice>0', '<tie type="stop"/><voice>2', 'tie'),
        ]:
            with self.subTest(change=after):
                path.write_text(source.replace(before, after), encoding='utf-8')
                self.cli('import', 'musicxml', 'tied.xml', 'invalid.json', reject=reason)

    def test_reject_musicxml_performance_instructions(self):
        fixture = CLI.parent / 'fixtures' / 'duet-shared-part.musicxml'
        for name, parent, fragment, reason in [
            ('trill', 'part/measure/note', '<notations><ornaments><trill-mark/></ornaments></notations>', '<note>'),
            ('pedal', 'part/measure', '<direction><direction-type><pedal type="start"/></direction-type></direction>', '<measure>'),
            ('transpose', 'part/measure/attributes', '<transpose><chromatic>-2</chromatic></transpose>', '<attributes>'),
        ]:
            with self.subTest(instruction=name):
                tree = ET.parse(fixture)
                tree.find(parent).append(ET.fromstring(fragment))
                tree.write(self.dir / 'performance.xml', encoding='utf-8')
                self.cli('import', 'musicxml', 'performance.xml', 'invalid.json', reject=reason)

    def test_shared_part_voices_and_backup(self):
        # 先写上声部，再将同一游标倒回两拍，从小节开头写下声部。
        source = '''<score-partwise version="4.0"><part-list><score-part id="P">
          <part-name>Duet</part-name></score-part></part-list><part id="P"><measure number="0">
          <attributes><divisions>2</divisions></attributes>
          <note><pitch><step>C</step><alter>1</alter><octave>4</octave></pitch><duration>2</duration><voice>1</voice></note>
          <note><pitch><step>D</step><alter>-1</alter><octave>4</octave></pitch><duration>2</duration><voice>1</voice></note>
          <backup><duration>4</duration></backup><note><rest/><duration>2</duration><voice>2</voice></note>
          <note><pitch><step>G</step><octave>3</octave></pitch><duration>2</duration><voice>2</voice></note>
          </measure><measure number="1"><note><rest/><duration>2</duration><voice>2</voice></note></measure>
          </part></score-partwise>'''
        path = self.dir / 'poly.xml'
        path.write_text(source, encoding='utf-8')
        self.cli('import', 'musicxml', 'poly.xml', 'poly.json')
        expected = [EXAMPLE['voices'][0], [*EXAMPLE['voices'][1], event()]]
        self.assertEqual(self.load('poly.json'), dict(version=1, voices=expected))
        path.write_text(source.replace('<voice>2</voice>', '<voice>1</voice>'), encoding='utf-8')
        self.cli('import', 'musicxml', 'poly.xml', 'invalid.json', reject='overlapping')
        path.write_text(source.replace('<rest/>', '<rest/><tie type="start"/>', 1), encoding='utf-8')
        self.cli('import', 'musicxml', 'poly.xml', 'invalid.json', reject='unsupported children')

    def test_reject_invalid_score_and_inexact_midi(self):
        for score, reason in [
            (dict(version=2, voices=[]), 'unsupported score data version'),
            (dict(version=1, voices=[[event(duration=(1, 0))]]), 'denominator'),
            (dict(version=1, voices=[], tempo=120), 'schema'),
            (dict(version=1, voices=[[event('C', duration=(1, 7))]]), 'whole number of ticks'),
            (dict(version=1, voices=[[event('G', 1, 9)]]), 'key outside'),
        ]:
            with self.subTest(reason=reason):
                self.save('bad.json', score)
                self.cli('export', 'midi', 'bad.json', 'bad.mid', reject=reason)

    def test_reject_unsupported_notation_or_midi(self):
        (self.dir / 'bad.xml').write_text('''<score-partwise version="4.0"><part-list>
           <score-part id="P"><part-name>P</part-name></score-part></part-list><part id="P">
           <measure number="1"><attributes><divisions>1</divisions></attributes><backup>
           <duration>1</duration></backup></measure></part></score-partwise>''', encoding='utf-8')
        self.cli('import', 'musicxml', 'bad.xml', 'score.json', reject='backup before measure start')
        for token in [r'\relative c', 'c', 'c4~', '<c e>4', '#(display 1)']:
            with self.subTest(token=token):
                (self.dir / 'bad.ly').write_text(
                    '\\version "2.24.0" \\language "nederlands" \\score { << \\new Staff { '
                    + token + ' } >> }', encoding='utf-8')
                self.cli('import', 'lilypond', 'bad.ly', 'score.json', reject='unsupported LilyPond')
        midi = MidiFile(type=0, ticks_per_beat=480)
        midi.tracks.append(MidiTrack([Message('note_on', note=60), MetaMessage('end_of_track')]))
        midi.save(self.dir / 'bad.mid')
        self.cli('import', 'midi', 'bad.mid', 'notes.json', reject='unterminated MIDI note')


if __name__ == '__main__':
    unittest.main(verbosity=2)
