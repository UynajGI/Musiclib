from copy import deepcopy
from io import BytesIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import mido
import composer as c


def material(text):
    notes = [dict(id=f'input-{i}', pitch=dict(letter=letter, alter=int(letter == 'F'), octave=5), duration=[1, 1])
             for i, letter in enumerate(text)]
    return dict(version=1, voices=[notes])


class Workflows(unittest.TestCase):
    def test_quartet(self):
        for engine in ('rule', 'constraint'):
            accompaniments = []
            for motif in ('DFEAGFED', 'DGFBAEFD'):
                source = material(motif)
                project = c.prepare('D 大调弦乐四重奏，4/4 拍，32 小节，96 BPM', source)
                frozen = deepcopy(project)
                candidates = c.compose(project, seed=17, backend_name=engine)
                self.assertEqual(project, frozen)
                self.assertEqual(len(candidates), 2)
                for candidate in candidates:
                    voices = candidate['score']['voices']
                    self.assertEqual(voices[0][:8], source['voices'][0])
                    self.assertEqual([len(line) for line in voices], [128] * 4)
                    self.assertTrue(all(len(w['pairs']) == 6 for w in candidate['verification']['ensemble_check']['four_voice_windows']))
                self.assertNotEqual(*[c.certificate_bundle(c.new_project('projection', x['score']))['score_data'] for x in candidates])
                selected = c.select(project, candidates, 'c2')
                accompaniments.append(c.certificate_bundle(project)['score_data']['voices'][1:])
                revised = c.rewrite_middle(project)
                for a, b in zip(selected['score']['voices'], revised['score']['voices']):
                    self.assertEqual(a[:32] + a[96:], b[:32] + b[96:])
                self.assertIn('theorem quartet', c.generate_lean_certificate(project))
                self.assertTrue(revised['operation']['changed_event_ids'])
                for beat in (31, 95, 96, 127):
                    score = deepcopy(revised['score'])
                    score['voices'][0][beat]['pitch']['alter'] += 1
                    self.assertEqual(c.verify(score, revised['spec'])['status'], 'failed')
            self.assertNotEqual(*accompaniments)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            def run(*argv):
                subprocess.run([sys.executable, str(Path(__file__).with_name('cli.py').resolve()), *argv], cwd=d, check=True)
            run('generate', 'quartet-32', 'q.json', '--seed', '17', '--select', 'c2')
            run('rewrite-middle', 'q.json', 'r.json')
            run('export', 'r.json', 'midi', 'q.mid')
            midi = mido.MidiFile(file=BytesIO((Path(d) / 'q.mid').read_bytes()))
            self.assertEqual([m.program for track in midi.tracks for m in track if m.type == 'program_change'], [40,40,41,42])
            self.assertAlmostEqual(midi.length, 80)
            self.assertEqual([m.tempo for track in midi.tracks for m in track if m.type == 'set_tempo'], [625000])
            run('package', 'r.json', 'q.zip')
            run('replay-package', 'q.zip')
