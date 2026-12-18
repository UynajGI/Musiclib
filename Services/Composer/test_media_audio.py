import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import wave

from examples import composer_media as media
from examples.composer_media_audio import measure
from Services.Composer import current, performance_midi, write_project


class MediaAudio(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.project = media.run(17)
        cls.payload, cls.clock = performance_midi(current(cls.project), follow_path=True)

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.wav = self.root / 'game.wav'

    def write_pcm(self, data):
        with wave.open(str(self.wav), 'wb') as wav:
            wav.setparams((2, 2, 8000, 0, 'NONE', 'not compressed'))
            wav.writeframes(data)

    def test_loop_step_and_tail_independent_of_clock_and_padding(self):
        left = struct.pack('<hh', 70, -500)
        right = struct.pack('<hh', 70, 300)
        self.write_pcm(left * 56000 + right * 32800 + bytes(4000))
        audio = measure(self.wav, self.clock['path'])
        self.assertEqual([s['seconds'] for s in audio['seams']], [2.5, 5, 7, 9])
        self.assertEqual([s['step_pcm'] for s in audio['seams']], [0, 0, 800, 0])
        loop = audio['seams'][2]
        self.assertEqual((loop['source'], loop['target'], loop['frame']), ('action', 'action', 56000))
        self.assertEqual((loop['left_peak_pcm'], loop['right_peak_pcm'], loop['peak_step_pcm']), (500, 300, 800))
        self.assertEqual((audio['tail_frames'], audio['tail_active_frames'], audio['tail_active_seconds']),
                         (1800, 800, 0.1))
        self.write_pcm(left * 56000 + bytes(4 * 40) + left * 31960 + bytes(4 * 1800))
        muted = measure(self.wav, self.clock['path'])
        self.assertEqual(muted['seams'][2]['right_peak_pcm'], 0)
        self.assertEqual(muted['tail_active_frames'], 0)
        self.assertEqual(muted['frames'], audio['frames'])

    def test_original_route_and_step_near_loop(self):
        _, clock = performance_midi(self.project['versions'][0], follow_path=True)
        tone = struct.pack('<hh', 50, 50)
        self.write_pcm(tone * 40010 + struct.pack('<hh', -150, 50) + tone * 51989)
        audio = measure(self.wav, clock['path'])
        self.assertEqual([s['seconds'] for s in audio['seams']], [2.5, 5, 7.5, 9.5])
        loop = audio['seams'][1]
        self.assertEqual((loop['step_pcm'], loop['peak_step_pcm']), (0, 200))
        self.assertEqual((audio['path_end_seconds'], audio['tail_seconds']), (11.5, 0))

    def test_short_truncated_silent_and_clipped(self):
        data = struct.pack('<hh', 0, 50) * 88000
        for pcm, reason in [(data[:-4], 'shorter'), (bytes(len(data)), 'silent'),
                            (data + struct.pack('<hh', 0, -32768), 'clipped')]:
            self.write_pcm(pcm)
            with self.assertRaisesRegex(ValueError, reason):
                measure(self.wav, self.clock['path'])
        self.write_pcm(data)
        self.wav.write_bytes(self.wav.read_bytes()[:-4])
        with self.assertRaisesRegex(ValueError, 'truncated'):
            measure(self.wav, self.clock['path'])

    @unittest.skipUnless(os.getenv('COMPOSER_SOUNDFONT'), 'set COMPOSER_SOUNDFONT for full rendering')
    def test_render_path_cli(self):
        project = self.root / 'media.json'
        write_project(self.project, project)
        process = subprocess.run([sys.executable, '-B', '-m', 'examples.composer_media_audio', project, self.root],
                                 cwd=Path(__file__).resolve().parents[2], check=True, capture_output=True, text=True)
        report = json.loads(process.stdout)
        self.assertEqual((self.root / report['midi']).read_bytes(), self.payload)
        self.assertEqual(report['clock'], self.clock)
        audio = report['audio']
        self.assertEqual(audio, measure(self.wav, self.clock['path']))
        self.assertEqual(audio['path_end_frame'], 11 * 44100)
        self.assertEqual([s['frame'] for s in audio['seams']], [110250, 220500, 308700, 396900])
        self.assertGreater(audio['tail_active_frames'], 0)
        self.assertGreaterEqual(audio['tail_frames'], audio['tail_active_frames'])
        for seam in audio['seams']:
            self.assertGreater(seam['peak_step_pcm'], 0)
            self.assertGreaterEqual(seam['peak_step_pcm'], seam['step_pcm'])


if __name__ == '__main__':
    unittest.main()
