import copy
import json
import math
import struct
import subprocess
import tempfile
import unittest
import wave
from pathlib import Path

import render


class TestAudio(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(subprocess.check_output([
            'lean', '--error=hasSorry', '-DautoImplicit=false', '--run', str(Path(__file__).with_name('Render.lean'))]))

    def samples(self, data):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'test.wav'
            render.render(data, path)
            with wave.open(str(path), 'rb') as stream:
                self.assertEqual((stream.getnchannels(), stream.getsampwidth(), stream.getframerate()),
                                 (1, 2, data['rate']))
                n = stream.getnframes()
                return struct.unpack(f'<{n}h', stream.readframes(n))

    def test_lean_export_and_partials(self):
        samples = self.samples(self.data)
        self.assertEqual(len(samples), 48000)
        # 两个 0.2 秒窗内 220、440、880 Hz 均有整数个周期。
        def level(start, hz):
            z = sum(s * complex(math.cos(i*math.tau*hz/48000), math.sin(i*math.tau*hz/48000))
                    for i, s in enumerate(samples[start:start+9600]))
            return abs(z)/9600
        for start, second, absent in [(0,440,880), (36000,880,440)]:
            self.assertGreater(level(start,220), 5000)
            self.assertAlmostEqual(level(start,second) / level(start,220), .5, places=4)
            self.assertLess(level(start,absent), 1)

    def test_timing(self):
        data = copy.deepcopy(self.data)
        data['notes'] = data['notes'][:1]
        data['notes'][0].update(start=[1,4], stop=[3,4])
        data['rate'] = 16000
        for ratio in (1, 1.25, 2, 2.5, 3):
            for rubato in (False, True):
                data.update(ratio=[int(4*ratio),4], rubato=rubato)
                samples = self.samples(data)
                def index(t):
                    return round(16000 * (t + rubato * math.sin(2*math.pi*t)/(4*math.pi)))
                start = index(ratio/(2*(1+ratio)))
                stop = index(1-1/(2*(1+ratio)))
                self.assertEqual(len(samples), stop)
                self.assertFalse(any(samples[:start+1]))
                self.assertTrue(samples[start+1])
                self.assertTrue(any(samples[-4:]))

    def test_rejections_and_set(self):
        for field, value in [('ratio',[31,10]), ('rate', True), ('secondsPerBeat',[1,0]),
                             ('notes',[]), ('rubato',1), ('ratio',[0,1])]:
            with self.assertRaises(ValueError):
                render.schedule({**self.data, field:value})
        bad = copy.deepcopy(self.data)
        bad['notes'][0]['stop'] = [0,1]
        with self.assertRaises(ValueError):
            render.schedule(bad)
        for parts in [[], [[[24000,1],[1,1]]], [[[220,1],[-1,1]]], [[[0,1],[1,1]]]]:
            with self.assertRaises(ValueError):
                render.spectrum({'partials':parts},48000)
        self.assertEqual(render.spectrum({'base':[440,1], 'gamma':[0,1],
                                          'amps':[[1,1],[1,1]]},48000), [(440,1)])
