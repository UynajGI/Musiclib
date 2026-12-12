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
        command = ['lean', '--error=hasSorry', '-DautoImplicit=false', '--run',
                   str(Path(__file__).with_name('Render.lean'))]
        cls.data = json.loads(subprocess.check_output(command))
        cls.stretched = json.loads(subprocess.check_output([*command, '--stretched']))

    def samples(self, data, **controls):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'test.wav'
            render.render(data, path, **controls)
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

    def test_stretched_performance(self):
        self.assertEqual(self.stretched['notes'], [{
            'start': [1, 2], 'stop': [2, 1],
            'tone': {'base': [220, 1], 'gamma': [3, 2], 'amps': [[1, 1], [1, 2]]},
        }])
        self.assertEqual(self.stretched['ratio'], [2, 1])
        self.assertIs(self.stretched['rubato'], True)
        samples = self.samples(self.stretched)
        rate = 48000
        self.assertEqual(len(samples), 2 * rate)
        onset = round(rate * (2/3 - math.sqrt(3)/(8*math.pi)))
        self.assertFalse(any(samples[:onset+1]))
        self.assertTrue(samples[onset+1])

        # 非整数倍分音在一秒内有非整数个周期，用 Hann 窗抑制频谱泄漏。
        window = [x * (.5 - .5 * math.cos(math.tau*i/rate))
                  for i, x in enumerate(samples[-rate:])]

        def level(hz):
            step = math.tau*hz/rate
            return abs(sum(x * complex(math.cos(i*step), math.sin(i*step))
                           for i, x in enumerate(window))) / rate

        base = level(220)
        self.assertGreater(base, 3000)
        self.assertAlmostEqual(level(440 * math.sqrt(2)) / base, .5, places=4)
        self.assertLess(level(440), 1)
        self.assertLess(level(880), 1)

    def test_measured_room_and_gain(self):
        dry = self.samples(self.stretched)
        half = self.samples(self.stretched, gain=.5)
        wet = self.samples(self.stretched, paths=((480, .5), (1440, -.25)))
        onset = next(i for i, v in enumerate(dry) if v)
        self.assertEqual(next(i for i, v in enumerate(wet) if v), onset + 480)
        self.assertEqual(len(wet), len(dry) + 1440)
        def sample(i):
            return dry[i] if 0 <= i < len(dry) else 0
        residual = max(abs(v - .5 * sample(i - 480) + .25 * sample(i - 1440))
                       for i, v in enumerate(wet))
        self.assertLessEqual(residual, 1)
        for start in (36000, 48000, 72000):
            def energy(xs):
                return sum((v / 32768) ** 2 for v in xs[start:start + 9600]) / 9600
            self.assertAlmostEqual(energy(half) / energy(dry), .25, places=4)
            self.assertNotAlmostEqual(energy(wet), energy(dry), places=4)
        self.assertFalse(any(self.samples(self.data, gain=0)))
        for bad in (dict(gain=-1), dict(gain=math.nan), dict(paths=()),
                    dict(paths=((-1, .5),)), dict(paths=((0, 1), (1, -.5)))):
            with self.assertRaises(ValueError):
                self.samples(self.data, **bad)
        print('48 kHz first nonzero samples', onset, onset + 480, 'max PCM error', residual)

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
