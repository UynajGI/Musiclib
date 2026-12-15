import json
import math
import os
from pathlib import Path
import shutil
import tempfile
from types import SimpleNamespace
import unittest

import composer as c
import listening as l
import native_audio
import portfolio


class Listening(unittest.TestCase):
    def test_tally(self):
        protocol = dict(questions=['test'],listeners=2,required=2,revision_label=dict(x='B',y='A'))
        self.assertEqual(l._tally(protocol,[])[0],'unreviewed')
        votes = [dict(token='x',answers=[dict(preference='B')])]
        self.assertEqual(l._tally(protocol,votes)[0],'incomplete')
        votes.append(dict(token='y',answers=[dict(preference='B')]))
        status, results = l._tally(protocol,votes)
        self.assertEqual(status,'failed')
        self.assertTrue(results[0]['disagreement'])
        self.assertEqual(results[0]['votes'],dict(reference=1,revision=1))
        votes[-1]['answers'][0]['preference'] = 'A'
        self.assertEqual(l._tally(protocol,votes)[0],'passed')

    @unittest.skipUnless(shutil.which('ffmpeg'),'FFmpeg required')
    def test_loudness(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            tracks = {}
            for name,hz,level in [('reference',440,2000),('revision',660,10000)]:
                path = folder / (name+'-source.wav')
                native_audio.write_pcm(path,(round(level*math.sin(2*math.pi*hz*i/44100)) for i in range(88200)))
                tracks[name] = path
            stats = l._match(tracks,folder)
            self.assertGreater(abs(stats['reference']['lufs']-stats['revision']['lufs']),10)
            for meta in stats.values():
                self.assertAlmostEqual(meta['matched']['lufs'],-23,delta=0.1)
                self.assertLess(meta['matched']['dbtp'],-1)

    @unittest.skipUnless(shutil.which('ffmpeg'),'FFmpeg required')
    def test_silence_and_peak_headroom(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            reference, revision = folder/'quiet.wav', folder/'transient.wav'
            native_audio.write_pcm(reference, [0] * 88200)
            with self.assertRaisesRegex(ValueError, 'silent'):
                l._measure(reference)
            samples = [round(800*math.sin(2*math.pi*440*i/44100)) for i in range(88200)]
            native_audio.write_pcm(reference, samples)
            samples[44100] = 32767
            native_audio.write_pcm(revision, samples)
            stats = l._match(dict(reference=reference, revision=revision), folder)
            target = stats['revision']['lufs'] - stats['revision']['dbtp'] - 2
            self.assertLess(target, -23)
            for meta in stats.values():
                self.assertAlmostEqual(meta['matched']['lufs'], target, delta=0.1)
            self.assertAlmostEqual(stats['revision']['matched']['dbtp'], -2, delta=0.1)

    @unittest.skipUnless(os.getenv('COMPOSER_SOUNDFONT'),'set COMPOSER_SOUNDFONT for full rendering')
    def test_blind_packets(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            session = root/'listening'
            sf = os.environ['COMPOSER_SOUNDFONT']
            project = c.generate('song',count=1)
            portfolio.deliver(project,root/'initial')
            c.revise(project,'bridge-texture')
            portfolio.deliver(project,root/'revised')
            options = SimpleNamespace(soundfont=sf,listeners=2,required=2,conditions='test conditions')
            summary = portfolio.render_pair(root,options)
            result = l.report(session)
            self.assertEqual(summary['protocol_sha256'],result['protocol'])
            self.assertEqual(result['status'],'unreviewed')
            packets = list((session/'packets').iterdir())
            self.assertEqual(len(packets),2)
            for packet in packets:
                self.assertEqual({p.name for p in packet.iterdir()},{'A.wav','B.wav','feedback.json'})
                form = json.loads((packet/'feedback.json').read_text(encoding='utf-8'))
                self.assertNotIn('revision_label',form)
                self.assertEqual(form['protocol'],result['protocol'])
                with self.assertRaisesRegex(ValueError,'unconfirmed'):
                    l.collect(session,form)
            self.assertEqual(l.report(session)['received'],0)
