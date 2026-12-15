from array import array
from pathlib import Path
import tempfile
import unittest
import wave

if __package__:
    from . import composer, listening, native_audio
else:
    import composer
    import listening
    import native_audio


class DeliveryPaths(unittest.TestCase):
    def test_redirect_and_gap(self):
        project = composer.generate('game', count=1)
        version = composer.revise(project, 'redirect')
        rule = next(r for r in version['spec']['rules'] if r['id']=='transition-edges')
        rule['edges'][-1].update(gap=[4,1], max_gap=[4,1])
        version = composer.current(composer.generate('game', material=dict(edges=rule['edges']), count=1))
        rule = next(r for r in version['spec']['rules'] if r['id']=='transition-edges')
        self.assertEqual(composer.verify(version['score'],version['spec'])['status'], 'passed')
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = root/'mix.wav'
            with wave.open(str(source),'wb') as audio:
                audio.setparams((2,2,8000,0,'NONE','not compressed'))
                audio.writeframes(b'\x01\x02\x03\x04' * (64*5000))
            paths = native_audio.game_paths(source,root,96,rule)
            redirect = paths[-1]
            self.assertEqual(redirect['gap_frames'],20000)
            self.assertGreater(redirect['peak_step_pcm'], 0)
            self.assertEqual(redirect['fade_frames'], 40)
            with wave.open(str(root/redirect['path']), 'rb') as part:
                seam = part.getnframes() - redirect['gap_frames']
                part.setpos(seam - redirect['fade_frames'])
                faded = part.readframes(redirect['fade_frames'])
                self.assertEqual(faded[-4:], bytes(4))
                part.setpos(seam + redirect['gap_frames'] - redirect['fade_frames'])
                faded = part.readframes(redirect['fade_frames'])
                self.assertEqual(faded[-4:], bytes(4))
            with wave.open(str(root/redirect['path']), 'rb') as part:
                samples = array('h', part.readframes(part.getnframes()))
                samples[seam * 2] = 1
                with self.assertRaisesRegex(ValueError, 'nonzero transition boundary'):
                    native_audio.validate_transition_boundaries(samples, 2, seam, redirect['gap_frames'])
            with wave.open(str(root/redirect['path']),'rb') as part:
                self.assertEqual(part.getnframes(),180000)
                part.setpos(79999)
                self.assertEqual(part.readframes(20002),bytes(20002*4))
            track = root/'stimulus.wav'
            route = listening._game_track(root,dict(paths=paths),version,'return',track)
            self.assertEqual(route,[('calm','calm'),('transition','return')])
            with wave.open(str(track),'rb') as audio:
                self.assertEqual(audio.getnframes(),340000)
            (root/redirect['path']).write_bytes(source.read_bytes())
            with self.assertRaisesRegex(ValueError,'audio mismatch'):
                listening._game_track(root,dict(paths=paths),version,'return',track)
            rule['edges'][-1]['gap'] = [2,1]
            with self.assertRaisesRegex(ValueError,'invalid or unsupported'):
                native_audio.game_paths(source,root,96,rule)
