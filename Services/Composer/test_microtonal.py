from copy import deepcopy
import json
import os
from pathlib import Path
import unittest

from examples.composer_microtonal_peer import PARTCH, database, read_source, verify
from Services.Composer.microtonal import partch_progression


class PartchProgression(unittest.TestCase):
    def test_seven_limit(self):
        for minimum in (2, 7):
            line = partch_progression(min_steps=minimum)
            self.assertEqual(len(line), 10)
            self.assertEqual(line[0]['root'], 0)
            self.assertEqual(line[-1]['root'], 0)
            self.assertEqual(len({(r['root'], r['index']) for r in line[1:]}), 9)
            self.assertGreaterEqual(sum(r['root'] == r['pitches'][-1] % 72 for r in line), 6)
            for voice in zip(*(r['pitches'][:3] for r in line), strict=True):
                self.assertGreaterEqual(sum(abs(a-b) <= 12 for a, b in zip(voice, voice[1:])), minimum)
            for row in line:
                self.assertEqual(len({p % 72 for p in row['pitches']}), 4)
                for p, hz in zip(row['pitches'], row['hz'], strict=True):
                    self.assertAlmostEqual(hz, 8.175798915643707 * 2 ** (p / 72))

    def test_invalid_constraints(self):
        for options in (dict(min_steps=10), dict(min_steps=True), dict(min_root_positions=-1), dict(count=1)):
            with self.assertRaises(ValueError):
                partch_progression(**options)

    @unittest.skipUnless(os.environ.get('PARTCH_DB') and os.environ.get('PARTCH_REPORT'), 'requires S5 peer run')
    def test_native_report(self):
        intervals, _ = database(read_source(Path(os.environ['PARTCH_DB']), PARTCH))
        report = json.loads(Path(os.environ['PARTCH_REPORT']).read_bytes())
        self.assertEqual(set(report['cases']), {'default', 'max_two_skips'})
        for name, case in report['cases'].items():
            for engine in ('musiclib', 'oz'):
                rows = case[engine]
                checked = verify(rows, intervals)
                self.assertEqual(checked, case['summary'][engine])
                if name == 'max_two_skips':
                    self.assertLessEqual(max(checked['upper_skips']), 2)
                for mutation in ('frequency', 'pitch', 'repeat', 'crossing', 'endpoint'):
                    changed = deepcopy(rows)
                    if mutation == 'frequency':
                        changed[1]['hz'][1] *= 1.01
                    elif mutation == 'pitch':
                        changed[3]['pitches'][0] += 1
                    elif mutation == 'repeat':
                        changed[3] = changed[2]
                    elif mutation == 'crossing':
                        changed[4]['pitches'].reverse()
                        changed[4]['hz'].reverse()
                    else:
                        changed[-1]['root'] = 19
                    with self.assertRaises(ValueError, msg=mutation):
                        verify(changed, intervals)
