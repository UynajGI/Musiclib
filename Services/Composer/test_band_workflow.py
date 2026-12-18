from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from xml.etree import ElementTree

from examples import composer_band as band
from Services.Composer import (Plan, current, exchange, read_project, recheck, solve,
                               verify_plan, write_project)


class BandWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.project = band.run(17)

    def test_bridge_and_locked_events_after_reload(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'band.json'
            write_project(self.project, path)
            project = read_project(path)
        band.check_project(project)
        parent, child = project['versions']
        old, new = (v['spec']['generator'] for v in (parent, child))
        self.assertEqual(new['plan']['sections'], [['verse', 2], ['chorus', 2], ['bridge', 2], ['chorus.2', 2]])
        self.assertEqual(new['plan']['edit']['score'], parent['score'])
        self.assertEqual(old['harmony'], 'I IV V I VI IV V I'.split())
        self.assertEqual(new['harmony'], 'I IV V I I II V I'.split())
        report = recheck(Plan.restore(new['plan']), child['score'], new['harmony'])
        self.assertEqual(report['dependencies']['harmony_slots'], [4, 5])
        self.assertEqual(report['report'], new['evidence'])
        original, rhythm, low, drums = parent['score']['voices']
        vocal, guitar, bass, kit = child['score']['voices']
        self.assertEqual(original, vocal)
        self.assertEqual(drums, kit)
        self.assertEqual(rhythm[:12] + rhythm[-8:], guitar[:12] + guitar[-8:])
        self.assertEqual(low[:8] + low[-4:], bass[:8] + bass[-4:])
        self.assertEqual((len(rhythm), len(guitar)), (24, 28))
        self.assertEqual([band.concert(e) for e in bass[8:12]], [36, 36, 38, 38])
        self.assertEqual([band.concert(e) for e in kit], [36, 38] * 16)
        for row in new['evidence']['players']:
            shift = 12 if row['part'] in ('guitar', 'bass') else 0
            self.assertEqual(row['written'], row['concert'] + shift)

    def test_alternate_refrain_and_lyrics(self):
        melody = (74, 72, 67, 72, 71, 67)
        words = '沿河走到天明'
        project = band.run(23, chorus=melody, words=words, tempo=112)
        for version in project['versions']:
            generator = version['spec']['generator']
            self.assertEqual(generator['plan']['bpm'], 112)
            line = band.timeline(version['score']['voices'][0])
            for start in (8, 24):
                events = [line[start + offset] for offset in (0, 1, 2, 4, 5, 6)]
                self.assertEqual(tuple(map(band.concert, events)), melody)
                self.assertEqual(''.join(e['source']['syllable'] for e in events), words)
            self.assertEqual([line[t]['source']['syllable'] for t in range(16, 24, 2)], list('灯火渐近'))
        xml, _ = exchange(current(project), 'musicxml')
        syllables = ElementTree.fromstring(xml).findall('.//lyric/text')
        self.assertEqual(''.join(n.text for n in syllables), '晚霞落在河岸' + words + '灯火渐近' + words)

    def test_unsatisfiable_bridge_and_misaligned_syllable(self):
        plan = band.composition(band.CHORUS, band.WORDS, 96)
        selected = band.choose(plan, 17)
        project = selected.commit()
        original = deepcopy(project)
        for impossible in (band.replace_bridge(selected, ('IV', 'II')),
                           plan.lyrics('vocal', [(16, '灯'), (17, '火')])):
            result = solve(impossible, seed=17)
            self.assertFalse(result.feasible)
            self.assertEqual(result.record['status'], 'infeasible_in_domain')
        self.assertEqual(project, original)

    def test_reject_score_and_assignment_changes(self):
        version = current(self.project)
        frozen = version['spec']['generator']
        plan = Plan.restore(frozen['plan'])
        for voice, index, kind in ((0, 12, 'syllable'), (1, -1, 'edit_identity'),
                                   (2, 8, 'actual_inversion'), (3, 16, 'material')):
            with self.subTest(kind=kind):
                score = deepcopy(version['score'])
                event = score['voices'][voice][index]
                if kind == 'syllable':
                    event['source']['syllable'] = '夜'
                elif kind == 'edit_identity':
                    event['id'] = 'changed-final-chorus'
                else:
                    event['pitch']['alter'] += 1
                report = verify_plan(plan, score, frozen['harmony'])
                self.assertIn(kind, {issue['kind'] for issue in report['violations']})
        wrong = deepcopy(version)
        wrong['spec']['instruments'][3]['drums'] = False
        with self.assertRaisesRegex(ValueError, 'wrong instrument'):
            band.check_score(wrong)


if __name__ == '__main__':
    unittest.main()
