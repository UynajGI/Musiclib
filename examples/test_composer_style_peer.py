from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples.composer_style_peer import (CONTEXTS, accompaniment, compose, measure, measure_styled,
                                          sampled, styled, weight_report)
from Services.Composer import (Note, Plan, Relative, accompaniment_style, realize_accompaniment,
                               verify_plan)


class StylePeerTest(unittest.TestCase):
    def test_two_harmonies_and_weighted_choices(self):
        for context in CONTEXTS.values():
            fixed = compose(accompaniment(context), 19, context)
            weighted = [sampled(seed, 'bar', context) for seed in (19, 20, 21)]
            self.assertEqual(weighted[0], sampled(19, 'bar', context))
            for records in ([fixed], weighted):
                stats = measure([record['events'] for record in records], context)
                self.assertEqual(stats['bass']['root_downbeats'], len(records) * 3)
                self.assertEqual(stats['bass']['missing_downbeats'], 0)
                for part, counts in stats.items():
                    self.assertEqual(sum(counts['duration_ticks'].values()), counts['notes'])
                    self.assertEqual(counts['unspecified_velocity'], counts['notes'])
                    if part in ('bass', 'chords'):
                        self.assertEqual(counts['chord_tones'], counts['notes'])
            source = '(style (bass-pattern (rules B4) (weight 3.0)))'
            report = weight_report(source, weighted)
            self.assertEqual(report['native']['bass'], ['3.0'])
            self.assertTrue(all(sum(track['observed_choices'].values()) == 9
                                for track in report['musiclib'].values()))
            broken = deepcopy(weighted)
            broken[0]['draws']['bass']['choices'][0]['draw'] = 999
            with self.assertRaisesRegex(ValueError, 'choice outside weight interval'):
                weight_report(source, broken)

    def test_duration_velocity_and_missing_downbeats(self):
        context = CONTEXTS['G']
        record = compose(accompaniment(context), 0, context)
        for field, value, message in ((3, 0, 'invalid note duration'), (4, 128, 'invalid velocity')):
            events = deepcopy(record['events'])
            events[0][field] = value
            with self.assertRaisesRegex(ValueError, message):
                measure([events], context)
        events = [event for event in record['events'] if not (event[0] == 'bass' and event[1] == 0)]
        self.assertEqual(measure([events], context)['bass']['missing_downbeats'], 1)

    def test_direct_realization(self):
        for context in CONTEXTS.values():
            for style in ('swing', 'bossa'):
                direct = styled(17, style, context, direct=True)
                general = styled(17, style, context)
                self.assertEqual(direct['plan'], general['plan'])
                self.assertEqual(direct['draws'], general['draws'])
                self.assertEqual(direct['harmony'], general['harmony'])
                self.assertEqual(measure_styled([direct], context), measure_styled([general], context))
                plan = Plan.restore(direct['plan'])
                score, harmony = realize_accompaniment(plan)
                self.assertEqual(score, direct['score'])
                self.assertEqual(verify_plan(plan, score, harmony)['status'], 'passed')
                score['voices'][0][0]['pitch']['alter'] += 1
                self.assertNotEqual(verify_plan(plan, score, harmony)['status'], 'passed')
                self.assertEqual(realize_accompaniment(plan)[0], direct['score'])

    def test_direct_rejects_unspecified_or_inconsistent_material(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'bass': (36, 38)})
        sheet = base.lead_sheet([(4, 'I')])
        with self.assertRaisesRegex(ValueError, 'fixed lead sheet'):
            realize_accompaniment(base.lead_sheet([(4, ['I', 'V'])]))
        with self.assertRaisesRegex(ValueError, 'complete unedited'):
            realize_accompaniment(sheet)
        with self.assertRaisesRegex(ValueError, 'fixed pitch'):
            realize_accompaniment(sheet.line('bass', [Note([36, 37], 4)]))
        with self.assertRaisesRegex(ValueError, 'in range'):
            realize_accompaniment(sheet.line('bass', [Note(Relative('chord', 2), 4)]))
        with self.assertRaisesRegex(ValueError, 'verification failed'):
            realize_accompaniment(base.lead_sheet([(4, 'I@1')]).line('bass', [Note(36, 4)]))

    def test_styled_cycles_have_distinct_repeatable_rhythms(self):
        for context in CONTEXTS.values():
            swing = [styled(seed, 'swing', context) for seed in range(54091, 54095)]
            bossa = [styled(seed, 'bossa', context) for seed in range(54091, 54095)]
            swing_stats, bossa_stats = measure_styled(swing, context), measure_styled(bossa, context)
            for records, stats in [(swing, swing_stats), (bossa, bossa_stats)]:
                for row in records:
                    self.assertEqual(row['harmony'], context['symbols'])
                    self.assertEqual(len(row['score']['voices']), 7)
                self.assertEqual(stats['chords']['notes'], stats['chords']['chord_tones'])
            self.assertEqual(swing_stats['bass']['notes'], bossa_stats['bass']['notes'])
            self.assertEqual(swing_stats['bass']['root_downbeats'], 12)
            self.assertEqual(bossa_stats['bass']['root_downbeats'], 12)
            self.assertEqual(swing_stats['bass']['unspecified_velocity'], swing_stats['bass']['notes'])
            self.assertNotEqual(swing_stats['drums']['duration_ticks'], bossa_stats['drums']['duration_ticks'])
            self.assertEqual(swing[0], styled(54091, 'swing', context))
            self.assertEqual(bossa[0], styled(54091, 'bossa', context))
        self.assertIn('references', accompaniment_style('swing'))
        self.assertIn('references', accompaniment_style('bossa'))

    @unittest.skipUnless(all(os.environ.get(key) for key in ('IMPROVISOR_ROOT', 'IMPROVISOR_CLASSPATH',
                                                             'IMPROVISOR_JAVA', 'IMPROVISOR_BOSSA')),
                         'requires Impro-Visor, bossa resource and OpenJDK')
    def test_native_styles_and_harmonies(self):
        with TemporaryDirectory() as folder:
            for context in CONTEXTS:
                for style in ('swing', 'bossa'):
                    output = Path(folder) / f'{style}-{context}'
                    command = [sys.executable, '-m', 'examples.composer_style_peer', os.environ['IMPROVISOR_ROOT'],
                               str(output), '--classpath', os.environ['IMPROVISOR_CLASSPATH'],
                               '--java', os.environ['IMPROVISOR_JAVA'], '--count', '2', '--context', context]
                    if style == 'bossa':
                        command += ['--style-file', os.environ['IMPROVISOR_BOSSA']]
                    subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
                    summary = json.loads((output / 'summary.json').read_bytes())
                    self.assertEqual(summary['style_name'], style)
                    self.assertEqual(summary['key'], CONTEXTS[context]['key'])
                    self.assertTrue(all(summary['weights']['native'].values()))
                    for counts in summary['native'].values():
                        self.assertEqual(sum(counts['velocities'].values()), counts['notes'])
                        self.assertEqual(sum(counts['duration_ticks'].values()), counts['notes'])
                        self.assertEqual(counts['unspecified_velocity'], 0)
                    for engine in ('native', 'musiclib', 'weighted'):
                        self.assertEqual(sum(summary[engine]['bass']['onsets_per_bar'].values()), 6)


if __name__ == '__main__':
    unittest.main()
