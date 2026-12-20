import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.v3.bank import source_graph, synthetic
from Services.Benchmark.v3.learners import train
from Services.Benchmark.v3.pilot import replay, start


class PilotTest(unittest.TestCase):
    def test_real_training_replay(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'run'
            binding = start(root, synthetic(10, 101), 101)
            bank, tasks, runs, matrix = replay(root, binding)
            self.assertEqual(len(bank), len(tasks))
            self.assertEqual(len(runs), 3)
            self.assertEqual(matrix['status'], 'insufficient')
            from Services.Benchmark.v3.certificates import export
            certs = export(tasks, runs, Path(temp)/'sources', None)
            self.assertEqual(certs['audited'], 0)
            self.assertEqual(len(certs['outputs']), sum(len(rows) for run in runs.values() for rows in run['phases'].values()))
            from Services.Benchmark.v3.tracks import tracks
            output = tracks(bank, tasks, runs, 17)
            for group in output['summary'].values():
                self.assertEqual(set(group), {'raw','sampling','feedback_repair','tool_assisted'})
                self.assertEqual(group['sampling']['sample_count'], 20)
            for run in runs.values():
                self.assertEqual(run['identical'], len(run['phases']['first']))
            with self.assertRaises(FileExistsError):
                start(root, bank, 101)
            with (root/'runs.json').open('ab') as out:
                out.write(b' ')
            with self.assertRaisesRegex(ValueError, 'archive mismatch'):
                replay(root, binding)

    def test_event_identity_and_capacity(self):
        from copy import deepcopy
        from Services.Benchmark.v3.bank import item, score_response
        bank = synthetic(2000, 12)
        self.assertEqual(len(source_graph(bank)['components']), 2000)
        self.assertEqual(sum(r['split']=='target' for r in bank), 400)
        for r in bank[:10]:
            task = item(r)
            self.assertEqual(task['split'], r['split'])
            changed = deepcopy(r['score'])
            del changed['voices'][0][0]['id']
            self.assertEqual(score_response(task, changed)['success'], 0)
            changed['voices'][0][0]['id'] = 'unregistered'
            self.assertEqual(score_response(task, changed)['success'], 0)

    def test_rights_and_overlap(self):
        bank = synthetic(10, 102)
        with self.assertRaises(ValueError):
            train('markov', bank)
        bank[0]['training'] = False
        with self.assertRaises(ValueError):
            source_graph(bank)
        bank[0]['training'] = True
        bank[-1]['adaptations'].append(bank[0]['work'])
        with self.assertRaises(ValueError):
            source_graph(bank)
