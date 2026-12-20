import os
import tempfile
import unittest
from collections import Counter
from pathlib import Path

from Services.Benchmark.v3.dcml import run, work_id
from Services.Benchmark.v3.pilot import read


class DcmlTest(unittest.TestCase):
    def test_work_identity(self):
        self.assertEqual(work_id('mozart', Path('K279-1.notes.tsv')), work_id('mozart', Path('K279-3.notes.tsv')))
        self.assertEqual(work_id('beethoven', Path('01-1.notes.tsv')), work_id('beethoven', Path('01-4.notes.tsv')))
        self.assertNotEqual(work_id('chopin', Path('BI105-1op30-1.notes.tsv')),
                            work_id('chopin', Path('BI105-2op30-2.notes.tsv')))

    @unittest.skipUnless(os.environ.get('MUSICLIB_DCML_ROOT'), 'requires the licensed DCMLab research corpus')
    def test_authorized_evaluation(self):
        source = Path(os.environ['MUSICLIB_DCML_ROOT'])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'scores'
            binding = run(source, root, 20261220, None)
            self.assertEqual(run(source, root, 20261220, binding), binding)
            inventory = read(root/'inventory.json')
            self.assertEqual(Counter(row['work'].split('/')[0] for row in inventory),
                             {'mozart':18, 'beethoven':28, 'chopin':56})
            self.assertEqual(sum(len(row['movements']) for row in inventory), 201)
            sources = read(root/'sources.json')
            train = [r for r in sources if r['split']=='train']
            real = [r for r in sources if r['origin']=='score']
            self.assertEqual({r['origin'] for r in train}, {'synthetic'})
            self.assertTrue(all(not r['training'] and r['split']=='ood' for r in real))
            self.assertEqual(len(real), len({r['work'] for r in real}))
            self.assertEqual(len(real)+sum('excluded' in r for r in inventory), len(inventory))
            responses = read(root/'responses.json')
            self.assertEqual(len(responses), 3)
            for rows in responses.values():
                self.assertEqual([row['id'] for row in rows], [r['id'] for r in real])
