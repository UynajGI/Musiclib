"""对七例真实目标执行审阅表往返，临时输入仅检查分歧和拒绝条件。"""
from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

import replay
import reviews
import workflow


class ReviewTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.folder = self.root / 'blank'
        self.forms = reviews.forms(None)
        reviews.export(self.folder, self.forms)
        self.blank = workflow.load_json(self.folder / 'higgs.json')

    def response(self, label, status):
        reply = deepcopy(self.blank)
        reply['independent'] = True
        reply['review'].update(status=status, reviewer='TEST-'+label, date='2000-01-01', rationale='临时测试输入')
        return reply

    def report(self, docs):
        paths = []
        for i, doc in enumerate(docs):
            path = self.root / f'{i}.json'
            reviews.write(path, doc)
            paths.append(path)
        return reviews.collect(self.folder, self.forms, paths)['higgs']

    def test_export(self):
        self.assertEqual(len(list(self.folder.iterdir())), 7)
        self.assertEqual(self.blank['binding']['record']['reference']['pages'][1]['printed'], 49)
        self.assertIsNone(self.forms['tetrachords']['binding']['record']['reference']['sha256'])
        report = reviews.collect(self.folder, self.forms, [])
        for name in replay.CASES:
            form = workflow.load_json(self.folder / f'{name}.json')
            self.assertEqual(form['review'], workflow.load_json(replay.directory(name) / 'review.json'))
            self.assertEqual(report[name]['status'], 'pending')
            self.assertEqual(form['version'], workflow.digest(form['binding']))
            self.assertEqual(form['binding']['record']['quantifiers'], form['binding']['candidate']['quantifiers'])
        with self.assertRaisesRegex(ValueError, 'independent'):
            self.report([self.blank])

    def test_agreement_and_disagreement(self):
        a, b, c = (self.response(k, v) for k, v in [('a', 'accepted'), ('b', 'accepted'), ('c', 'rejected')])
        self.assertEqual(reviews.decisions(self.blank, [a, b])['status'], 'agreement')
        report = self.report([a, b, c])
        self.assertEqual(report['status'], 'disagreement')
        self.assertEqual([r['agree'] for r in report['pairs']], [True, False, False])
        self.assertEqual(report['opinions']['TEST-c']['review'], c['review'])
        for duplicate in [a, self.response('a', 'rejected')]:
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                reviews.decisions(self.blank, [a, duplicate])

    def test_withdraw(self):
        a = self.response('a', 'accepted')
        cancel = deepcopy(a)
        change = dict(opinion=workflow.digest(a['review']), reviewer='TEST-a', date='2000-01-02', rationale='临时撤回')
        cancel['withdraws'] = change
        b = self.response('b', 'rejected')
        report = self.report([cancel, a, b])
        self.assertEqual(report['active'], ['TEST-b'])
        self.assertEqual(report['status'], 'single')
        self.assertEqual(reviews.decisions(self.blank, [a, cancel])['status'], 'withdrawn')
        with self.assertRaisesRegex(ValueError, 'no matching'):
            reviews.decisions(self.blank, [cancel])
        for key, value in [('date', '1999-12-31'), ('reviewer', 'TEST-b'), ('opinion', '0'*64)]:
            with self.assertRaisesRegex(ValueError, 'withdrawal'):
                reviews.decisions(self.blank, [a, dict(cancel, withdraws={**change, key: value})])

    def test_binding(self):
        for field in ('scope', 'target', 'formula', 'quantifiers', 'declaration', 'hypothesis'):
            bad = self.response('a', 'accepted')
            bad['binding']['record'][field] += ' changed'
            with self.assertRaisesRegex(ValueError, 'modified binding'):
                reviews.validate(bad, self.blank)
        bad = self.response('a', 'accepted')
        record = bad['binding']['record']
        record['reference']['pages'][1]['printed'] = 48
        record['fingerprints']['reference'] = workflow.digest(record['reference'])
        bad['version'] = workflow.digest(bad['binding'])
        with self.assertRaisesRegex(ValueError, 'different version'):
            reviews.validate(bad, self.blank)
        with self.assertRaisesRegex(ValueError, 'case mismatch'):
            reviews.validate(bad, self.forms['swing'])
        bad = self.response('a', 'accepted')
        bad['review']['subject_sha256'] = '0'*64
        with self.assertRaisesRegex(ValueError, 'stale'):
            reviews.validate(bad, self.blank)

    def test_changed_case(self):
        folder = self.root / 'higgs'
        shutil.copytree(replay.directory('higgs'), folder)
        target = folder / 'Target.lean'
        target.write_text(target.read_text(encoding='utf-8')+'\n', encoding='utf-8')
        self.forms['higgs'] = reviews.request('higgs', folder, None)
        report = self.report([self.response('a', 'accepted')])
        self.assertEqual(report['status'], 'recheck')
        self.assertIn('target', report['changes']['fields'])
        self.assertIn('stale', report['changes']['fields'])
        self.assertEqual(report['excluded'], 1)
        self.assertNotIn('active', report)


if __name__ == '__main__':
    unittest.main()
