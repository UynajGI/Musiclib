"""默认跑小样本。指定 --root 后从三个固定快照重算并比较仓库报告。"""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import world


class SourceTests(unittest.TestCase):
    def test_digest_before_sql(self):
        with TemporaryDirectory() as tmp:
            subprocess.run(['git', 'init', '--quiet', '--bare', tmp], check=True)
            git = ['git', '--git-dir=' + tmp]
            raw = b'unexpected\x00\r\n'
            oid = subprocess.check_output([*git, 'hash-object', '-w', '--stdin'], input=raw).decode().strip()
            digest = hashlib.sha256(raw).hexdigest()
            self.assertEqual(world.checked_blob(git, oid, 'weimar', digest), raw)
            with self.assertRaisesRegex(ValueError, 'weimar digest mismatch'):
                world.checked_blob(git, oid, 'weimar', world.SOURCES['weimar'][3])

    def test_nested_labels(self):
        raw = {'mbid':'m','raags':[],'taals':[{'name':'A'},{'name':'B'}]}
        docs = {'dataset/hindustani/m.json':json.dumps(raw)}
        rows = world.saraga(docs)
        self.assertEqual(rows[0]['talas'],raw['taals'])
        self.assertEqual(world.tag_counts(rows)['hindustani']['ragas']['empty'],1)
        with self.assertRaisesRegex(ValueError,'duplicate'):
            world.saraga({**docs,'dataset/hindustani/n.json':json.dumps(raw)})

    def test_variants(self):
        rows = world.qupu(['引子','【题】梅花','词【韵】','又','又一体','尾'],[(1,6)])
        self.assertEqual([r[2:] for r in rows],[(2,'梅花',''),(4,'梅花','又'),(5,'梅花','又一体')])
        with self.assertRaisesRegex(ValueError,'without preceding'):
            world.qupu(['甲','梅花','乙','又','尾'],[(1,3),(3,5)])

    def test_replay(self):
        if ROOT is None:
            self.skipTest('supply --root for source replay')
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/'out'
            report = Path(tmp)/'report'
            world.audit(ROOT,out,report)
            baseline = Path(world.__file__).parent/'audit'/'world'
            for name in ('summary.json','qupu-sections.csv'):
                self.assertEqual((report/name).read_text(encoding='utf-8'),
                                 (baseline/name).read_text(encoding='utf-8'))
            with (out/'wjd-beats.csv').open(encoding='utf-8',newline='') as stream:
                labels = [r['chord'] for r in csv.DictReader(stream)]
            self.assertEqual((len(labels),labels.count('NC')),(132329,401))
            with (out/'qupu.csv').open(encoding='utf-8',newline='') as stream:
                titles = list(csv.DictReader(stream))
            self.assertEqual(len({r['line'] for r in titles}),130)
            songs = json.loads((out/'saraga.json').read_text(encoding='utf-8'))
            self.assertEqual(sum(len(s['talas'])>1 for s in songs),57)


ROOT = None
if __name__ == '__main__':
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--root',type=Path)
    args, other = parser.parse_known_args()
    ROOT = args.root
    unittest.main(argv=[__file__,*other])
