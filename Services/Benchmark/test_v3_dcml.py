import os
import tempfile
import unittest
from collections import Counter
from pathlib import Path

from Services.Benchmark.v3.dcml import run, work_id
from Services.Benchmark.v3.pilot import read


class DcmlTest(unittest.TestCase):
    def test_work_identity(self):
        self.assertEqual(work_id("chorales", Path("001 Aus meines Herzens Grunde.notes.tsv")),
                         "chorales/aus meines herzens grunde")
        self.assertEqual(work_id('chorales', Path('001 SCHÖN, ist.notes.tsv')),
                         work_id('chorales', Path('020 Scho\u0308n ist.notes.tsv')))
        self.assertEqual(work_id("chorales", Path("283bis Herr Jesu Christ.notes.tsv")),
                         work_id("chorales", Path("189 Herr Jesu Christ.notes.tsv")))
        self.assertEqual(work_id("chorales", Path("283 Jesu, meine Freude.notes.tsv")),
                         work_id("chorales", Path("323 Jesu meine Freude.notes.tsv")))
        self.assertEqual(work_id("scarlatti", Path("K001.notes.tsv")), "scarlatti/K001")
        self.assertEqual(work_id('mozart', Path('K279-1.notes.tsv')), work_id('mozart', Path('K279-3.notes.tsv')))
        self.assertEqual(work_id('beethoven', Path('01-1.notes.tsv')), work_id('beethoven', Path('01-4.notes.tsv')))
        self.assertNotEqual(work_id('chopin', Path('BI105-1op30-1.notes.tsv')),
                            work_id('chopin', Path('BI105-2op30-2.notes.tsv')))

    def test_overlapping_attacks(self):
        from Services.Benchmark.v3.dcml import movement, original_score
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/'excerpt.notes.tsv'
            header = 'mc\tquarterbeats\tduration_qb\tstaff\tvoice\tmidi\ttied\n'
            rows = ''.join(f'1\t{i}\t1\t1\t1\t{60+i}\t\n' for i in range(8))
            for start, width, pitch, tied in [(0,1,48,''), (3,1,84,''), (-1,3,50,''),
                                              ('15/2',1,56,''), (2,1,40,'-1'), (8,1,64,'')]:
                with self.subTest(start=start):
                    path.write_text(header+rows+f'1\t{start}\t{width}\t1\t1\t{pitch}\t{tied}\n', encoding='utf8')
                    info, tracks = movement(path, 'mozart')
                    self.assertRegex(info['uri'], r'/blob/[a-f0-9]{40}/notes/')
                    window = [n for n in tracks[0] if n['quarterbeats'] in {str(i) for i in range(8)}]
                    self.assertEqual(len(window), 8)
                    self.assertEqual(original_score(window) is not None, start == 8)

    @unittest.skipUnless(os.environ.get('MUSICLIB_DCML_ROOT'), 'requires the licensed DCMLab research corpus')
    def test_original_rhythm(self):
        from fractions import Fraction
        source = Path(os.environ['MUSICLIB_DCML_ROOT'])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'original'
            binding = run(source, root, 20261220, None, 'original')
            self.assertEqual(run(source, root, 20261220, binding, 'original'), binding)
            inventory = {r['work']: r for r in read(root/'inventory.json')}
            records = [r for r in read(root/'sources.json') if r['origin']=='score']
            self.assertEqual({r['collection'] for r in records}, {k.split('/')[0] for k in inventory})
            self.assertGreater(read(root/'summary.json')['nonuniform_works'], 0)
            for r in records:
                notes = inventory[r['work']]['notes']
                start = Fraction(notes[0]['quarterbeats'])
                for event, note in zip(r['score']['voices'][0],notes,strict=True):
                    self.assertEqual(start, Fraction(note['quarterbeats']))
                    duration = Fraction(*event['duration'])
                    self.assertEqual(duration, Fraction(note['duration_qb']))
                    start += duration

    @unittest.skipUnless(os.environ.get('MUSICLIB_DCML_ROOT'), 'requires the licensed DCMLab research corpus')
    def test_authorized_evaluation(self):
        source = Path(os.environ['MUSICLIB_DCML_ROOT'])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'scores'
            binding = run(source, root, 20261220, None)
            self.assertEqual(run(source, root, 20261220, binding), binding)
            inventory = read(root/'inventory.json')
            expected = {"mozart": 18, "beethoven": 28, "chopin": 56}
            files = 201
            for collection, size, groups in (("chorales", 361, 235), ("scarlatti", 69, 69)):
                if (source/collection).exists():
                    expected[collection] = groups
                    files += size
                    self.assertTrue(any(not movement["gracenote_column"] for row in inventory
                                        if row["work"].startswith(collection+"/") for movement in row["movements"]))
            self.assertEqual(Counter(row["work"].split("/")[0] for row in inventory), expected)
            self.assertEqual(sum(len(row["movements"]) for row in inventory), files)
            licenses = {name: "CC0-1.0" if name == "chorales" else "CC-BY-NC-SA-4.0" for name in expected}
            summary = read(root/"summary.json")
            self.assertEqual(summary["licenses"], licenses)
            self.assertEqual({k: v["groups"] for k,v in summary["inventory_by_collection"].items()}, expected)
            if "chorales" in expected:
                self.assertEqual(summary["inventory_by_collection"]["chorales"]["files"], 361)
                hymn = next(r for r in inventory if r["work"] == "chorales/jesu meine freude")
                self.assertEqual(len(hymn["movements"]), 6)
            sources = read(root/'sources.json')
            train = [r for r in sources if r['split']=='train']
            real = [r for r in sources if r['origin']=='score']
            self.assertEqual({r["collection"] for r in real}, set(expected))
            self.assertTrue(all(r["license"] == licenses[r["collection"]] and " " not in r["uri"] for r in real))
            self.assertEqual({r['origin'] for r in train}, {'synthetic'})
            self.assertTrue(all(not r['training'] and r['split']=='ood' for r in real))
            self.assertEqual(len(real), len({r['work'] for r in real}))
            self.assertEqual(len(real)+sum('excluded' in r for r in inventory), len(inventory))
            responses = read(root/'responses.json')
            self.assertEqual(len(responses), 3)
            for rows in responses.values():
                self.assertTrue(all(row["audit"]["split"] == row["split"] == "ood" for row in rows))
                self.assertEqual([row['id'] for row in rows], [r['id'] for r in real])
