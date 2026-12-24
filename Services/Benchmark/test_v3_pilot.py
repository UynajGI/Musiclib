import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.v3.bank import score_response, source_graph, synthetic
from Services.Benchmark.v3.learners import FAMILIES, train
from Services.Benchmark.v3.pilot import evaluate, experiment, read, replay, save, start


class PilotTest(unittest.TestCase):
    def test_real_training_replay(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'run'
            binding = start(root, synthetic(10, 101), 101)
            bank, tasks, runs, matrix = replay(root, binding)
            self.assertEqual(len(bank), len(tasks))
            self.assertEqual(len(runs), 3)
            partitions = {s["id"]: s["split"] for s in bank}
            self.assertEqual(read(root/"protocol.json")["partitions"], partitions)
            for run in runs.values():
                for phase, rows in run["phases"].items():
                    for row in rows:
                        split = partitions[row["id"]]
                        self.assertEqual(row["split"], split)
                        self.assertEqual(row["audit"]["split"], split)
                        self.assertEqual(tasks[row["id"]]["rights"]["training_allowed"], split == "train")
                        self.assertEqual(phase == "feedback", split == "train")
                        self.assertEqual(phase in ("initial", "updated"), split == "dev")
            self.assertEqual(matrix['status'], 'insufficient')
            from Services.Benchmark.v3.certificates import export
            certs = export(tasks, runs, Path(temp)/'sources', None)
            self.assertEqual(certs['audited'], 0)
            self.assertEqual(len(certs['outputs']), sum(len(rows) for run in runs.values() for rows in run['phases'].values()))
            from Services.Benchmark.v3.tracks import tracks
            output = tracks(bank, tasks, runs, 17)
            from Services.Benchmark.benchmark import digest, task_request
            from Services.Benchmark.v3.fairness import track_result
            from Services.Benchmark.v3.native_io import encode
            from Services.Benchmark.v3.pilot import BUDGET
            import json
            for row in output['rows']:
                track = row['phase']
                if track == 'raw':
                    continue
                model = output['models'][row['family']]
                checked = track_result(dict(tasks[row['id']], budget=BUDGET), track, output['budgets'][track],
                                       row['entry'], model=model)
                self.assertEqual(checked['success'], row['success'])
                self.assertEqual(checked['usage']['elapsed_ns'], row['elapsed_ns'])
                if track == 'feedback_repair':
                    continue
                budget = output['budgets'][track]
                task = dict(tasks[row['id']], budget=BUDGET)
                request = digest(task_request(task, budget))
                scores = [d['raw']['score'] for d in row['draws']]
                calls = [dict(request=request, status='returned', score_sha256=digest(score), native=encode(score, 'ScoreData'),
                              elapsed_ns=d['raw']['elapsed_ns']+(d['checker_ns'] if track=='tool_assisted' else 0),
                              cpu_ns=d['raw']['cpu_ns'], tokens=0, cost=0, roundtrip=json.loads(json.dumps(score)))
                         for score,d in zip(scores,row['draws'],strict=True)]
                entry = dict(budget=budget, request=request, candidates=scores, calls=calls,
                             lost_fields=[], selected=row['selected'])
                checked = track_result(task, track, budget, entry)
                self.assertEqual(checked['success'], row['success'])
                self.assertEqual(checked['usage']['elapsed_ns'], row['elapsed_ns'])
                with self.assertRaisesRegex(ValueError, 'track selection'):
                    track_result(task, track, budget, dict(entry, selected=(row['selected']+1)%5))
                calls[0]['roundtrip']['voices'][0][0]['id'] += '-changed'
                with self.assertRaisesRegex(ValueError, 'roundtrip'):
                    track_result(task, track, budget, entry)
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
            held = next(s for s in bank if s["split"] == "target")
            name = held["id"]
            with self.assertRaisesRegex(ValueError, "partition incompatible"):
                evaluate(runs["markov"]["weights"]["initial"], [tasks[name]], "feedback", None)
            tampered = dict(tasks[name], split="dev")
            with self.assertRaisesRegex(ValueError, "partition"):
                score_response(tampered, held["score"])
            with self.assertRaisesRegex(ValueError, "partition mismatch"):
                experiment(bank, {**tasks, name: tampered}, None)
            row = next(r for r in runs["markov"]["phases"]["first"] if r["id"] == name)
            row["split"] = row["audit"]["split"] = "reference"
            index = read(root/"index.json")
            (root/"runs.json").unlink()
            index["runs.json"] = save(root/"runs.json", runs)
            (root/"index.json").unlink()
            changed = save(root/"index.json", index)
            with self.assertRaisesRegex(ValueError, "rescoring mismatch"):
                replay(root, changed)

    def test_seven_families(self):
        from Services.Benchmark.v3.learners import SEVEN
        from Services.Benchmark.benchmark import digest
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'seven'
            binding = start(root, synthetic(20, 315), 315, SEVEN)
            _, _, runs, result = replay(root, binding)
            self.assertEqual(tuple(runs), SEVEN)
            self.assertEqual(result['lineages'], 5)
            self.assertEqual(result['held'], 2)
            self.assertEqual(len({digest(r['weights']['initial']) for r in runs.values()}), 7)
            self.assertTrue(all(r['identical']==len(r['phases']['first']) for r in runs.values()))
            for fit in result['fits'].values():
                self.assertNotIn('all', fit.get('prediction', {}))

    def test_truncated_motif(self):
        from Services.Composer.composer import build_score
        from Services.Benchmark.v3.bank import item, key
        source = next(r for r in synthetic(20, 315) if r['kind']=='constrained_generation' and r['level']=='L1')
        task = item(source)
        voice = source['score']['voices'][0]
        pitches = sorted({key(e) for e in voice})[:3]
        for period in (1, 2, 3, 4):
            motif = (pitches+[pitches[1]])[:period]
            score = build_score([[dict(e, pitch=motif[i%period]) for i,e in enumerate(voice)]])
            result = score_response(task, score)
            self.assertEqual(result['success'], 0)
            self.assertIn('development', {d['rule'] for d in result['diagnostics']})
        varied = pitches*2 + [pitches[0],pitches[2]]
        score = build_score([[dict(e,pitch=p) for e,p in zip(voice,varied,strict=True)]])
        self.assertEqual(score_response(task, score)['success'], 1)

    def test_full_synthetic_capacity(self):
        from collections import Counter
        from Services.Benchmark.v3.bank import item, key
        bank = synthetic(2000,777)
        self.assertEqual(bank[:100], synthetic(100,777))
        self.assertEqual(len(source_graph(bank)['components']), 2000)
        self.assertEqual(Counter(r['split'] for r in bank),
                         dict(train=600, dev=400, reference=400, target=400, ood=200))
        self.assertEqual(len({r['parent'] for r in bank if r['split']=='target'}),400)
        contours = set()
        distinct_patterns = 0
        for i, source in enumerate(bank):
            voice = source['score']['voices'][0]
            pitches = [key(e) for e in voice]
            contour = tuple(p-pitches[0] for p in pitches)
            if i>=100:
                self.assertNotIn(contour, contours)
            contours.add(contour)
            durations = [e['duration'][0] for e in voice]
            self.assertEqual(sum(durations[:4]), sum(durations[4:]))
            distinct_patterns += sorted(durations[:4]) != sorted(durations[4:])
            task = item(source)
            scored = score_response(task, source['score'])
            self.assertEqual(scored['success'], 1, (source['id'],scored['diagnostics']))
        self.assertGreater(distinct_patterns,0)

    def test_event_identity_and_capacity(self):
        from copy import deepcopy
        from Services.Benchmark.v3.bank import item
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
        for family in FAMILIES:
            for record in bank:
                if record["split"] != "train":
                    with self.assertRaisesRegex(ValueError, "unauthorized feedback"):
                        train(family, [bank[0], dict(record, training=True)])
            with self.assertRaisesRegex(ValueError, "training score changed"):
                train(family, [dict(bank[0], score=bank[-1]["score"])])
            with self.assertRaisesRegex(ValueError, "unauthorized feedback"):
                train(family, [dict(bank[0], training=1)])
        with self.assertRaises(ValueError):
            train('markov', bank)
        bank[0]['training'] = False
        with self.assertRaises(ValueError):
            source_graph(bank)
        bank[0]['training'] = True
        bank[-1]['adaptations'].append(bank[0]['work'])
        with self.assertRaises(ValueError):
            source_graph(bank)
