import base64
import hashlib
import json
import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import digest, task_request
from Services.Benchmark.v3.bank import item, score_response, synthetic
from Services.Benchmark.v3.fairness import TOOLS, call_binding, fairness
from Services.Benchmark.v3.native_io import TRANSPORTS, build_package, encode, registration, verify, verify_response
from Services.Benchmark.v3.pilot import BUDGET
from Services.Composer.composer import build_score


class NativeFormatTest(unittest.TestCase):
    def test_score_binding(self):
        score = build_score([[dict(pitch=61, duration=[2, 2]), dict(pitch=None, duration=[6, 4])], [65, None]])
        changed = deepcopy(score)
        changed['voices'][0][0]['pitch'] = dict(letter='D', alter=-1, octave=4)
        if changed == score:
            changed['voices'][0][0]['pitch'] = dict(letter='C', alter=1, octave=4)
        for name in TRANSPORTS:
            native = encode(score, name)
            verify_response(native, score, name)
            verify_response(None, None, name)
            different = encode(changed, name)
            bad = b'broken'
            for invalid in (None, dict(native, ids=[]), dict(native, durations=[]), dict(native, bytes='!'),
                            dict(native, bytes_sha256='wrong'), dict(native, format='midi'),
                            dict(native, bytes=different['bytes'], bytes_sha256=different['bytes_sha256']),
                            dict(native, bytes=base64.b64encode(bad).decode(), bytes_sha256=hashlib.sha256(bad).hexdigest())):
                with self.subTest(name=name, record=invalid), self.assertRaises(ValueError):
                    verify_response(invalid, score, name)
        extra = deepcopy(score)
        extra['voices'][0][0]['velocity'] = 55
        verify_response(encode(extra, 'ScoreData'), extra, 'ScoreData')
        with self.assertRaises(ValueError):
            verify_response(encode(extra, 'musicxml'), extra, 'musicxml')
        del score['voices'][0][0]['id']
        with self.assertRaisesRegex(ValueError, 'ID'):
            encode(score, 'ScoreData')

    def test_duplicate_scoredata_fields_after_rehash(self):
        score = build_score([[60, 61]])
        native = encode(score, 'ScoreData')
        raw = base64.b64decode(native['bytes'])
        for key, duplicate in ((b'"voices":', b'"voices":[],'), (b'"id":', b'"id":"another",'),
                               (b'"letter":', b'"letter":"B",'), (b'"pitch":', b'"p\\u0069tch":null,')):
            changed = raw.replace(key, duplicate+key, 1)
            self.assertNotEqual(changed, raw)
            self.assertEqual(json.loads(changed), score)
            payload = dict(native, bytes=base64.b64encode(changed).decode(),
                           bytes_sha256=hashlib.sha256(changed).hexdigest())
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'duplicate ScoreData field'):
                verify_response(payload, score, 'ScoreData')

    def test_projection_end_ticks_and_unrepresentable_duration(self):
        score = build_score([[60, None], [None, None]])
        other = build_score([[dict(pitch=60, duration=[1, 7])]])
        sources = [dict(id='tracks', score=score), dict(id='seventh', score=other)]
        package = build_package(sources)
        result = json.loads(json.dumps(verify(package, sources, registration(package))))
        self.assertEqual(result['formats']['midi']['unsupported'], 1)
        self.assertFalse(result['formats']['midi']['scoring_input'])
        row = next(r for r in package['records'] if r['format'] == 'midi' and r['id'] == 'tracks')
        different = encode(build_score([[60, None], [None]]), 'midi')
        row.update(bytes=different['bytes'], bytes_sha256=different['bytes_sha256'])
        with self.assertRaisesRegex(ValueError, 'MIDI timing'):
            verify(package, sources, registration(package))

    def test_all_tracks_check_each_return(self):
        source = next(s for s in synthetic(10, 101) if s['split'] == 'reference')
        key, score = source['id'], source['score']
        task = dict(item(source), budget=BUDGET)
        audit = score_response(task, score)
        roster, rows = [], []
        package = build_package([source])
        budgets = {t: dict(BUDGET, track=t, tools=tools, candidates=2) for t, tools in TOOLS.items()}
        settings = dict(native_io=registration(package), track_budgets=budgets)
        tracks = dict(raw=[], native_io=package)
        records = []
        usage = dict(tokens=0, cost=0, elapsed_ns=1, cpu_ns=1)
        for name in TRANSPORTS:
            roster.append(dict(lineage=name, format='internal', native_format=name, assigned=[key]))
            request = digest(task_request(task, BUDGET))
            response = dict(request=request, status='returned', score=score, **usage)
            rows.append(dict(lineage=name, id=key, response=response, audit=audit))
            raw = dict(lineage=name, id=key, request=request, lost_fields=[], score_sha256=digest(score),
                       roundtrip=score, native=encode(score, name))
            tracks['raw'].append(raw)
            records.append(raw)
            for track, budget in budgets.items():
                request = digest(task_request(task, budget))
                calls = [dict(request=request, status='returned', score_sha256=digest(score),
                              roundtrip=score, native=encode(score, name), **usage) for _ in range(2)]
                calls[1]['feedback'] = digest(audit['diagnostics'])
                records.extend(calls)
                tracks.setdefault(track, []).append(dict(lineage=name, id=key, request=request, budget=budget,
                    calls=calls, candidates=[score, score], lost_fields=[], selected=int(track == 'feedback_repair')))

        def check():
            return fairness(rows, {key: task}, roster, settings, tracks, dict(status='通过'), [source])

        self.assertEqual(check()['status'], '证据不足')
        for track in budgets:
            for model, entry in zip(roster, tracks[track], strict=True):
                for index, call in enumerate(entry['calls']):
                    call['binding'] = call_binding(model, key, track, index, call)
        self.assertEqual(check()['status'], '通过')
        for track in budgets:
            first, second = tracks[track][:2]
            tracks[track][1] = dict(first, lineage=second['lineage'])
            self.assertTrue(any('call identity mismatch' in problem for problem in check()['failures']))
            tracks[track][1] = second
            first['calls'].reverse()
            self.assertEqual(check()['status'], '未通过')
            first['calls'].reverse()
            first['calls'][0]['tokens'] += 1
            self.assertEqual(check()['status'], '未通过')
            first['calls'][0]['tokens'] -= 1
        for record in records:
            payload = record.pop('native')
            self.assertEqual(check()['status'], '未通过')
            record['native'] = payload
        call = tracks['sampling'][0]['calls'][1]
        call.pop('native')
        call.update(status='refused', score_sha256=digest(None), roundtrip=None)
        tracks['sampling'][0]['candidates'][1] = None
        self.assertEqual(check()['status'], '未通过')
        call['binding'] = call_binding(roster[0], key, 'sampling', 1, call)
        self.assertEqual(check()['status'], '通过')
