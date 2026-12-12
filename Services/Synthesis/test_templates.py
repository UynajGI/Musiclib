import copy
import unittest

import templates as t


class Templates(unittest.TestCase):
    def test_unsat(self):
        self.assertIsNone(t.fugue(low=72))
        self.assertIsNone(t.jazz(low=76))
        self.assertIsNone(t.tihai(16,0))
        self.assertIsNone(t.tihai(12,0))

    def test_export(self):
        for proposal in (t.fugue(), t.jazz(5), t.tihai(16,1)):
            with self.subTest(proposal=proposal.style):
                data = t.check_lean(t.certificate(proposal))
                expected = []
                for line in data['voices']:
                    events = []
                    for e in line:
                        p = e['pitch']
                        key = None if p is None else ((p['octave'] + 1)*12 + p['alter'] +
                              dict(C=0,D=2,E=4,F=5,G=7,A=9,B=11)[p['letter']])
                        self.assertEqual(e['duration'][1],1)
                        events.append((key,e['duration'][0]))
                    expected.append(events)
                self.assertEqual(expected,proposal.voices)

    def test_counterexamples(self):
        # 把各个反例的否命题交给同一次内核调用，避免把编译错误当作逻辑拒绝。
        checks = []
        def reject(p):
            rule, score = t.claim(p)
            checks.append(f'example : ¬ {rule} {score} := by decide +kernel')
        for p in (t.fugue(),t.jazz(),t.tihai()):
            altered = copy.deepcopy(p)
            altered.voices[0][0] = (altered.voices[0][0][0],2)
            reject(altered)
        p = t.fugue()
        p.voices[1][0] = (None,2)
        reject(p)
        p = t.fugue()
        p.parameter = 0  # 守调答题冒充守音
        reject(p)
        p = t.fugue()
        p.material[0] = 66
        p.voices[0][3] = (66,1)  # 同时改定义和整谱，破坏对题协和音程
        reject(p)
        for counter in ([60,64,60], [67,64,65], [70,64,65]):
            # 三列都协和，分别只违反全句互异、严格低于答题的相等和越过两种边界。
            p = t.fugue()
            p.material = counter
            p.voices[0][3:] = t.notes(counter)
            reject(p)
        p = t.jazz()
        p.material[0] = (50,57)
        p.voices[0][0], p.voices[1][0] = (50,1),(57,1)
        reject(p)
        p = t.tihai()
        p.voices[0][-1] = (63,1)
        reject(p)
        p = t.tihai()
        p.parameter = 8  # 落在更晚的 Sam
        reject(p)
        for phrase in ([60,60,64,62,67], [60,62,64,67,67]):
            p = t.tihai(16,1)
            p.material = phrase
            p.voices = [(t.notes(phrase) + [(None,1)]) * 2 + t.notes(phrase)]
            reject(p)
        repeated = t.tihai(8,0)
        repeated.material = [60,62,60]
        repeated.voices = [t.notes(repeated.material) * 3]
        for p in (t.fugue(False),t.tihai(8,0),t.tihai(10,1),repeated):
            rule, score = t.claim(p)
            checks.append(f'example : {rule} {score} := by decide +kernel')
        t.check_lean(t.certificate(t.jazz()).replace('def submitted', '\n'.join(checks)+'\ndef submitted'))

    def test_tampered_proof_rejected(self):
        p = t.tihai()
        p.voices[0].pop()
        with self.assertRaisesRegex(RuntimeError, 'Lean verification failed'):
            t.check_lean(t.certificate(p))
