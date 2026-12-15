from copy import deepcopy
from io import BytesIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import mido
import composer as c


def material(text):
    notes = [dict(id=f'input-{i}', pitch=dict(letter=letter, alter=int(letter == 'F'), octave=5), duration=[1, 1])
             for i, letter in enumerate(text)]
    return dict(version=1, voices=[notes])


class Workflows(unittest.TestCase):
    def test_sdk_entrypoints(self):
        root = Path(__file__).resolve().parents[2]
        for args in (['-c','from Services.Composer import cli, render, native_audio, experiments'],
                     ['-m','Services.Composer.cli','prepare','96 BPM'],
                     ['Services/Composer/cli.py','prepare','96 BPM']):
            subprocess.run([sys.executable,*args],cwd=root,check=True,capture_output=True)

    def test_quartet(self):
        for engine in ('rule', 'constraint'):
            accompaniments = []
            for motif in ('DFEAGFED', 'DGFBAEFD'):
                source = material(motif)
                project = c.prepare('D 大调弦乐四重奏，4/4 拍，32 小节，96 BPM', source)
                frozen = deepcopy(project)
                candidates = c.compose(project, seed=17, backend_name=engine)
                self.assertEqual(project, frozen)
                self.assertEqual(len(candidates), 2)
                for candidate in candidates:
                    voices = candidate['score']['voices']
                    self.assertEqual(voices[0][:8], source['voices'][0])
                    self.assertEqual([len(line) for line in voices], [128] * 4)
                    self.assertTrue(all(len(w['pairs']) == 6 for w in candidate['verification']['ensemble_check']['four_voice_windows']))
                self.assertNotEqual(*[c.certificate_bundle(c.new_project('projection', x['score']))['score_data'] for x in candidates])
                selected = c.select(project, candidates, 'c2')
                accompaniments.append(c.certificate_bundle(project)['score_data']['voices'][1:])
                revised = c.rewrite_middle(project)
                for a, b in zip(selected['score']['voices'], revised['score']['voices']):
                    self.assertEqual(a[:32] + a[96:], b[:32] + b[96:])
                proof = c.generate_lean_certificate(project)
                self.assertIn('theorem quartet',proof)
                for start in range(32,96,16):
                    self.assertIn(f'viola_inversion_{start} :\n    ((tracks.drop 2).take 1)',proof)
                    self.assertIn(f'violin_imitation_{start+8} :\n    ((tracks.drop 0).take 1)',proof)
                self.assertIn('(xs.drop 88).take 7',proof)
                self.assertTrue(revised['operation']['changed_event_ids'])
                explanation = c.explain(revised,'q3-e033')
                self.assertEqual(explanation['analysis']['section'],'development')
                self.assertEqual(explanation['analysis']['bar'],9)
                self.assertEqual(explanation['analysis']['source_event'],source['voices'][0][0])
                self.assertEqual(explanation['original_decision']['offset'],32)
                self.assertTrue(explanation['original_decision']['domain'])
                brief = c.explain_event(revised,'q3-e033')
                self.assertIn('调内倒影',brief['summary'])
                self.assertNotIn('generation_record',brief)
                self.assertEqual(brief['original_selection']['candidate'],'c2')
                self.assertEqual(brief['source']['event_id'],source['voices'][0][0]['id'])
                for beat in (31, 95, 96, 127):
                    score = deepcopy(revised['score'])
                    score['voices'][0][beat]['pitch']['alter'] += 1
                    self.assertEqual(c.verify(score, revised['spec'])['status'], 'failed')
            self.assertNotEqual(*accompaniments)

    def test_locked_return_conflict(self):
        q = c.generate('quartet-32', count=1)
        version = c.rewrite_middle(q)
        frozen = deepcopy(q)
        spec = deepcopy(version['spec'])
        target = version['score']['voices'][0][96]
        spec['controls']['hard'].append(dict(id='new-first', kind='event_pitch', target=dict(event_id=target['id']),
                                           value=c._pitch_from_midi(70), source=dict(kind='user')))
        report = c.verify(version['score'],spec)
        conflict = next(e for e in report['violations'] if e['kind']=='lock_hard_conflict')
        self.assertEqual((conflict['voice'],conflict['beat']),(0,'96'))
        self.assertEqual(len(conflict['sources']),2)
        self.assertEqual(q,frozen)
        score = deepcopy(version['score'])
        score['voices'][0][96]['id'] = 'replacement'
        issues = c.verify(score, spec)['violations']
        self.assertTrue(any(i['kind'] == 'lock_hard_conflict' and i.get('missing') for i in issues))
        self.assertIn('missing_locked_event', [i['kind'] for i in issues])

    def test_drum_constraints_and_chord_input(self):
        song = c.current(c.generate('song', material=dict(chords=[0,7,5,3,2,4,7,0])))
        self.assertEqual(song['spec']['material']['theme'], [65,69,72,69,63,67,70,67])
        beat = song['score']['voices'][3][16]
        spec = deepcopy(song['spec'])
        for label, value in [('hit', beat['pitch']), ('rest', None)]:
            spec['controls']['hard'].append(dict(id=label, kind='event_pitch', target=dict(event_id=beat['id']),
                                                value=value, source=dict(kind=label)))
        issues = c.verify(song['score'], spec)['violations']
        conflict = next(i for i in issues if i['kind'] == 'hard_constraint_conflict')
        self.assertEqual((conflict['voice'], conflict['beat']), (3, '16'))
        self.assertEqual([s['kind'] for s in conflict['sources']], ['hit','rest'])

    def test_literal_and_structured_input(self):
        text = '用给定的2小节主题写D大调弦乐四重奏。开头8小节，中间16小节，最后8小节。4/4拍，每分钟 96 个四分音符。'
        spec = c.prepare(text)
        hard = {item['kind']:item['value'] for item in spec['controls']['hard']}
        self.assertEqual(hard,dict(key='D major',voice_count=4,meter=[4,4],tempo=96))
        canonical = c.current(c.generate('quartet-32',spec=spec,count=1))
        self.assertEqual(c.tempo(canonical),96)
        self.assertEqual(canonical['score'],c.current(c.generate('quartet-32',count=1))['score'])
        with self.assertRaisesRegex(ValueError,'hard_constraint_conflict'):
            c.generate('quartet-32',spec=c.prepare('96 BPM，100 BPM'),count=1)
        for key in ('C 大调','降D大调','D minor','D大调，C大调'):
            with self.assertRaisesRegex(ValueError,'hard_constraint_conflict.*requires D major'):
                c.generate('quartet-32',spec=c.prepare(key+'弦乐四重奏，4/4 拍，32 小节，96 BPM'),count=1)

    def test_structured_tempo_and_parent_constraints(self):
        spec = c.prepare('')
        spec['rules'] = [dict(id='tempo',value=108)]
        q = c.generate('quartet-32',spec=spec,count=1)
        self.assertEqual(c.tempo(c.current(q)),108)
        revised = c.rewrite_middle(q)
        unlocked = deepcopy(revised['spec'])
        unlocked['controls']['locked'].clear()
        with self.assertRaisesRegex(ValueError,'removed a parent constraint'):
            c.rewrite(q,deepcopy(revised['score']),writable=[],spec=unlocked)
        self.assertEqual(c.current(q), revised)
        self.assertEqual(c.tempo(c.current(c.generate('film',spec=spec,count=1))),108)

    def test_finite_domain(self):
        spec = c.prepare('')
        spec['controls']['preferences'].append(dict(id='D',kind='pitch_class',value=2,weight=[1,3],source={}))
        domain = [material(x) for x in ('FE','DE','DD','DD')]
        single = c.search_domain(spec,domain[:2])
        self.assertEqual(single['best_explored'],[1])
        self.assertEqual(single['rows'][0]['exact_cost'],[2,3])
        tied = c.search_domain(spec,domain)
        self.assertEqual(tied['best_explored'],[2,3])
        self.assertEqual(tied['status'],'optimal_in_domain')
        partial = c.search_domain(spec,domain,limit=1)
        self.assertTrue(partial['feasible'])
        self.assertEqual((partial['status'],partial['remaining']),('budget_exhausted',3))
        spec['controls']['hard'].append(dict(id='need-C',kind='pitch_class',value=0,source={}))
        self.assertEqual(c.search_domain(spec,domain)['status'],'infeasible_in_domain')

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            def run(*argv):
                subprocess.run([sys.executable, str(Path(__file__).with_name('cli.py').resolve()), *argv], cwd=d, check=True)
            run('generate', 'quartet-32', 'q.json', '--seed', '17', '--select', 'c2')
            run('rewrite-middle', 'q.json', 'r.json')
            run('export', 'r.json', 'midi', 'q.mid')
            midi = mido.MidiFile(file=BytesIO((Path(d) / 'q.mid').read_bytes()))
            self.assertEqual([m.program for track in midi.tracks for m in track if m.type == 'program_change'], [40,40,41,42])
            self.assertAlmostEqual(midi.length, 80)
            self.assertEqual([m.tempo for track in midi.tracks for m in track if m.type == 'set_tempo'], [625000])
            run('package', 'r.json', 'q.zip')
            run('replay-package', 'q.zip')
