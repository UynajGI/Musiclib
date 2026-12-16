from copy import deepcopy
from fractions import Fraction
from io import BytesIO
import json
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
import wave

from Services.Composer import (Chord, Grammar, Note, Plan, Rest, acceptance, build_score,
                               check_coverage, compile_plan, composer as c, current, final_degree,
                               generator_certificate, harmony_at, learn_style, music_rule, release,
                               reopen, solve, verify, verify_plan)
from Services.Composer.generator_harmony import analyze, spelled
from Services.Composer.generator_proof import replay_generator
from Services.Composer.render import render, wave_metrics


def satb():
    return Plan(key='C major', meter=(2, 4), sections=[('close', 1)],
                parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}).progression(
                    [(1, 'V7'), (1, 'I')], cadence='perfectAuthentic', chorale=True)


def fingerprints(result):
    return {c.digest([x.score, x.harmony]) for x in result.candidates}


class RenderRegression(unittest.TestCase):
    def test_recording_activity_checks(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'voice.wav'
            for sample, silent, message in [(0, False, 'silent'), (256, True, 'unexpected activity'),
                                            (32767, False, 'clipped'), (-32768, True, 'clipped')]:
                with wave.open(str(path), 'wb') as output:
                    output.setparams((1, 2, 44100, 0, 'NONE', 'not compressed'))
                    output.writeframes(sample.to_bytes(2, 'little', signed=True) * 512)
                with self.assertRaisesRegex(ValueError, message):
                    wave_metrics(path, expect_silence=silent)

    @unittest.skipUnless(os.getenv('COMPOSER_SOUNDFONT'), 'set COMPOSER_SOUNDFONT for full rendering')
    def test_render_silent_texture(self):
        import mido
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (48, 48)})
        result = solve(plan.texture('y', 'A', 'silent'))
        project = result.select(result.candidates[0]).commit()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            report = render(project, root, os.environ['COMPOSER_SOUNDFONT'])
            self.assertEqual(report, json.loads((root / 'render-report.json').read_text(encoding='utf-8')))
            sounding, silent = report['voices']
            self.assertEqual(report['note_count'], 1)
            self.assertIsNotNone(report['full_score']['first_active_frame'])
            self.assertIsNotNone(sounding['onset_error_frames'])
            self.assertEqual(report['voice_onset_error_spread_frames'], 0)
            self.assertEqual((silent['midi'], silent['wav']), ('voice-02.mid', 'voice-02.wav'))
            midi = mido.MidiFile(root / silent['midi'])
            self.assertFalse(any(event.type == 'note_on' for event in midi))
            self.assertAlmostEqual(midi.length, 2 * 60 / report['tempo_bpm'])
            self.assertGreaterEqual(silent['frames'], report['full_score']['minimum_notated_frames'])
            self.assertEqual(silent['clipped_samples'], 0)
            for key in ('first_active_frame', 'last_active_frame', 'expected_onset_frame', 'onset_error_frames'):
                self.assertIsNone(silent[key])
            with self.assertRaisesRegex(ValueError, 'silent'):
                wave_metrics(root / silent['wav'])
            with self.assertRaisesRegex(ValueError, 'unexpected activity'):
                wave_metrics(root / sounding['wav'], expect_silence=True)


class GeneratorRegression(unittest.TestCase):
    def test_reopen_rest_and_pitch(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        result = solve(plan.rhythm('x', [[Rest()], [Note(60)]]), max_solutions=None)
        parents = {r.score['voices'][0][0]['pitch'] is None: result.select(r) for r in result.candidates}
        rule = music_rule('avoid', 'pitch', 'x', allowed=[61])
        for rest, parent in parents.items():
            project = parent.commit()
            edit = parent.reopen(part='x', beats=(0, 1), fields=['pitch', 'rest'])
            revised = solve(edit.require(final_degree('x', 1) if rest else rule), max_solutions=None)
            chosen, = revised.candidates
            pitch = chosen.score['voices'][0][0]['pitch']
            self.assertEqual(None if pitch is None else c._midi_pitch(pitch), 60 if rest else None)
            revised.select(chosen).commit(project)
            proof = replay_generator(current(project), current(project, 'v1'))
            self.assertEqual(proof['program'], 'passed')
        soft = solve(parents[False].reopen(part='x', beats=(0, 1), fields=['pitch', 'rest']).prefer(rule, [1, 3]),
                     max_solutions=None)
        self.assertEqual({r.cost for r in soft.candidates}, {0, Fraction(1, 3)})

    def test_reopen_windows_and_locks(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        rows = [[a, b] for a in (Rest(), Note(60)) for b in (Rest(), Note(60))]
        result = solve(plan.rhythm('x', rows + [[Note(60, 2)]]), max_solutions=None)
        parent = result.select(next(r for r in result.candidates if all(e['pitch'] is None for e in r.score['voices'][0])))
        pitch = parent.reopen(part='x', beats=(0, 2), fields=['pitch'])
        edit = reopen(pitch, part='x', beats=(0, 1), fields=['rest'])
        self.assertEqual(len(compile_plan(edit).rhythm['r:x:0']), 2)
        self.assertEqual({tuple(e['pitch'] is None for e in r.score['voices'][0]) for r in solve(edit).candidates},
                         {(True, True), (False, True)})
        for locked in (pitch, edit.lock('x', ['pitch']), edit.lock('x', ['rest'])):
            self.assertEqual(len(compile_plan(locked).rhythm['r:x:0']), 1)
            self.assertEqual([r.score for r in solve(locked).candidates], [parent.candidate.score])

    def test_reopen_legacy_domain_replay(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        result = solve(plan.rhythm('x', [[Rest()], [Note(60)]]), max_solutions=None)
        parent = result.select(next(r for r in result.candidates if r.score['voices'][0][0]['pitch'] is None))
        project = parent.commit()
        edit = parent.reopen(part='x', beats=(0, 1), fields=['pitch', 'rest'])
        legacy = solve(edit, max_solutions=1)
        legacy.record['algorithm'] = 'finite-domain-v1'
        legacy.record['rhythm']['r:x:0'] = legacy.record['rhythm']['r:x:0'][:1]
        legacy.select(legacy.candidates[0]).commit(project)
        self.assertEqual(replay_generator(current(project), current(project, 'v1'))['program'], 'passed')

    def test_contextual_proposal(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)], parts={'lead': (60, 60)})
        grammar = Grammar.bar(2, [(1, 'C(2)', {'section': 'A'})])
        plan = base.propose('lead', grammar)
        result = solve(plan, max_solutions=None)
        row, = result.candidates
        self.assertEqual(row.evidence, verify_plan(plan, row.score, row.harmony))
        self.assertEqual([len(e['matches']) for e in row.evidence['grammar']], [1, 0])
        self.assertEqual(result.record['rhythm']['r:lead:1'], compile_plan(base).rhythm['r:lead:1'])
        proof = replay_generator(current(result.select(row).commit()), None)
        self.assertEqual(proof, generator_certificate(plan, row.score, row.harmony))
        self.assertEqual(proof['program'], 'passed')
        self.assertEqual(fingerprints(solve(base)), fingerprints(result))
        with self.assertRaisesRegex(ValueError, 'context'):
            solve(base.require(grammar))
        for body, reason in [('C(1)', 'length'), ('bar', 'depth'), ('missing', 'unknown grammar token')]:
            invalid = Grammar.bar(2, [(1, 'C(2)', {'section': 'A'}), (1, body, {'section': 'B'})])
            with self.assertRaisesRegex(ValueError, reason):
                solve(base.propose('lead', invalid))

    def test_chorale_spelled_resolution(self):
        harmonies = ['I7', 'V7/IV']
        keys = [(71, 70), (67, 67), (64, 64), (48, 48)]
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)})
        held = plan.progression([(1, 'I7'), (1, 'I7')], chorale=True)
        for part, pair in zip('satb', keys):
            plan = plan.line(part, [Note([k], 1) for k in pair])
            held = held.line(part, [Note([pair[0]], 1)] * 2)
        result = solve(held)
        item, = result.candidates
        positive = replay_generator(current(result.select(item).commit()), None)
        self.assertIn('= true := by decide', positive['source'].split('theorem chorale_checked')[1])
        slots = [(1, h) for h in harmonies]
        strict = plan.progression(slots, chorale=True)
        score = build_score([list(pair) for pair in keys])
        for voice, pair in zip(score['voices'], keys):
            for event, h, k in zip(voice, harmonies, pair):
                event['pitch'] = spelled(analyze('C major', h), k)
        for propagate in (True, False):
            self.assertFalse(solve(strict, propagate=propagate).feasible)
        report = verify_plan(strict, score, harmonies)
        self.assertEqual([e['kind'] for e in report['violations']], ['resolution'])
        proof = generator_certificate(strict, score, harmonies)
        self.assertIn('= false := by decide', proof['source'].split('theorem chorale_checked')[1])
        ordinary = solve(plan.progression(slots))
        self.assertTrue(ordinary.feasible)
        self.assertEqual(replay_generator(current(ordinary.select(ordinary.candidates[0]).commit()), None)['program'], 'passed')


class Composition(unittest.TestCase):
    def test_chorale(self):
        plan = satb()
        result = solve(plan, max_solutions=1)
        self.assertTrue(result.feasible)
        chosen = result.candidates[0]
        self.assertEqual(chosen.harmony, ['V7', 'I'])
        score = build_score([[71, 72], [65, 64], [62, 60], [43, 48]])
        cert = generator_certificate(plan, score, chosen.harmony)
        self.assertEqual(cert['program'], 'passed')
        self.assertIn('Harmony.cadentialScore Harmony.chorale certifiedScore harmonicPlan', cert['source'])
        for vi, index, key, violation in [(1, 1, 67, 'resolution'), (0, 1, 67, 'resolution'),
                                          (3, 0, 41, 'actual_inversion')]:
            bad = deepcopy(score)
            bad['voices'][vi][index]['pitch'] = c._pitch_from_midi(key)
            report = verify_plan(plan, bad, chosen.harmony)
            self.assertIn(violation, {v['kind'] for v in report['violations']})
            proof = generator_certificate(plan, bad, chosen.harmony)
            self.assertIn('= false := by decide', proof['source'].split('theorem chorale_checked')[1])

    def test_inversions_and_secondary(self):
        self.assertEqual(Chord('V9/V', 2).tones('C major'), [2, 6, 9, 0, 4])
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (47, 67)})
        for chord, key in [(Chord('I', 1), 64), (Chord('I', 2), 55), (Chord('V7', 3), 53)]:
            p = plan.progression([(2, chord)])
            r = solve(p, max_solutions=None)
            self.assertTrue(r.feasible)
            self.assertTrue(all(x.evidence['harmony'][0]['bass'] % 12 == key % 12 for x in r.candidates))
        p = plan.progression([(1, 'V7/V'), (1, 'V')]).rhythm('x', [[1, 1]])
        self.assertTrue(solve(p).feasible)
        self.assertFalse(solve(p.progression([(1, 'V7/V'), (1, 'I')])).feasible)

    def test_bass_changes_inside_span(self):
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'lead':(60,72),'bass':(48,55)})
        plan = plan.progression([(2,'I')]).line('lead',[Note(64,2)])
        plan = plan.line('bass',[Note(48),Note([48,52])])
        fast, slow = [solve(plan,propagate=p,max_solutions=None) for p in (True,False)]
        self.assertEqual(fingerprints(fast), fingerprints(slow))
        self.assertEqual(len(fast.candidates),1)
        item = fast.candidates[0]
        bad = deepcopy(item.score)
        bad['voices'][1][1]['pitch'] = c._pitch_from_midi(52)
        report = verify_plan(plan,bad,item.harmony)
        self.assertEqual([w['valid'] for w in report['harmony'][0]['bass_windows']],[True,False])
        self.assertIn('actual_inversion',{x['kind'] for x in report['violations']})
        proof = generator_certificate(plan,bad,item.harmony)
        self.assertIn('= false := by decide',proof['source'].split('theorem span_0_checked')[1])

    def test_bass_role_follows_inversion(self):
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'lead':(60,72),'bass':(48,55)})
        plan = plan.progression([(2,Chord('I',1))]).texture('bass','A','bass')
        result = solve(plan,max_solutions=None)
        self.assertTrue(result.feasible)
        self.assertEqual({x.evidence['harmony'][0]['bass'] for x in result.candidates},{52})

    def test_upper_passing_tone_and_crossing(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'lead': (47, 64), 'bass': (48, 48)})
        plan = plan.progression([(2, 'I')]).line('bass', [Note(48, 2)])
        plan = plan.line('lead', [Note(60, '1/2'), Note([47, 62], '1/2'), Note(64)])
        fast, slow = [solve(plan, propagate=p, max_solutions=None) for p in (True, False)]
        self.assertEqual(fingerprints(fast), fingerprints(slow))
        self.assertEqual(len(fast.candidates), 1)
        item = fast.candidates[0]
        self.assertEqual(c._midi_pitch(item.score['voices'][0][1]['pitch']), 62)
        windows = item.evidence['harmony'][0]['bass_windows']
        self.assertEqual([w['bass'] for w in windows], [48, 48, 48])
        proof = generator_certificate(plan, item.score, item.harmony)
        self.assertIn('= true := by decide', proof['source'].split('theorem span_0_checked')[1])
        crossed = deepcopy(item.score)
        crossed['voices'][0][1]['pitch'] = c._pitch_from_midi(47)
        report = verify_plan(plan, crossed, item.harmony)
        self.assertEqual([v['kind'] for v in report['violations']], ['actual_inversion'])
        self.assertEqual(report['harmony'][0]['bass_windows'][1]['bass'], 47)
        proof = generator_certificate(plan, crossed, item.harmony)
        self.assertIn('= false := by decide', proof['source'].split('theorem span_0_checked')[1])

    def test_joint_support(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'x': (60, 64), 'y': (48, 55)})
        plan = plan.progression([(1, ['I', 'V']), (1, 'V')], functional=False)
        plan = plan.rhythm('x', [[Note(60, 2)], [Note([60, 61]), Note(62)]])
        plan = plan.rhythm('y', [[Note(48), Note(55)], [Note(48, 2)]])
        plan = plan.require(music_rule('dyad', 'vertical', 'x', 'y', allowed=[7, 12]))
        fast, slow = [solve(plan, max_solutions=None, propagate=p) for p in (True, False)]
        self.assertTrue(fast.feasible)
        self.assertEqual(fingerprints(fast), fingerprints(slow))
        self.assertLess(fast.record['nodes'], slow.record['nodes'])
        cuts = [x['variable'] for x in fast.record['deletions'] if x.get('phase') == 'rhythm' and x['node'] == 1]
        self.assertTrue(all(any(v.startswith(prefix) for v in cuts) for prefix in ('r:', 'h:', '(')))

    def test_delayed_canon(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (60, 62), 'y': (67, 70)})
        plan = plan.line('x', [Rest(), Note(60), Note(62), Rest()])
        plan = plan.canon('x', 'y', delay=1, transpose=7)
        item = solve(plan).candidates[0]
        self.assertEqual([e['pitch'] is None for e in item.score['voices'][1]], [True, True, False, False])
        self.assertEqual(c._midi_pitch(item.score['voices'][1][-1]['pitch']), 69)
        bad = deepcopy(item.score)
        bad['voices'][1][-1]['pitch'] = c._pitch_from_midi(70)
        self.assertIn('motive', {v['kind'] for v in verify_plan(plan, bad, item.harmony)['violations']})
        cert = generator_certificate(plan, item.score, item.harmony)
        self.assertIn('phraseSlice', cert['source'])
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            check_coverage(plan, cert['source'].replace('theorem motive_0_checked', 'theorem other'))

    def test_phrase_and_sequence(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (60, 72)})
        plan = plan.phrase('x', 'A', Grammar.bar(4, [(1, 'S(1) A(1) C(1) S(1)')]))
        item = solve(plan.contour('x', 'A', peak=2, ending=1)).candidates[0]
        self.assertTrue(item.evidence['grammar'][0]['matches'])
        plan = plan.phrase('x', 'A', Grammar.bar(4, [(1, 'X(1) X(1) X(1) X(1)')]))
        plan = plan.sequence('x', (0, 2), step=7, copies=1)
        item = solve(plan).candidates[0]
        self.assertIn('Phrase.sameMotive', generator_certificate(plan, item.score, item.harmony)['source'])

    def test_polyphony(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 64), 'y': (48, 48)})
        plan = plan.polyphony().line('y', [Note(48, 2)])
        passing = plan.line('x', [Note(60, '1/2'), Note(62, '1/2'), Note(64)])
        row = solve(passing).candidates[0]
        self.assertIn('Polyphony.inspectPair', generator_certificate(passing, row.score, row.harmony)['source'])
        self.assertFalse(solve(plan.line('x', [Note(60), Note(62)])).feasible)

    def test_style_order(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (60, 64)})
        plan = plan.harmony(['I', 'V']).require(harmony_at([0, 1]) == ['I', 'V'])
        plan = plan.rhythm('x', [[Note([60, 64]), Note([60, 64])]])
        models = [learn_style(build_score([xs]), license='CC0', version='1', width=2,
                              harmony=['I', 'V'], phrases=[2]) for xs in ([60,64,64,60], [64,60,60,64])]
        self.assertEqual(models[0]['counts'], models[1]['counts'])
        self.assertNotEqual(models[0]['conditional'], models[1]['conditional'])
        order = lambda p: [c.digest(x.score) for x in solve(p, max_solutions=None).candidates]
        baseline = order(plan)
        first,second = [order(plan.style(m)) for m in models]
        self.assertEqual(set(baseline), set(first))
        self.assertEqual(set(baseline), set(second))
        self.assertNotEqual(first, second)
        self.assertEqual(order(plan.style(models[0], enabled=False)), baseline)

    def test_desk(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (40, 72)})
        p = plan.orchestrate({'x': 'violin'}).line('x', [Note(40)])
        self.assertFalse(solve(p).feasible)
        self.assertIn('instrument', {r['kind'] for r in verify_plan(p, build_score([[40]]), ['I'])['violations']})

    def test_caller_rerun_and_integrity(self):
        import mido
        caller = Path(__file__).resolve().parents[2] / 'examples/composer_sections.py'
        project = runpy.run_path(str(caller))['run'](17)
        parent, child = project['versions']
        self.assertEqual(child['parent'], parent['version_id'])
        frozen = parent['spec']['generator']
        domains = frozen['record']['harmony']
        self.assertGreaterEqual(sum(len(v)>1 for v in domains.values()),2)
        self.assertTrue(frozen['plan']['enabled'])
        self.assertEqual(frozen['plan']['model']['conditional']['length'], {'4':2})
        self.assertEqual({len(o['items']) for o in frozen['record']['rhythm']['r:lead:0']}, {3,4})
        edits = [(i,j) for i,(src,dst) in enumerate(zip(parent['score']['voices'], child['score']['voices']))
                 for j,(a,b) in enumerate(zip(src,dst)) if a != b]
        self.assertEqual(edits, [(0, 6)])
        files = release.freeze(project)
        midi = mido.MidiFile(file=BytesIO(files['score.mid']))
        self.assertEqual([m.program for t in midi.tracks for m in t if m.type == 'program_change'], [40, 41, 42])
        source, names = acceptance.package_sources(project, files)['generator_proof']
        self.assertIn('Instruments.Chair.valid', source)
        self.assertIn('motive_0_checked', names)
        changed = source.replace('Instruments.Chair.valid', 'false && Instruments.Chair.valid')
        frozen = json.loads(files['generator.json'])
        frozen['source_sha256'] = c.digest(changed)
        files.update({'generator.lean':changed.encode(), 'generator.json':c.canonical(frozen)})
        with self.assertRaisesRegex(ValueError, 'reconstruction'):
            acceptance.package_sources(project, files)
        spec = deepcopy(current(project)['spec'])
        spec['instruments'][0]['program'] = 0
        self.assertEqual(verify(child['score'],spec)['status'], 'failed')
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'sections.zip'
            release.package(project, path, inputs={'seed':17}, program=caller)
            release.replay(path, False)
            self.assertEqual(release.rerun(path, trusted_program=caller)['status'], 'program-rerun-passed')

    def test_assignment_reconstruction(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 72)})
        plan = plan.progression([(1, 'I')])
        result = solve(plan, max_solutions=1)
        row = result.candidates[0]
        version = current(result.select(row).commit())
        frozen = version['spec']['generator']
        var = 'p:' + row.score['voices'][0][0]['id']
        other = 72 if row.assignment[var] == 60 else 60
        row.assignment[var] = other
        with self.assertRaisesRegex(ValueError, 'reconstruction'):
            result.select(row).commit()
        frozen['assignment'][var] = other
        frozen['record']['complete'][0]['assignment'][var] = other
        frozen['identity'] = c.digest([version['version_id'], {k:v for k,v in frozen.items() if k!='identity'}])
        with self.assertRaisesRegex(ValueError, 'reconstruction'):
            replay_generator(version, None)
