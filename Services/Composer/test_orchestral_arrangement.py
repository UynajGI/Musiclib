from copy import deepcopy
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from xml.etree import ElementTree

from examples import composer_orchestral as example
from Services.Composer import Note, Plan, Rest, current, read_project, solve, verify, verify_plan
from Services.Composer.ensemble import expand_ensemble


SHIFTS = {'clarinet_bb': 2, 'trumpet_bb': 2, 'horn_f': 7, 'double_bass': 12}


def pitch(letter, alter, octave):
    return 12 * (int(octave) + 1) + dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[letter] + int(alter)


def concert(event):
    return None if event['pitch'] is None else pitch(**event['pitch'])


def voices(version):
    names = version['spec']['generator']['plan']['names']
    return dict(zip(names, version['score']['voices'], strict=True))


class OrchestralArrangement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.projects = example.run(17)
        cls.quartet, cls.chamber, cls.orchestra = map(current, cls.projects.values())

    def test_locked_material_and_actual_doublings(self):
        quartet, chamber, orchestra = map(voices, (self.quartet, self.chamber, self.orchestra))
        self.assertEqual([len(quartet), len(chamber), len(orchestra)], [4, 8, 16])
        for name in quartet:
            self.assertEqual(quartet[name], chamber[name])
        self.assertEqual([p for p in chamber if chamber[p] != orchestra[p]], ['oboe'])
        for version in (self.quartet, self.chamber, self.orchestra):
            frozen = version['spec']['generator']
            plan = Plan.restore(frozen['plan'])
            self.assertEqual(frozen['harmony'], list(example.CHORDS))
            self.assertEqual(plan.data['locks']['violin1'], ['duration', 'onset', 'pitch', 'rest'])
            self.assertEqual(verify_plan(plan, version['score'], frozen['harmony']), frozen['evidence'])
            self.assertEqual(verify(version['score'], version['spec'])['status'], 'passed')
        for source, target, semitones in [('violin1', 'flute1', 12), ('viola', 'clarinet1', 0),
                                           ('oboe', 'flute2', 12), ('bassoon', 'clarinet2', 12),
                                           ('viola', 'horn1', 0), ('cello', 'contrabass', -12)]:
            for a, b in zip(orchestra[source], orchestra[target], strict=True):
                self.assertEqual(a['duration'], b['duration'])
                self.assertEqual(concert(b), None if concert(a) is None else concert(a) + semitones)
        self.assertIsNone(concert(orchestra['flute1'][-1]))
        self.assertEqual([concert(e) for e in orchestra['tuba']], [36, None, 41, None, 43, None, 36, None])
        self.assertEqual(len({e['id'] for line in orchestra.values() for e in line}), sum(map(len, orchestra.values())))

    def test_conflicts_and_reassignment(self):
        frozen = self.quartet['spec']['generator']
        args = Plan.restore(frozen['plan']), self.quartet['score'], frozen['harmony']
        busy = dict(instrument='flute', player='violin1')
        doubling = {'solo': ('violin1', 1)}
        failed, report = expand_ensemble(*args, {'solo': [busy, 'cello']}, doublings=doubling)
        self.assertIsNone(failed)
        self.assertEqual(report['status'], 'infeasible_in_domain')
        self.assertIn('player_conflict:violin1', report['attempts'][0]['rules'])
        result, report = expand_ensemble(*args, {'solo': [busy, 'cello', 'flute']}, doublings=doubling)
        self.assertTrue(result.feasible)
        self.assertEqual(report['assignment']['solo'], 'flute')
        self.assertEqual([r['status'] for r in report['attempts']], ['infeasible_in_domain'] * 2 + ['feasible'])
        self.assertEqual(result.candidates[0].score['voices'][:4], args[1]['voices'])
        silent, report = expand_ensemble(*args, {'solo': ['flute']}, lines={'solo': [Rest(16)]})
        self.assertIsNone(silent)
        self.assertIn('player_active:solo', report['attempts'][0]['rules'])

    def test_reject_locked_replacement_and_changed_scores(self):
        source = deepcopy(self.quartet)
        frozen = source['spec']['generator']
        args = Plan.restore(frozen['plan']), source['score'], frozen['harmony'], {'solo': ['flute']}
        doubling = {'solo': ('violin1', 1)}
        with self.assertRaisesRegex(ValueError, 'locked material: violin1'):
            expand_ensemble(*args, doublings=doubling, replacements={'violin1': [Rest(16)]})
        self.assertEqual(source, self.quartet)
        source['score']['voices'][0][0]['pitch']['alter'] += 1
        with self.assertRaisesRegex(ValueError, 'invalid source score'):
            expand_ensemble(*args, doublings=doubling)
        score = deepcopy(self.orchestra['score'])
        frozen = self.orchestra['spec']['generator']
        index = frozen['plan']['names'].index('flute1')
        score['voices'][index][0]['pitch']['octave'] += 1
        altered = deepcopy(frozen['plan'])
        altered['ensemble']['flute1']['player'] = 'violin1'
        check = verify_plan(Plan.restore(altered), score, frozen['harmony'])
        self.assertTrue({'return', 'player_conflict:violin1', 'polyphony:violin1', 'player_range:flute1'}
                        <= {row['kind'] for row in check['violations']})

    def test_polymeter_replacement_and_selected_harmony(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'lead': (60, 72)})
        plan = plan.polymeter('lead', meter=(3, 4), bars=4, rhythms=[[Note(k, 3)] for k in (60, 64, 67, 60)])
        plan = plan.harmony(['I', 'V']).ensemble({'lead': 'violin'})
        source = solve(plan, seed=9, max_solutions=1).candidates[0]
        args = plan, source.score, source.harmony, {'solo': ['flute']}
        doubling = {'solo': ('lead', 1)}
        for replacement in (None, {'lead': [Note(62, 3)] * 4}):
            with self.subTest(replacement=replacement):
                result, report = expand_ensemble(*args, doublings=doubling, replacements=replacement)
                self.assertEqual(report['status'], 'feasible')
                version = current(result.select(result.candidates[0]).commit())
                frozen = version['spec']['generator']
                restored = Plan.restore(frozen['plan'])
                self.assertEqual(restored.part_boundaries('lead'), (0, 3, 6, 9, 12))
                self.assertEqual(restored.part_boundaries('solo'), restored.part_boundaries('lead'))
                self.assertEqual(frozen['harmony'], source.harmony)
                other = ['V' if s == 'I' else 'I' for s in source.harmony]
                self.assertEqual(verify_plan(plan, source.score, other)['status'], 'passed')
                self.assertNotEqual(verify_plan(restored, version['score'], other)['status'], 'passed')
                if replacement:
                    self.assertEqual(list(map(concert, voices(version)['solo'])), [74] * 4)
                else:
                    self.assertEqual(voices(version)['lead'], source.score['voices'][0])
        with self.assertRaisesRegex(ValueError, 'fill each part bar'):
            expand_ensemble(*args, doublings=doubling, replacements={'lead': [Note(62, 4)] * 3})

    def test_bound_material_and_edit_locks(self):
        voice = voices(self.quartet)['viola']
        material = dict(version=1, voices=[voice])
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 4)],
                    parts={'exact': (48, 67), 'loop': (48, 67), 'free': (60, 72)})
        plan = plan.bind('exact', score=material).bind('loop', score=dict(version=1, voices=[voice[:2]]), fit='loop')
        plan = plan.line('free', [Note(duration=4)] * 4).ensemble({'exact': 'viola', 'loop': 'viola', 'free': 'violin'})
        result = solve(plan, seed=2, max_solutions=1)
        selected = result.select(result.candidates[0])
        project = selected.commit()
        choices = {'solo': ['flute']}
        doubling = {'solo': ('free', 0)}
        for part in ('exact', 'loop'):
            with self.assertRaisesRegex(ValueError, 'locked material: ' + part):
                expand_ensemble(plan, selected.candidate.score, selected.candidate.harmony, choices,
                                doublings=doubling, replacements={part: [Note(60, 4)] * 4})
        edited = selected.reopen(part='free', beats=(0, 4), fields=['pitch'])
        revision = solve(edited, seed=7, max_solutions=1)
        parent = current(revision.select(revision.candidates[0]).commit(project))
        args = edited, parent['score'], parent['spec']['generator']['harmony'], choices
        with self.assertRaisesRegex(ValueError, 'locked material: free'):
            expand_ensemble(*args, doublings=doubling, replacements={'free': [Note(60, 4)] * 4})
        expanded, report = expand_ensemble(*args, doublings=doubling)
        self.assertEqual(report['status'], 'feasible')
        version = current(expanded.select(expanded.candidates[0]).commit())
        frozen = version['spec']['generator']
        self.assertEqual(version['score']['voices'][:3], parent['score']['voices'])
        self.assertEqual(frozen['plan']['bindings'], plan.data['bindings'])
        self.assertEqual(frozen['plan']['locks']['free'], ['duration', 'onset', 'pitch', 'rest'])
        self.assertEqual(verify(version['score'], version['spec'])['status'], 'passed')
        with self.assertRaisesRegex(ValueError, 'locked material: free'):
            expand_ensemble(Plan.restore(frozen['plan']), version['score'], frozen['harmony'], {'wind': ['oboe']},
                            doublings={'wind': ('free', 0)}, replacements={'free': [Note(60, 4)] * 4})

    def test_external_example_and_written_parts(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            script = root / 'arrange.py'
            script.write_bytes(Path(example.__file__).read_bytes())
            theme = (67, *example.THEME[1:])
            subprocess.run([sys.executable, str(script), '22', 'result', '--tempo', '120', '--answer', '1', '3',
                            '--theme', *map(str, theme)], check=True, cwd=root,
                           env=dict(os.environ, PYTHONPATH=str(Path(__file__).resolve().parents[2])))
            output = root / 'result'
            for stage, count in [('quartet', 4), ('chamber', 8), ('orchestra', 16)]:
                version = current(read_project(output / (stage + '.json')))
                self.assertEqual(len(voices(version)), count)
                self.check_written_parts(output / (stage + '.musicxml'), version, list(voices(version)))
                self.assertEqual(tuple(map(concert, voices(version)['violin1'][:-1])), theme)
            self.assertEqual(list(map(concert, voices(version)['oboe'])),
                             [None, 60, 67, None, 65, 60, None, 67, 62, None, 60, 67])
            self.assertEqual(version['spec']['generator']['plan']['bpm'], 120)
            for name in voices(version):
                self.check_written_parts(output / (name + '.musicxml'), version, [name])

    def test_reject_changed_musicxml_files(self):
        with TemporaryDirectory() as folder:
            output = Path(folder)
            example.export(self.projects, output)
            parts = dict(example.individual_parts(self.orchestra))
            path = output / 'quartet.musicxml'
            xml = ElementTree.parse(path)
            xml.find('part/measure/note/pitch/alter').text = '1'
            xml.write(path)
            with self.assertRaisesRegex(ValueError, 'quartet.musicxml .*event 1: pitch mismatch'):
                example.verify_musicxml(path, self.quartet)

            path = output / 'chamber.musicxml'
            xml = ElementTree.parse(path)
            durations = xml.findall('part/measure/note/duration')
            durations[0].text, durations[2].text = durations[2].text, durations[0].text
            xml.write(path)
            with self.assertRaisesRegex(ValueError, 'chamber.musicxml .*event 1: duration mismatch'):
                example.verify_musicxml(path, self.chamber)

            path = output / 'orchestra.musicxml'
            xml = ElementTree.parse(path)
            oboe = xml.findall('part')[list(voices(self.orchestra)).index('oboe')]
            rest, note = oboe.findall('measure/note')[:2]
            rest.remove(rest.find('rest'))
            rest.insert(0, deepcopy(note.find('pitch')))
            xml.write(path)
            with self.assertRaisesRegex(ValueError, 'orchestra.musicxml .*oboe event 1: pitch mismatch'):
                example.verify_musicxml(path, self.orchestra)

            path = output / 'clarinet2.musicxml'
            path.write_bytes((output / 'clarinet1.musicxml').read_bytes())
            with self.assertRaisesRegex(ValueError, 'clarinet2.musicxml .*event count mismatch'):
                example.verify_musicxml(path, parts['clarinet2'])

            path = output / 'contrabass.musicxml'
            xml = ElementTree.parse(path)
            xml.find('part/measure/attributes/transpose/octave-change').text = '0'
            for octave in xml.findall('part/measure/note/pitch/octave'):
                octave.text = str(int(octave.text) - 1)
            xml.write(path)
            with self.assertRaisesRegex(ValueError, 'contrabass.musicxml .*transposition mismatch'):
                example.verify_musicxml(path, parts['contrabass'])

    def check_written_parts(self, path, version, names):
        spec = version['spec']
        lines = voices(version)
        instruments = dict(zip(lines, spec['instruments'], strict=True))
        rows = {r['event']: r for r in spec['generator']['evidence']['players']}
        self.assertEqual(len({r['player'] for r in rows.values()}), len(lines))
        root = ElementTree.parse(path)
        labels = root.findall('part-list/score-part')
        for name, label, part in zip(names, labels, root.findall('part'), strict=True):
            line, instrument = lines[name], instruments[name]
            self.assertEqual(label.get('id'), part.get('id'))
            self.assertEqual(label.findtext('part-name'), instrument['name'])
            shift = SHIFTS.get(instrument['name'], 0)
            attrs = part.find('measure/attributes')
            self.assertEqual(int(attrs.findtext('transpose/chromatic', '0')) +
                             12 * int(attrs.findtext('transpose/octave-change', '0')), -shift)
            divisions = int(attrs.findtext('divisions'))
            for event, note in zip(line, part.findall('measure/note'), strict=True):
                self.assertEqual(Fraction(int(note.findtext('duration')), divisions), Fraction(*event['duration']))
                if concert(event) is None:
                    self.assertIsNotNone(note.find('rest'))
                    continue
                written = pitch(*(note.findtext('pitch/' + k) for k in ('step', 'alter', 'octave')))
                self.assertEqual(written, concert(event) + shift)
                row = rows[event['id']]
                self.assertEqual((row['part'], row['concert'], row['written']), (name, concert(event), written))
                lo, hi = instrument['range']
                self.assertTrue(lo <= concert(event) <= hi)


if __name__ == '__main__':
    unittest.main()
