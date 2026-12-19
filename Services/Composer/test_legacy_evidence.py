import hashlib
import io
import json
import unittest
import zipfile

from Services.Composer import (Note, Plan, Rest, acceptance, composer as c, release,
                               section_cadence, solve, verify_plan)
from Services.Composer.generator_proof import _certificate, replay_generator
from Services.Composer.test_section_cadence import ANSWER, QUESTION, period
from Services.Composer.test_string_fingering import VIOLIN, plan_for


FINGERING = 'string_fingering_lean'
CADENCE = 'section_cadences_lean'


def resign(version):
    frozen = version['spec']['generator']
    frozen.pop('identity')
    frozen['identity'] = c.digest([version['version_id'], frozen])
    version['spec_sha256'] = c.digest(version['spec'])


def piece(marker, legacy):
    if marker == FINGERING:
        plan = plan_for('violin', 'x').line('x', [Note(57), Rest(2), Note(57)]).fingering(**VIOLIN)
    else:
        plan = period().line('top', [Note(k) for k in (64, 67, 67, 72)])
        plan = plan.line('bass', [Note(k) for k in (48, 43, 43, 48)])
        plan = section_cadence(section_cadence(plan, QUESTION, 'half'), ANSWER, 'perfectAuthentic')
    result = solve(plan, max_solutions=1)
    project = result.select(result.candidates[0]).commit()
    if legacy:
        version = c.current(project)
        frozen = version['spec']['generator']
        frozen['evidence']['coverage']['unverified'].append(marker)
        for rule in frozen['record']['rules']:
            rule['lean'] = None
        resign(version)
    return project


def historical_proof(project, marker):
    version = c.current(project)
    frozen = version['spec']['generator']
    data = dict(frozen['plan'])
    if marker is None:
        return _certificate(Plan.restore(data), version['score'], frozen['harmony'], frozen['evidence'], None,
                            legacy_material=True)
    data.pop('fingerings' if marker == FINGERING else 'section_cadences')
    plan = Plan.restore(data)
    evidence = verify_plan(plan, version['score'], frozen['harmony'])
    proof = _certificate(plan, version['score'], frozen['harmony'], evidence, None, legacy_material=True)
    proof['plan_sha256'] = c.digest(frozen['plan'])
    proof['scope']['python_only'].append(marker.removesuffix('_lean'))
    return proof


def delivery(project, files, proof):
    source = proof['source']
    files['generator.lean'] = source.encode()
    metadata = {k: v for k, v in proof.items() if k != 'source'}
    files['generator.json'] = c.canonical(dict(metadata, source_sha256=c.digest(source)))
    del files['manifest.json']
    files['manifest.json'] = c.canonical(c.package_manifest(project, files))
    output = io.BytesIO()
    with zipfile.ZipFile(output, 'w') as archive:
        for name, content in files.items():
            archive.writestr(name, content)
    return output


class LegacyEvidence(unittest.TestCase):
    def test_archived_certificates(self):
        # SHA-256 of generator.json from each historical commit, including its source digest.
        cases = [
            ('75afd42', FINGERING, True, False, '98c37850467c0c17b8d202ff98ee6399e23cdb2f596174e434246536051cae8a'),
            ('a25ecd6', FINGERING, True, True, 'c0b36ab92c7f2122deb03ef62d3d64a4ac9bf8fe3dd61e09c76f23decc9cd970'),
            ('9a96b57', FINGERING, False, True, 'c0b36ab92c7f2122deb03ef62d3d64a4ac9bf8fe3dd61e09c76f23decc9cd970'),
            ('9a96b57', CADENCE, True, False, '8e9c6d9ccae39b70a126d3ad010b375841d9cf10ee8b0e0d54eafee719c7eb48'),
            ('d26f5b1', CADENCE, False, True, '05c730f4f09ac765c7e3a1189bc84f5133bdd3967a1c4fdac316d4814f7d5d01'),
        ]
        for commit, marker, legacy, witness, digest in cases:
            with self.subTest(commit=commit, marker=marker):
                project = piece(marker, legacy)
                files = release.freeze(project)
                proof = historical_proof(project, None if witness else marker)
                archive = delivery(project, files, proof)
                self.assertEqual(hashlib.sha256(files['generator.json']).hexdigest(), digest)
                self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
                self.assertEqual(acceptance.package_sources(project, files)['generator_proof'],
                                 (proof['source'], proof['expected']))
                evidence = json.loads(files['verification.json'])['rule_evidence']['generator']
                self.assertEqual(marker in evidence['coverage']['unverified'], legacy)

    def test_cadence_keeps_fingering_and_lyric_declarations(self):
        plan = Plan.restore(c.current(piece(CADENCE, False))['spec']['generator']['plan'])
        plan = plan.ensemble({'top': dict(player='P', instrument='violin'),
                              'bass': dict(player='Q', instrument='cello')})
        plan = plan.lyrics('top', [(0, 'la')]).fingering(**dict(VIOLIN, positions=(2,), finger_offsets=(0, 1, 2, 3)))
        result = solve(plan, max_solutions=1)
        project = result.select(result.candidates[0]).commit()
        version = c.current(project)
        frozen = version['spec']['generator']
        frozen['evidence']['coverage']['unverified'].insert(2, CADENCE)
        for rule in frozen['record']['rules']:
            if rule['id'].startswith('section_cadence:'):
                rule['lean'] = None
        resign(version)
        files = release.freeze(project)
        proof = historical_proof(project, CADENCE)
        archive = delivery(project, files, proof)
        self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
        _, names = acceptance.package_sources(project, files)['generator_proof']
        self.assertIn('fingering_0_checked', names)
        self.assertIn('lyric_onsets_0_checked', names)
        self.assertNotIn('section_cadence_0_checked', names)

    def test_fingering_with_relative_pitch_and_pedal(self):
        from Services.Composer import Relative, performance_midi, transform
        from Services.Composer.performance_midi import _performance_midi
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'p': (48, 48), 'v': (55, 64)})
        repeat = transform([Note(Relative('previous', 1))], transpose=-1)
        plan = plan.line('p', [Note(48, 4)]).line('v', [Note(57), Rest(2), *repeat])
        plan = plan.ensemble({'p': dict(instrument='piano', player='keys', hand='left'),
                              'v': dict(instrument='violin', player='P', technique='pizzicato')})
        plan = plan.perform(seed=3, sustain={'keys': [(0, 4)]}).fingering(**VIOLIN)
        result = solve(plan, max_solutions=1)
        project = result.select(result.candidates[0]).commit()
        version = c.current(project)
        frozen = version['spec']['generator']
        frozen['evidence']['coverage']['unverified'].append(FINGERING)
        for rule in frozen['record']['rules']:
            if rule['checker'] == 'string_fingering':
                rule['lean'] = None
        resign(version)
        for missing in (True, False):
            files = release.freeze(project)
            midi, report = _performance_midi(version, map_techniques=False, follow_path=False)
            files.update({'performance.mid': midi, 'performance.json': c.canonical(report)})
            proof = _certificate(plan, version['score'], frozen['harmony'], frozen['evidence'], None,
                                 fingering_v1=missing, legacy_relative=True)
            self.assertNotIn('relative_transform', proof['scope']['python_only'])
            self.assertEqual('fingering_0_checked' in proof['expected'], not missing)
            archive = delivery(project, files, proof)
            self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
            self.assertEqual(acceptance.package_sources(project, files)['generator_proof'][1], proof['expected'])
        frozen['evidence']['performance'] = {}
        resign(version)
        with self.assertRaisesRegex(ValueError, 'performance evidence mismatch'):
            performance_midi(version)

    def test_reject_resigned_certificates(self):
        for marker in (FINGERING, CADENCE):
            for change in ('downgrade', 'source', 'declaration', 'scope'):
                with self.subTest(marker=marker, change=change):
                    project = piece(marker, change != 'downgrade')
                    files = release.freeze(project)
                    proof = historical_proof(project, marker)
                    if change == 'source':
                        proof['source'] = proof['source'].replace(' = true :=', ' = false :=', 1)
                    if change == 'declaration':
                        proof['source'] = proof['source'].replace('form_checked', 'other_checked')
                        proof['expected'][0] = 'other_checked'
                    if change == 'scope':
                        proof['scope']['python_only'].pop()
                    archive = delivery(project, files, proof)
                    with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                        release.replay(archive, None)
                    with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                        acceptance.package_sources(project, files)

    def test_legacy_report_rechecks_score(self):
        for marker, pitch, violation in ((FINGERING, 59, 'fingering'), (CADENCE, 67, 'section_cadence')):
            with self.subTest(marker=marker):
                version = c.current(piece(marker, True))
                score = version['score']
                score['voices'][0][-1]['pitch'] = c.build_score([[pitch]])['voices'][0][0]['pitch']
                version['score_sha256'] = c.digest(score)
                report = c.verify(score, version['spec'])
                self.assertIn(violation, {v['kind'] for v in report['violations']})
                with self.assertRaisesRegex(ValueError, 'stale generator verification'):
                    replay_generator(version, None)

    def test_reject_resigned_evidence(self):
        for marker in (FINGERING, CADENCE):
            for change in ('witness', 'registration', 'coverage'):
                with self.subTest(marker=marker, change=change):
                    version = c.current(piece(marker, True))
                    frozen = version['spec']['generator']
                    evidence = frozen['evidence']
                    if change == 'registration':
                        frozen['record']['rules'][0]['lean'] = 'other_checked'
                    elif change == 'coverage':
                        evidence['coverage']['unverified'].append(marker)
                    elif marker == FINGERING:
                        assignment = evidence['fingerings']['P']['assignment']
                        next(iter(assignment.values()))['finger'] += 1
                    else:
                        evidence['section_cadences'][0]['pitch'] += 1
                    resign(version)
                    report = c.verify(version['score'], version['spec'])
                    self.assertIn('stale_generator_evidence', {v['kind'] for v in report['violations']})
                    with self.assertRaisesRegex(ValueError, 'stale generator verification'):
                        replay_generator(version, None)
