from copy import deepcopy
import json
import math
import os
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET
import zipfile

import composer as c
import release


class Delivery(unittest.TestCase):
    def test_ensemble_source_manifest(self):
        project = c.generate('song', count=1)
        program = release._program_files({'family':'song'}, None)
        runtime = json.loads(program['runtime.json'])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/'package.zip'
            current = set(release.PROGRAM_SOURCES)
            self.assertEqual(runtime.pop('source_manifest_version'), 15)
            cases = [
                (set(release.GENERATOR_V13_SOURCES), True),
                (current - {'performance_midi.py'}, False),
                (current - {'budget_search.py'}, False),
                (current - {'string_fingering.py'}, False),
                (current - {'canon.py', 'string_fingering.py'}, False),
                (set(release.GENERATOR_V10_SOURCES), True),
                (set(release.GENERATOR_V10_SOURCES) - {'budget_search.py'}, False),
                (set(release.GENERATOR_V9_SOURCES), True),
                (set(release.GENERATOR_V8_SOURCES), True),
                (set(release.GENERATOR_V8_SOURCES) - {'lsystem.py'}, False),
                (set(release.GENERATOR_V7_SOURCES), True),
                (set(release.GENERATOR_V6_SOURCES), True),
                (set(release.GENERATOR_V5_SOURCES), True),
                (set(release.GENERATOR_V5_SOURCES) - {'generator_harmony.py'}, False),
            ]
            for selected, valid in cases:
                snapshot = {k: v for k, v in program.items() if k not in current or k in selected}
                hashes = {name: runtime['source_sha256'][name] for name in selected}
                snapshot['runtime.json'] = c.canonical(dict(runtime, source_sha256=hashes))
                with zipfile.ZipFile(path,'w') as archive:
                    for name,data in release.freeze(project,program_files=snapshot).items():
                        archive.writestr(name,data)
                if valid:
                    self.assertEqual(release.replay(path,None)['status'],'package-integrity-passed')
                else:
                    with self.assertRaisesRegex(ValueError,'source manifest'):
                        release.replay(path,None)

    def test_versioned_source_manifest(self):
        project = c.generate('song', count=1)
        program = release._program_files({'family':'song'}, None)
        current = set(release.PROGRAM_SOURCES)
        cases = [({name}, 15, 'incomplete frozen source manifest')
                 for name in ('section_search.py', 'exchange_evidence.py', *release.IO_SOURCES)]
        cases.extend([
            (current - set(release.GENERATOR_V13_SOURCES), 15, 'incomplete frozen source manifest'),
            (set(), None, 'unsupported frozen source manifest version'),
            (set(), 16, 'unsupported frozen source manifest version'),
            (set(), 15, 'program source digest mismatch: Services/IO/musicxml.py'),
        ])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'package.zip'
            for removed, version, message in cases:
                with self.subTest(removed=removed, version=version):
                    snapshot = program.copy()
                    runtime = json.loads(snapshot['runtime.json'])
                    runtime['source_manifest_version'] = version
                    for name in removed:
                        del snapshot[name]
                        del runtime['source_sha256'][name]
                    if not removed and version == 15:
                        snapshot['Services/IO/musicxml.py'] += b'\n'
                    snapshot['runtime.json'] = c.canonical(runtime)
                    with zipfile.ZipFile(path, 'w') as archive:
                        for name, data in release.freeze(project, program_files=snapshot).items():
                            archive.writestr(name, data)
                    with self.assertRaisesRegex(ValueError, message):
                        release.replay(path, None)

    def test_previous_versioned_source_manifest(self):
        project = c.generate('song', count=1)
        sources = release._program_files({'family': 'song'}, None)
        sources.pop('exchange_evidence.py')
        runtime = json.loads(sources['runtime.json'])
        runtime['source_manifest_version'] = 14
        runtime['source_sha256'].pop('exchange_evidence.py')
        sources['runtime.json'] = c.canonical(runtime)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'package.zip'
            with zipfile.ZipFile(path, 'w') as archive:
                for name, data in release.freeze(project, program_files=sources).items():
                    archive.writestr(name, data)
            self.assertEqual(release.replay(path, None)['status'], 'package-integrity-passed')

    def test_section_search_from_frozen_sources(self):
        import subprocess
        import sys
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'package.zip'
            release.package(c.generate('song', count=1), path, inputs=dict(family='song'))
            files = release._read_delivery(path)
            sources = json.loads(files['runtime.json'])['source_sha256']
            self.assertIn('section_search.py', sources)
            self.assertIn('exchange_evidence.py', sources)
            root = Path(folder) / 'Services' / 'Composer'
            root.mkdir(parents=True)
            self.assertEqual(set(sources), set(release.PROGRAM_SOURCES))
            for name in release.PROGRAM_SOURCES:
                target = (Path(folder) if name.startswith('Services/') else root) / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(files[name])
            (root / 'materials.json').write_bytes(files['defaults.json'])
            program = '''
import sys
sys.path.insert(0, sys.argv[1])
from Services.Composer import Note, Plan, solve_sections
settings = dict(key='C major',meter=(1,4),parts={'x':(60,72)})
whole = Plan(sections=[('A',1),('B',1)],**settings).line('x',[Note(60),Note(62)])
sections = {name: Plan(sections=[(name,1)],**settings).line('x',[Note(k)])
            for name,k in [('A',60),('B',62)]}
result = solve_sections(whole, sections, max_backtracks=0)
assert result.record['stop']=='verified' and result.evidence['status']=='passed'
from Services.Composer import exchange_evidence, export_score
from Services.Composer.composer import decode_score, score_without_ids
for fmt in ('musicxml', 'lilypond'):
    restored = decode_score(export_score(result.score, fmt), fmt)
    assert restored == score_without_ids(result.score), (fmt, restored)
    evidence = exchange_evidence(whole, result.score, result.harmony, restored, fmt)
    assert evidence['projection']['status'] == 'passed', evidence
    assert evidence['violations'] == [], evidence
'''
            subprocess.run([sys.executable,'-I','-S','-c',program,folder],cwd=folder,check=True)

    def test_rerun_from_inputs(self):
        options = dict(backend_name='probability', seed=17, count=2)
        project = c.generate('song', **options)
        c.revise(project, 'bridge-texture')
        inputs = dict(family='song', material=None, options=options, stage='revised', control='bridge-texture')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/'delivery.zip'
            release.package(project, path, inputs=inputs)
            self.assertEqual(release.rerun(path)['score_sha256'], c.current(project)['score_sha256'])
            options['seed'] = 18
            release.package(project, path, inputs=inputs)
            self.assertEqual(release.replay(path, None)['status'], 'package-integrity-passed')
            with self.assertRaisesRegex(ValueError, 'rerun changed'):
                release.rerun(path)

    def test_external_program(self):
        with tempfile.TemporaryDirectory() as tmp:
            program = Path(tmp)/'outside.py'
            archive = Path(tmp)/'piece.zip'
            program.write_text('from Services.Composer import generate, layout\n'
                               'def run(spec):\n'
                               '    return generate(spec=spec, count=1, candidate_fn=layout.propose)\n', encoding='utf-8')
            from Services.Composer import layout
            spec = layout.prepare(c.build_score([[67,69]]),tonic=0,mode='major',meter=[2,4],
                                  parts=[dict(range=[65,71]),dict(range=[48,60])],
                                  sections=[dict(id='A',bars=1,voice=0)])
            project = c.generate(spec=spec,count=1,candidate_fn=layout.propose)
            with self.assertRaisesRegex(ValueError,'requires inputs'):
                release.package(project,archive,program=program)
            release.package(project,archive,program=program,inputs=dict(spec=spec))
            with self.assertRaisesRegex(ValueError,'trusted local program'):
                release.rerun(archive)
            self.assertEqual(release.rerun(archive,trusted_program=program)['versions'],2)
            program.write_text('raise AssertionError()\n',encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'caller.py'):
                release.rerun(archive,trusted_program=program)
            release.package(project,archive,program=program,inputs=dict(spec=spec))
            self.assertEqual(release.replay(archive,None)['versions'],2)

    def test_song_symbols(self):
        project = c.generate('song',material=dict(chords=[1,2,3,4,5,6,7,8]),count=1)
        version = c.revise(project,'bridge-texture')
        band = next(r for r in version['spec']['rules'] if r['id'] == 'band')
        files = release.freeze(project)
        for name in ('score.musicxml','part-1.musicxml'):
            xml = ET.fromstring(files[name])
            measures = xml.find('part').findall('measure')
            self.assertEqual(len(measures),10)
            self.assertEqual(len(xml.findall('.//harmony')),10)
            for bar, pc in zip(measures,band['chords'],strict=True):
                pitch = c._pitch_from_midi(60+pc)
                self.assertEqual(bar.findtext('harmony/root/root-step'),pitch['letter'])
                self.assertEqual(int(bar.findtext('harmony/root/root-alter','0')),pitch['alter'])
                self.assertEqual(bar.findtext('harmony/kind'),'major')
            self.assertEqual([n.text for n in xml.findall('.//lyric/text')],2*band['lyrics'])

    def test_freeze_and_reconstruct(self):
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'package.zip'
            for family in ('long-form','song','mode','serial','film','game'):
                project = c.generate(family, count=1)
                release.package(project,output)
                result = release.replay(output,folder)
                self.assertIn('certificate.lean',result['reconstructed'])
                self.assertEqual((Path(folder)/'ComposerProof.lean').read_text(encoding='utf-8'), c.generate_lean_certificate(project))
            files = release.freeze(project)
            del files['manifest.json']
            files['score.mid'] += b'tamper'
            files['manifest.json'] = c.canonical(c.package_manifest(project,files))
            with zipfile.ZipFile(output,'w') as archive:
                for name,data in files.items():
                    archive.writestr(name,data)
            with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                release.replay(output,None)

    def test_parent_binding(self):
        project = c.generate('long-form',count=1)
        parent = c.current(project)
        version = c.arrange(project,'orchestra')
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'orchestra.zip'
            release.package(project,output)
            self.assertEqual(release.replay(output,None)['versions'],3)
            version['operation']['voice_map'][0]['target'] = 8
            release.package(project,output)
            with self.assertRaisesRegex(ValueError,'voice mapping'):
                release.replay(output,None)
        candidate = parent['operation']['candidates'][0]
        candidate['spec'] = deepcopy(candidate['spec'])
        candidate['spec']['instruments'][0]['program'] = 41
        candidate['spec_sha256'] = c.digest(candidate['spec'])
        with self.assertRaisesRegex(ValueError,'does not match parent'):
            c.validate_candidates(c.current(project,'v1'),[dict(candidate,verification=parent['operation']['verification'])])

    def test_selection_and_revision_replay(self):
        project = c.generate('song',candidate_id='c2')
        base = c.current(project)
        self.assertEqual(base['operation']['comparison']['selected'],'c2')
        c.revise(project,'bridge-texture')
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'song.zip'
            release.package(project,output)
            checked = release.replay(output,None)
            self.assertIn('chords-and-lyrics.json',checked['reconstructed'])
            self.assertIn('part-1.musicxml',checked['reconstructed'])
            base['operation']['candidates'][0]['rank'] = 9
            release.package(project,output)
            with self.assertRaisesRegex(ValueError,'candidate rank'):
                release.replay(output,None)
            base['operation']['candidates'] = []
            release.package(project,output)
            with self.assertRaisesRegex(ValueError,'empty or duplicate'):
                release.replay(output,None)

    def test_decision_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'decision.zip'
            for family, engine in [('quartet-32','rule'), ('quartet-32','constraint'),
                                   ('quartet-32','probability'), ('song','constraint')]:
                project = c.generate(family,backend_name=engine,count=1,width=2)
                release.package(project,path)
                release.replay(path,None)
                decision = c.current(project)['operation']['candidates'][0]['decisions']
                original = deepcopy(decision)
                decision['optimality_scope'] = 'global'
                release.package(project,path)
                with self.assertRaisesRegex(ValueError,'decision'):
                    release.replay(path,None)
                decision.clear()
                decision.update(original)
                params = decision['parameters']
                domain = params['decisions'][0]['domain'] if family == 'quartet-32' else params['domain']
                domain[-1]['motion'] += 1
                release.package(project,path)
                with self.assertRaisesRegex(ValueError,'decision'):
                    release.replay(path,None)

    def test_probability(self):
        p = c.generate('quartet-32', backend_name='probability')
        decision = c.current(p)['operation']['candidates'][0]['decisions']
        params = decision['parameters']
        p = params['counts'][params['chosen']] / sum(params['counts'])
        self.assertEqual(p,decision['conditional_probability'])
        self.assertEqual(-math.log2(p),decision['information_bits'])
        with self.assertRaisesRegex(RuntimeError,'real adapter'):
            c.compose(c.make_sample('media'),backend_name='llm')

    @unittest.skipUnless(os.getenv('COMPOSER_CHAT_URL') and os.getenv('COMPOSER_CHAT_MODEL'), 'chat endpoint not configured')
    def test_chat_delivery(self):
        adapters = c.chat_adapters(os.environ['COMPOSER_CHAT_URL'],os.environ['COMPOSER_CHAT_MODEL'],os.getenv('COMPOSER_CHAT_KEY'))
        project = c.generate('quartet-32',backend_name='llm',adapters=adapters,count=1,width=2,timeout_ms=60000)
        candidate = c.current(project)['operation']['candidates'][0]
        decision = candidate['decisions']
        self.assertEqual(decision['model'],decision['parameters']['response']['model'])
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'chat.zip'
            release.package(project,output)
            self.assertEqual(release.replay(output,None)['status'],'package-integrity-passed')

    def test_migration(self):
        version = c.current(c.make_sample('song'))
        legacy = dict(schema=c.SCHEMA,schema_version=0,title='legacy',score=version['score'],spec=version['spec'])
        frozen = deepcopy(legacy)
        self.assertEqual(c.current(c.migration(legacy)['project'])['score'],version['score'])
        self.assertEqual(legacy,frozen)
        self.assertEqual(c.current(c.migration(legacy['score'])['project'])['score'],version['score'])
