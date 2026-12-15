from copy import deepcopy
import unittest

import composer as c


class Repertoire(unittest.TestCase):
    def test_groups(self):
        for family, material, vi, index, failure in [
            ('mode', dict(route=[0,2,4,2,4,7,4,2]),0,22,'invalid_route'),
            ('serial', dict(row=[0,5,3,9,1,10,6,7,2,11,8,4]),0,0,'row_mismatch'),
            ('song', dict(chords=[0,7,5,3,2,4,7,0]),3,20,'drum_mismatch'),
            ('game', dict(theme=[74,76,79,78,81,78,76,74]),0,63,'invalid_transition_edge'),
            ('film', dict(fps=[30,1]),0,32,'cue_material_mismatch')]:
            with self.subTest(family=family):
                project = c.generate(family, material=material)
                version = c.current(project)
                self.assertEqual(c.verify(version['score'], version['spec'])['status'], 'passed')
                for fmt in ('musicxml','lilypond','midi'):
                    self.assertTrue(c.export_version(version,fmt))
                score = deepcopy(version['score'])
                score['voices'][vi][index]['pitch']['alter'] += 1
                failures = c.verify(score,version['spec'])['violations']
                self.assertIn(failure, [e['kind'] for e in failures])

    def test_imported_material_ids(self):
        for family, field, values, root in [('mode','route',[0,2,4,2,4,7,4,2],62),
                                            ('serial','row',[0,5,3,9,1,10,6,7,2,11,8,4],60)]:
            source = dict(version=1,voices=[[dict(id=f'original-{i}',pitch=c._pitch_from_midi(root+k),duration=[1,1])
                                           for i,k in enumerate(values)]])
            project = c.generate(family,material=source,count=1)
            self.assertEqual(c.current(project,'v1')['score'],source)
            result = c.current(project)
            self.assertEqual(result['spec']['material'][field],values)
            self.assertEqual(result['score']['voices'][0][0]['source']['event_id'],'original-0')

    def test_family_form_boundaries(self):
        for family, rule in [('long-form', 'movement-themes'), ('song', 'band'), ('serial', 'row-groups')]:
            version = c.current(c.generate(family, count=1))
            spec = deepcopy(version['spec'])
            segments = next(r['segments'] for r in spec['rules'] if r['id'] == 'form')
            for left, right in zip(segments, segments[1:]):
                with self.subTest(family=family, section=right['id']):
                    boundary = right['start'][0]
                    left['end'] = right['start'] = [boundary+1, 1]
                    issues = c.verify(version['score'], spec)['violations']
                    self.assertNotIn('form_not_contiguous_or_complete', [e['kind'] for e in issues])
                    self.assertIn(('form_mismatch', rule), [(e['kind'], e.get('rule_id')) for e in issues])
                    left['end'] = right['start'] = [2*boundary, 2]
            self.assertEqual(c.verify(version['score'], spec)['status'], 'passed')
            segments[0]['id'], segments[1]['id'] = segments[1]['id'], segments[0]['id']
            issues = c.verify(version['score'], spec)['violations']
            self.assertIn('form_mismatch', [e['kind'] for e in issues])

    def test_serial_sources(self):
        source = dict(version=1, voices=[[dict(id=f'original-{i}', pitch=c._pitch_from_midi(60+i), duration=[1,1])
                                         for i in range(12)]])
        version = c.current(c.generate('serial', material=source, count=1))
        spec = version['spec']
        transforms = next(r['transforms'] for r in spec['rules'] if r['id'] == 'row-groups')
        for order, transform in enumerate(transforms):
            beat = 12*order + 1
            expected, wrong = (10, 1) if transform in ('R', 'RI') else (1, 10)
            for vi in (0, 1):
                with self.subTest(transform=transform, voice=vi):
                    score = deepcopy(version['score'])
                    event = score['voices'][vi][beat]
                    self.assertEqual(event['source']['event_id'], f'original-{expected}')
                    event['source']['event_id'] = f'original-{wrong}'
                    issues = c.verify(score, spec)['violations']
                    self.assertEqual([e['kind'] for e in issues], ['row_source_mismatch'])
                    self.assertEqual((issues[0]['voice'], issues[0]['beat']), (vi, beat))

    def test_constraint_backend(self):
        for family in sorted(c.repertoire.FAMILIES):
            with self.subTest(family=family):
                spec = c.prepare('4/4 拍，96 BPM')
                spec['controls']['preferences'].append(dict(id='D',kind='pitch_class',value=2,weight=[1,3],source={}))
                project = c.generate(family, spec=spec, backend_name='constraint', count=1, width=3)
                version = c.current(project)
                params = version['operation']['candidates'][0]['decisions']['parameters']
                domain = params['domain']
                self.assertEqual(len(domain),3)
                optimal = min((c._cost(x['terms']),x['motion'],i) for i,x in enumerate(domain) if not x['violations'])
                self.assertEqual(params['choice'],optimal[2])
                self.assertEqual(version['score_sha256'],domain[optimal[2]]['score_sha256'])

    def test_revisions(self):
        alternate = [74,76,79,78,81,78,76,74]
        for family,control,material in [
            ('long-form','middle-orchestration',dict(theme=alternate)),
            ('song','bridge-texture',dict(theme=alternate,lyrics='晚风吹过山川河流')),
            ('mode','ornament',dict(route=[0,2,4,2,4,7,4,2])),
            ('serial','regroup',dict(row=[0,5,3,9,1,10,6,7,2,11,8,4])),
            ('film','move-cue',dict(theme=alternate,fps=[30,1])),
            ('game','redirect',dict(theme=alternate))]:
            with self.subTest(family=family):
                project = c.generate(family, material=material, count=1)
                if family == 'long-form':
                    c.arrange(project,'orchestra')
                parent = deepcopy(c.current(project))
                cert = c.certificate_bundle(project)
                changed = c.revise(project,control)
                self.assertEqual(parent,c.current(project,changed['parent']))
                self.assertTrue(changed['operation']['changed_event_ids'])
                self.assertEqual(changed['operation']['verification'],c.verify(changed['score'],changed['spec']))
                with self.assertRaisesRegex(ValueError,'stale'):
                    c.replay_bundle(cert,project)
                c.replay_bundle(c.certificate_bundle(project),project)
                for fmt in ('musicxml','lilypond','midi'):
                    self.assertTrue(c.export_version(changed,fmt))
                before, after = parent['score']['voices'], changed['score']['voices']
                if family == 'long-form':
                    self.assertEqual(before[:3], after[:3])
                    for old,new in zip(before,after):
                        self.assertEqual(old[:64]+old[128:],new[:64]+new[128:])
                elif family == 'song':
                    self.assertEqual(before[0], after[0])
                    self.assertEqual(before[2:], after[2:])
                elif family == 'mode':
                    self.assertEqual(len(after[0]),48)
                elif family == 'serial':
                    self.assertEqual(changed['spec']['material']['row'],material['row'])
                else:
                    for old,new in zip(before,after):
                        self.assertEqual(old[:16]+old[32:],new[:16]+new[32:])

    def test_invalidation_and_missing_rules(self):
        for family, rule in [('long-form','movement-themes'), ('film','cue-timing'), ('game','transition-edges'),
                             ('song','band'), ('serial','row-groups'), ('mode','bhupali'), ('quartet-32','quartet')]:
            with self.subTest(family=family):
                v = c.current(c.generate(family, count=1))
                spec = deepcopy(v['spec'])
                spec['rules'] = [r for r in spec['rules'] if r['id'] != rule]
                self.assertIn('invalid_rule_inventory',[e['kind'] for e in c.verify(v['score'],spec)['violations']])
        project = c.generate('long-form', count=1)
        parent = c.arrange(project,'orchestra')
        version = c.revise(project,'middle-orchestration')
        self.assertEqual(version['operation']['incremental']['reused_windows'],128)
        score = deepcopy(version['score'])
        score['voices'][0][128]['pitch']['alter'] += 1
        incremental = c.verify_incremental(parent,score,version['spec'])
        self.assertEqual(incremental['report'],c.verify(score,version['spec']))
        self.assertEqual(incremental['report']['status'],'failed')
        self.assertEqual(incremental['dependencies']['invalidated_windows'],65)

    def test_cycle_and_edges(self):
        version = c.current(c.generate('mode'))
        score = deepcopy(version['score'])
        score['voices'][0][16]['duration'] = [1,2]
        score['voices'][0][17]['duration'] = [3,2]
        self.assertIn('rhythm_cycle_mismatch', [x['kind'] for x in c.verify(score, version['spec'])['violations']])
        version = c.current(c.generate('game'))
        spec = deepcopy(version['spec'])
        rule = next(r for r in spec['rules'] if r['id']=='transition-edges')
        rule['edges'][-1]['gap'] = [1,2]
        self.assertIn('invalid_transition_edge', [x['kind'] for x in c.verify(version['score'],spec)['violations']])

    def test_redirect_connectivity(self):
        project = c.generate('game',count=1)
        version = c.revise(project,'redirect')
        for a,b,kind in [('transition','tension','unreachable_section'),('return','calm','no_return_to_entry')]:
            spec = deepcopy(version['spec'])
            edges = next(r for r in spec['rules'] if r['id'] == 'transition-edges')['edges']
            self.assertTrue(any(e['from']=='transition' and e['to']=='return' for e in edges))
            edges.remove(next(e for e in edges if e['from']==a and e['to']==b))
            self.assertIn(kind,[v['kind'] for v in c.verify(version['score'],spec)['violations']])

    def test_serial_certificates(self):
        for seed in (0,1,2):
            project = c.generate('serial',seed=seed,count=1)
            for revision in (False,True):
                if revision:
                    c.revise(project,'regroup')
                proof = c.generate_lean_certificate(project)
                width = [3,4,6][(seed+int(revision))%3]
                self.assertEqual(proof.count('theorem material_'),8)
                for transform in ('P','I','R','RI'):
                    for voice in (0,1):
                        name = f'serial_{transform}_voice{voice+1}_group{width}'
                        self.assertIn(f'{name} :\n    ((tracks.drop {voice}).take 1)',proof)

    def test_midi_end_of_track_silence(self):
        version = c.current(c.generate('serial',count=1))
        decoded = c.decode_midi_score(c.export_version(version,'midi'))
        self.assertEqual(len(decoded['voices']),2)
        self.assertEqual([sum(c.rational(e['duration']) for e in line) for line in decoded['voices']],[48,48])
        self.assertIsNone(decoded['voices'][0][-1]['pitch'])

    def test_arrange_pitch_locks(self):
        project = c.new_project('range', c.build_score([[72,76]]), c.empty_spec())
        c.fix_voice(project,0,properties=('duration',))
        parent = deepcopy(c.current(project))
        result = c.arrange(project,[dict(range=[60,71])])
        self.assertEqual([m['to_midi'] for m in result['operation']['register_changes']],[60,64])
        self.assertEqual(c.current(project,result['parent']),parent)
        c.fix_voice(project,0)
        frozen = deepcopy(project)
        with self.assertRaisesRegex(ValueError,'instrument_range_violation'):
            c.arrange(project,[dict(range=[48,59])])
        self.assertEqual(project,frozen)

    def test_long_form(self):
        for theme in ([74,78,81,86,81,78,76,74], [74,76,79,78,81,78,76,74]):
            project = c.generate('long-form', material=dict(theme=theme))
            chamber = deepcopy(c.current(project))
            parts = deepcopy(chamber['spec']['instruments'])
            parts[0]['range'] = [30,40]
            with self.assertRaisesRegex(ValueError, 'instrument_range_violation.*movement-themes'):
                c.arrange(project, parts)
            self.assertEqual(c.current(project), chamber)
            orchestra = c.arrange(project, 'orchestra')
            self.assertEqual(len(orchestra['score']['voices']), 9)
            self.assertEqual(chamber['score']['voices'], orchestra['score']['voices'][:3])
            self.assertEqual(chamber, c.current(project, orchestra['parent']))
            changed = deepcopy(orchestra['score'])
            changed['voices'][0][128]['pitch']['alter'] += 1
            report = c.verify(changed, orchestra['spec'])
            self.assertIn('movement_theme_mismatch', [e['kind'] for e in report['violations']])
