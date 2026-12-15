from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

from Services.Composer import build_score, current, generate, layout, parallel_perfect_rule, read_project, release, rewrite, verify


class Layout(unittest.TestCase):
    def setUp(self):
        self.theme = build_score([[dict(id=f'theme-{i}', pitch=k, duration=d) for i,(k,d) in
                                   enumerate([(77,[1,2]),(79,[1,2]),(80,[1,1]),(84,[1,1])])]])
        self.sections = [dict(id='A', bars=7, voice=0), dict(id='B', bars=11, voice=1, transform=dict(shift=-12)),
                         dict(id='C', bars=6, voice=0, cadence=True)]

    def compose(self, ranges, transforms):
        parts = [dict(range=r, program=40+i) for i,r in enumerate(ranges)]
        spec = layout.prepare(self.theme, tonic=5, mode='minor', meter=[6,8], parts=parts,
                              sections=self.sections, transforms=transforms)
        project = generate(material=self.theme, spec=spec, candidate_fn=layout.propose, width=12, seed=7, count=1)
        version = current(project)
        voices = version['score']['voices']
        self.assertEqual(len(voices), len(parts))
        self.assertEqual({sum(Fraction(*e['duration']) for e in line) for line in voices}, {72})
        self.assertEqual(verify(version['score'],version['spec'])['status'],'passed')
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)/'delivery.zip'
            release.package(project, package)
            self.assertEqual(release.replay(package, None)['status'],'package-integrity-passed')
        return project

    def test_forced_parallel(self):
        theme = build_score([[67,69]])
        spec = layout.prepare(theme, tonic=0, mode='major', meter=[1,4],
                              parts=[dict(range=[67,69]),dict(range=[60,62])],
                              sections=[dict(id='AB',bars=2,voice=0,chords=[0,1])],
                              rules=[parallel_perfect_rule('palestrina')])
        with self.assertRaisesRegex(ValueError,'no voicing'):
            generate(spec=spec,count=1)
        spec['rules'][-1] = parallel_perfect_rule('chorale')
        version = current(generate(spec=spec,count=1))
        choice = version['operation']['candidates'][0]
        self.assertEqual(choice['decisions']['explored'], [1,1])
        self.assertEqual(choice['decisions']['parallel_cost'],[3,1])
        self.assertEqual(choice['preference_cost'],3)
        with self.assertRaisesRegex(ValueError,'layout theme'):
            generate(material=build_score([[67,67]]),spec=spec,count=1)
        with tempfile.TemporaryDirectory() as tmp:
            source, target = Path(tmp)/'spec.json', Path(tmp)/'project.json'
            source.write_text(json.dumps(spec),encoding='utf-8')
            subprocess.run([sys.executable,str(Path(__file__).with_name('cli.py')),'generate','custom',
                            str(target),'--spec',str(source),'--count','1'],check=True,capture_output=True)
            self.assertEqual(current(read_project(target)),version)

    def test_cadence_doubles_tonic(self):
        for ranges in ([[72,72],[60,60]], [[72,72],[64,64],[60,60]], [[72,72],[67,67],[60,60]]):
            spec = layout.prepare(build_score([[72]]),tonic=0,mode='major',meter=[1,4],
                                  parts=[dict(range=r) for r in ranges],
                                  sections=[dict(id='end',bars=1,voice=0,cadence=True)])
            if ranges[1][0] == 67:
                with self.assertRaises(layout.VoicingConflict):
                    generate(spec=spec,count=1)
            else:
                version = current(generate(spec=spec,count=1))
                self.assertEqual(verify(version['score'],version['spec'])['status'],'passed')

    def test_locked_boundary(self):
        spec = layout.prepare(build_score([[67]]), tonic=0, mode='major', meter=[1,4],
                              parts=[dict(range=[67,69]), dict(range=[60,65])],
                              sections=[dict(id='A',bars=1,voice=0,chords=[0],cadence=True),
                                        dict(id='B',bars=1,voice=0,chords=[1],transform=dict(shift=2)),
                                        dict(id='C',bars=1,voice=0,chords=[0])],
                              rules=[parallel_perfect_rule('palestrina')])
        project = generate(spec=spec,count=1)
        before = deepcopy(project)
        with self.assertRaises(layout.VoicingConflict) as conflict:
            layout.revoice(project,'B',pitches={'v1-s1':62})
        details = conflict.exception.details
        self.assertEqual(details['rule'],'parallel-perfect')
        self.assertEqual(details['events'],['v0-s0','v1-s0','v0-s1','v1-s1'])
        self.assertEqual(details['locks']['v1-s0']['version'], 'v2')
        self.assertEqual(project,before)
        new = layout.revoice(project,'B')
        self.assertEqual(current(project,new['parent']),current(before))
        self.assertEqual(new['score'],current(before)['score'])
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)/'locked.zip'
            release.package(project,package)
            self.assertEqual(release.replay(package,None)['versions'],3)

    def test_reorder(self):
        a,b,c = self.sections
        self.sections = [dict(b,bars=6),dict(a,bars=10),dict(c,bars=8)]
        project = self.compose([[69,90],[61,80],[53,72],[45,64],[36,56]], {'B':lambda xs:xs[1:]+xs[:1]})
        first = current(project)['score']['voices'][1][0]
        self.assertEqual(first['source']['theme_event'], 'theme-1')
        xml = ET.fromstring(release.freeze(project)['score.musicxml'])
        self.assertEqual([len(p.findall('measure')) for p in xml.findall('part')], [24]*5)
        self.assertEqual(xml.findtext('.//time/beat-type'),'8')

    def test_middle_and_parent(self):
        project = self.compose([[65,88],[50,76],[36,60]], {})
        before = deepcopy(project)
        score = deepcopy(current(project)['score'])
        writable = [dict(voice=i,start=[21,1],end=[54,1]) for i in range(3)]
        score['voices'][1][28]['pitch'] = score['voices'][0][28]['pitch']
        with self.assertRaisesRegex(ValueError,'theme_mismatch'):
            rewrite(project,score,writable=writable)
        self.assertEqual(project,before)
        score = deepcopy(current(project)['score'])
        score['voices'][1][28]['velocity'] = 70
        after = rewrite(project,score,writable=writable)
        self.assertEqual(current(project,after['parent']),current(before))
        for old,line in zip(current(before)['score']['voices'],after['score']['voices']):
            self.assertEqual(old[:28]+old[72:],line[:28]+line[72:])
