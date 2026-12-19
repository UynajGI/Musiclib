from copy import deepcopy
from fractions import Fraction
from importlib.util import find_spec
import unittest

from examples.composer_peers import ENGINES, compare, expected, inputs, renderer


class PeerStructure(unittest.TestCase):
    def test_bar_local_time_and_voice_order(self):
        for task in ('measures','segments'):
            for engine in ENGINES[task]:
                if engine != 'musiclib' and find_spec(engine) is None:
                    continue
                render = renderer(engine,task)
                for seed in (17,24,37):
                    with self.subTest(task=task,engine=engine,seed=seed):
                        case = inputs(task,seed)
                        original = deepcopy(case)
                        bars = render(case)
                        self.assertEqual(case,original)
                        self.assertEqual(bars,expected(task,case))
                        self.assertEqual(len(bars),8)
                        for i,bar in enumerate(bars):
                            self.assertEqual(Fraction(bar['start']),4*i)
                            self.assertEqual(len(bar['voices']),3)
                            for line in bar['voices']:
                                self.assertEqual(line[0][0],'0')
                                self.assertEqual(sum(Fraction(e[1]) for e in line),4)

    def test_chromatic_inversion_preserves_axis_rests_and_durations(self):
        case = dict(seed=17,axis=65,events=[[48,'1/3'],[None,'2/3'],[65,'1'],[78,'2']])
        want = [[82,'1/3'],[None,'2/3'],[65,'1'],[52,'2']]
        self.assertEqual(expected('inversion',case),want)
        for engine in ENGINES['inversion']:
            if engine != 'musiclib' and find_spec(engine) is None:
                continue
            with self.subTest(engine=engine):
                render = renderer(engine,'inversion')
                original = deepcopy(case)
                output = render(case)
                self.assertEqual(case,original)
                self.assertEqual(output,want)
                self.assertEqual(render(dict(case,events=output)),original['events'])

    def test_swap_preserves_third_voice_and_event_times(self):
        for engine in ENGINES['swap']:
            if engine != 'musiclib' and find_spec(engine) is None:
                continue
            render = renderer(engine,'swap')
            for seed,order in enumerate(((1,0,2),(2,1,0),(0,2,1))):
                with self.subTest(engine=engine,seed=seed):
                    case = inputs('swap',seed)
                    original = deepcopy(case)
                    source = expected('multitrack',case)
                    output = render(case)
                    self.assertEqual(case,original)
                    self.assertEqual(output,[source[i] for i in order])
                    self.assertEqual(output,expected('swap',case))

    def test_invalid_elapsed_time_is_rejected(self):
        case = inputs('inversion',17)
        output = renderer('musiclib','inversion')(case)
        for elapsed in (True,False,1.0,-1):
            with self.subTest(elapsed=elapsed):
                report = dict(task='inversion',engine='musiclib',start=17,count=1,peak_rss=1,
                              rows=[dict(case=case,output=output,passed=True,elapsed_ns=elapsed)])
                with self.assertRaisesRegex(ValueError,'invalid peer witness at 17'):
                    compare('inversion',[report],17,1)

    def test_inconsistent_structure_is_rejected(self):
        for task in ('measures','segments'):
            case = inputs(task,17)
            output = renderer('musiclib',task)(case)
            for field in ('start','duration','voices'):
                bad = deepcopy(output)
                if field == 'voices':
                    bad[2][field].reverse()
                else:
                    bad[2][field] = '3'
                report = dict(task=task,engine='musiclib',start=17,count=1,peak_rss=1,
                              rows=[dict(case=case,output=bad,passed=True,elapsed_ns=1)])
                with self.assertRaisesRegex(ValueError,'invalid peer witness'):
                    compare(task,[report],17,1)
