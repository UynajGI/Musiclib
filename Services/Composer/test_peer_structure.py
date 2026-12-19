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
