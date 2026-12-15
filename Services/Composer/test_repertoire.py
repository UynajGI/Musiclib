from copy import deepcopy
import unittest

import composer as c


class Repertoire(unittest.TestCase):
    def test_long_form(self):
        for theme in ([74,78,81,86,81,78,76,74], [74,76,79,78,81,78,76,74]):
            project = c.generate('long-form', material=dict(theme=theme))
            chamber = deepcopy(c.current(project))
            parts = deepcopy(chamber['spec']['instruments'])
            parts[0]['range'] = [30,40]
            with self.assertRaisesRegex(ValueError, 'instrument_range_violation'):
                c.arrange(project, parts)
            orchestra = c.arrange(project, 'orchestra')
            self.assertEqual(len(orchestra['score']['voices']), 9)
            self.assertEqual(chamber['score']['voices'], orchestra['score']['voices'][:3])
            self.assertEqual(chamber, c.current(project, orchestra['parent']))
            changed = deepcopy(orchestra['score'])
            changed['voices'][0][128]['pitch']['alter'] += 1
            report = c.verify(changed, orchestra['spec'])
            self.assertIn('movement_theme_mismatch', [e['kind'] for e in report['violations']])
