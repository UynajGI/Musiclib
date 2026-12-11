"""Unit tests and optional exhaustive source-to-output checks for the pinned wheel."""

import argparse
import json
import os
import sys
import tempfile
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import import_chorales as importer


class ImportTests(unittest.TestCase):
    def test_rational_tie_chain_across_measures_and_written_silence(self):
        part = ET.fromstring('''<part><measure number="0">
          <attributes><divisions>3</divisions><time><beats>3</beats><beat-type>4</beat-type></time></attributes>
          <note><pitch><step>E</step><alter>-1</alter><octave>4</octave></pitch><duration>2</duration><tie type="start"/></note>
        </measure><measure number="1">
          <note><pitch><step>E</step><alter>-1</alter><octave>4</octave></pitch><duration>1</duration><tie type="stop"/><tie type="start"/></note>
          <note><pitch><step>E</step><alter>-1</alter><octave>4</octave></pitch><duration>2</duration><tie type="stop"/></note>
          <note><rest/><duration>1</duration></note><forward><duration>2</duration></forward>
        </measure></part>''')
        events, bars, locations = importer.project_part(part)
        self.assertEqual(bars[1]['start'], [2, 3])
        self.assertEqual(events, [dict(pitch=dict(letter='E', alter=-1, octave=4), duration=[5, 3]),
                                  dict(pitch=None, duration=[1, 3]), dict(pitch=None, duration=[2, 3])])
        segments = locations['events'][0]['segments']
        self.assertEqual([(s['measureIndex'], s['offset']) for s in segments],
                         [(0, [0, 1]), (1, [0, 1]), (1, [1, 3])])
        self.assertEqual(locations['events'][2]['segments'][0]['kind'], 'forward')
        self.assertEqual(locations['tieIssues'], [])

    def test_reject_hash_before_publication(self):
        with tempfile.TemporaryDirectory() as tmp:
            wheel = Path(tmp) / importer.WHEEL
            wheel.write_bytes(b'incorrect')
            output = Path(tmp) / 'corpus'
            with self.assertRaisesRegex(ValueError, 'SHA-256'):
                importer.import_all(wheel, output)
            self.assertFalse(output.exists())


WHEEL_PATH = os.environ.get('MUSIC21_WHEEL')


class CorpusTests(unittest.TestCase):
    def check_voice(self, part, voice, mapping, bars):
        """Walk the XML and the flattened source segments together, independent of the importer."""
        flattened = []
        cursor = Fraction(0)
        for event, location in zip(voice, mapping['events'], strict=True):
            self.assertEqual(Fraction(*location['start']), cursor)
            duration = Fraction(*event['duration'])
            segments = location['segments']
            self.assertTrue(segments)
            self.assertEqual(duration, sum(Fraction(*seg['duration']) for seg in segments))
            for i, seg in enumerate(segments):
                self.assertEqual(cursor, Fraction(*bars[seg['measureIndex']]['start']) + Fraction(*seg['offset']))
                if i:
                    self.assertIn('start', segments[i - 1]['ties'])
                    self.assertIn('stop', seg['ties'])
                    self.assertIsNotNone(event['pitch'])
                flattened.append((seg, event['pitch']))
                cursor += Fraction(*seg['duration'])
        timed = iter(flattened)
        graces = iter(mapping['graces'])
        divisions = None
        meter = None
        start = Fraction(0)
        for mi, (measure, bar) in enumerate(zip(part.findall('measure'), bars, strict=True)):
            self.assertEqual(bar['number'], measure.attrib['number'])
            self.assertEqual(Fraction(*bar['start']), start)
            offset = Fraction(0)
            note_index = 0
            for item in measure:
                if item.tag == 'attributes':
                    if item.find('time') is not None:
                        meter = [int(item.findtext('time/beats')), int(item.findtext('time/beat-type'))]
                    if item.find('divisions') is not None:
                        divisions = int(item.findtext('divisions'))
                if item.tag not in ('note', 'forward'):
                    continue
                pitch = None
                if item.find('pitch') is not None:
                    pitch = dict(letter=item.findtext('pitch/step'), alter=int(item.findtext('pitch/alter', '0')),
                                 octave=int(item.findtext('pitch/octave')))
                if item.find('grace') is not None:
                    grace = next(graces)
                    self.assertEqual((grace['measureIndex'], grace['noteIndex'], Fraction(*grace['offset']), grace['pitch']),
                                     (mi, note_index, offset, pitch))
                    note_index += 1
                    continue
                seg, output_pitch = next(timed)
                self.assertEqual(output_pitch, pitch)
                duration = Fraction(int(item.findtext('duration')), divisions)
                self.assertEqual((seg['measureIndex'], Fraction(*seg['offset']), Fraction(*seg['duration'])),
                                 (mi, offset, duration))
                self.assertEqual(seg['ties'], [t.attrib['type'] for t in item.findall('tie')])
                if item.tag == 'forward':
                    self.assertEqual(seg['kind'], 'forward')
                else:
                    self.assertEqual(seg['kind'], 'rest' if item.find('rest') is not None else 'note')
                    self.assertEqual(seg['noteIndex'], note_index)
                    note_index += 1
                offset += duration
            self.assertEqual(bar['meter'], meter)
            self.assertEqual(Fraction(*bar['duration']), offset)
            start += offset
        self.assertEqual(start, cursor)
        self.assertIsNone(next(timed, None))
        self.assertIsNone(next(graces, None))

    def test_all_371_against_source(self):
        if not WHEEL_PATH:
            self.skipTest('pass --wheel or set MUSIC21_WHEEL for all 371 checks')
        with tempfile.TemporaryDirectory() as tmp, ZipFile(WHEEL_PATH) as wheel:
            out = Path(tmp) / 'corpus'
            importer.import_all(Path(WHEEL_PATH), out)
            manifest = json.loads((out / 'manifest.json').read_text(encoding='utf-8'))
            entries = manifest['entries']
            self.assertEqual([e['number'] for e in entries], list(range(1, 372)))
            self.assertEqual(len(list((out / 'scores').glob('*.json'))), 371)
            self.assertEqual(len(list((out / 'locations').glob('*.json'))), 371)
            self.assertEqual(len({e['source']['member'] for e in entries}), 350)
            expected_bwv = {26: '20.11', 91: '42.7', 126: '18.5-l', 259: '42.7', 261: '279', 263: '227.11'}
            self.assertEqual({n: entries[n - 1]['bwv'] for n in expected_bwv}, expected_bwv)
            self.assertTrue(entries[125]['source']['member'].endswith('/bwv18.5-lz.mxl'))
            lines = wheel.read(importer.CATALOG).decode().splitlines()
            issues, instruments, grace_counts = [], [], Counter()
            total_events = 0
            for entry in entries:
                n = entry['number']
                with self.subTest(number=n):
                    row_text = f"{n}---||---{entry['bwv']}---||---{entry['title']}---||---{entry['kalmus']}"
                    self.assertIn(row_text, lines[entry['catalogLine'] - 1])
                    root, source = importer.read_source(wheel, entry)
                    self.assertEqual(entry['source'], source)
                    score = json.loads((out / entry['score']).read_text(encoding='utf-8'))
                    loc = json.loads((out / entry['locations']).read_text(encoding='utf-8'))
                    self.assertEqual(set(score), {'version', 'voices'})
                    self.assertEqual((score['version'], loc['version'], loc['number']), (1, 1, n))
                    self.assertEqual(len(score['voices']), 5 if n == 150 else 4)
                    if loc['excludedParts']:
                        instruments.append(n)
                    parts = root.findall('part')
                    entries_by_part = sorted(loc['voices'] + loc['excludedParts'], key=lambda p: p['partIndex'])
                    self.assertEqual([p['partIndex'] for p in entries_by_part], list(range(len(parts))))
                    self.assertEqual([p['partId'] for p in entries_by_part], [p.attrib['id'] for p in parts])
                    self.assertEqual([p['name'] for p in entries_by_part],
                                     [p.findtext('part-name') for p in root.findall('part-list/score-part')])
                    if n == 11:
                        self.assertEqual([v['partIndex'] for v in loc['voices']], [5, 6, 7, 8])
                    if n == 150:
                        self.assertEqual([v['name'] for v in loc['voices']], ['Soprano 1', 'Soprano 2', 'Alto', 'Tenor', 'Bass'])
                    for i, (voice, mapping) in enumerate(zip(score['voices'], loc['voices'], strict=True)):
                        self.assertEqual(mapping['index'], i)
                        self.check_voice(parts[mapping['partIndex']], voice, mapping, loc['measures'])
                        total_events += len(voice)
                        for issue in mapping['tieIssues']:
                            issues.append((n, i, issue['issue'], loc['measures'][issue['measureIndex']]['number']))
                        if mapping['graces']:
                            grace_counts[n] += len(mapping['graces'])
            self.assertEqual(issues, [(252, 2, 'unmatched-start', '18'), (252, 2, 'unmatched-stop', '20')])
            self.assertEqual(instruments, [11, 43, 46, 51, 116, 270, 298, 323, 329, 330, 331, 333, 344, 347, 348, 362, 368])
            self.assertEqual(grace_counts, {209: 2, 271: 1})
            self.assertEqual(total_events, 87080)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--wheel')
    options, remaining = parser.parse_known_args()
    WHEEL_PATH = options.wheel or WHEEL_PATH
    unittest.main(argv=[sys.argv[0], *remaining])
