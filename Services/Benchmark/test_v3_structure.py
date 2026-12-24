import csv
import json
import os
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from Services.Benchmark.v3 import structure


FIXTURES = Path(__file__).resolve().parents[1]/'IO'/'fixtures'
C4 = '<pitch><step>C</step><octave>4</octave></pitch>'
E4 = '<pitch><step>E</step><octave>4</octave></pitch>'


def xml(body):
    return ('<score-partwise xmlns="http://www.musicxml.org/ns/musicxml">'
            '<part-list><score-part id="P1"><part-name>Piano</part-name>'
            '<score-instrument id="I1"><instrument-name>Piano</instrument-name></score-instrument>'
            '</score-part></part-list><part id="P1">'+body+'</part></score-partwise>')


def attributes(beats, divisions, extra=''):
    return (f'<attributes><divisions>{divisions}</divisions><time><beats>{beats}</beats>'
            f'<beat-type>4</beat-type></time>{extra}</attributes>')


class StructureTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def parse_xml(self, body):
        path = self.root/'isolated.musicxml'
        path.write_text(xml(body), encoding='utf-8')
        return structure.parse(path, 'lieder')

    def test_repository_fixtures_and_source_mapping(self):
        for name, voices in [('hello-world', 1), ('bwv269-pickup', 4)]:
            with self.subTest(name=name):
                path = FIXTURES/(name+'.musicxml')
                record = structure.parse(path, 'quartets')
                self.assertEqual(json.loads(json.dumps(record)), structure.parse(path, 'quartets'))
                self.assertEqual(record['losses'], [])
                self.assertEqual(record['counts']['scoring_voices'], voices)
                self.assertEqual(record['counts']['peak_polyphony'], voices)
                self.assertEqual(record['fidelity']['checked_events'], voices)
                self.assertTrue(structure.verify(record, record)['ok'])
                self.assertEqual(len(record['event_map']), voices)
                for event in record['events']:
                    self.assertEqual(record['event_map'][event['source_id']], event['id'])
                    self.assertGreater(event['source']['child'], 0)
        self.assertTrue(all(bar['pickup'] and bar['duration_qb'] == '1' for bar in record['measures']))
        subset = structure.project(record, 1, 1, [('P3', '1', '1'), ('P1', '1', '1')])
        self.assertEqual(subset['counts']['scoring_voices'], 2)
        self.assertEqual(subset['score']['voices'][0][0]['id'], record['events'][2]['id'])
        self.assertTrue(structure.verify(record, subset)['ok'])
        for name in ('duet-shared-part', 'duet-two-parts'):
            duet = structure.parse(FIXTURES/(name+'.musicxml'), 'lieder')
            self.assertEqual(duet['counts']['notated_voices'], 2)
            self.assertEqual(sum(e['rest'] for e in duet['events']), 1)
            self.assertEqual([e['quarterbeats'] for e in duet['events']], ['0', '1', '0', '1'])
            self.assertIn('missing_meter', duet['losses'])

    def test_mxl_chord_tracks_are_not_distinct_voices(self):
        body = ('<measure number="1">'+attributes(1, 8)+f'<note>{C4}<duration>8</duration></note>'
                f'<note><chord/>{E4}<duration>8</duration></note></measure>')
        path = self.root/'chord.mxl'
        with ZipFile(path, 'w') as archive:
            archive.writestr('META-INF/container.xml', '<container xmlns="urn:oasis:names:tc:opendocument:xmlns:container">'
                             '<rootfiles><rootfile full-path="nested/main.xml"/></rootfiles></container>')
            archive.writestr('nested/main.xml', xml(body))
        record = structure.parse(path, 'quartets')
        self.assertEqual(record['member'], 'nested/main.xml')
        self.assertEqual(record['counts'], dict(instruments=1, notated_voices=1, scoring_voices=1,
                                                tracks=2, peak_polyphony=2))
        self.assertTrue(all(e['chord'] and e['quarterbeats'] == '0' for e in record['events']))
        self.assertEqual([e['source']['chord'] for e in record['events']], [False, True])
        self.assertTrue(structure.verify(record, record)['ok'])
        self.assertEqual([v[0]['pitch']['letter'] for v in record['score']['voices']], ['C', 'E'])

    def test_meter_change_and_tie_boundaries(self):
        record = self.parse_xml('<measure number="1">'+attributes(1, 3)+
                                f'<note>{C4}<duration>3</duration><tie type="start"/></note></measure>'
                                '<measure number="2">'+attributes(2, 5)+
                                f'<note>{C4}<duration>10</duration><notations><tied type="stop"/></notations></note>'
                                '</measure>')
        self.assertEqual(record['losses'], [])
        self.assertEqual([e['tie'] for e in record['events']], ['start', 'stop'])
        self.assertEqual(len({e['tie_chain'] for e in record['events']}), 1)
        self.assertEqual([e['duration_qb'] for e in record['events']], ['1', '2'])
        self.assertEqual([m['meter'] for m in record['measures']], ['1/4', '2/4'])
        for mc in (1, 2):
            subset = structure.project(record, mc, mc)
            self.assertIn('boundary_tie', subset['losses'])
            self.assertIsNone(subset['score'])
        record['score']['voices'][0][1].pop('tie')
        self.assertIn('tie', structure.verify(record, record)['fields']['tie'])

    def test_no_reconstruction_of_forward_gaps(self):
        body = ('<measure number="1">'+attributes(1, 3)+'<forward><duration>1</duration></forward>'
                f'<note>{C4}<duration>2</duration></note></measure>')
        record = self.parse_xml(body)
        self.assertEqual(record['events'][0]['quarterbeats'], '1/3')
        self.assertEqual(record['events'][0]['duration_qb'], '2/3')
        self.assertIn('gap', record['losses'])
        self.assertIsNone(record['score'])
        rest = self.parse_xml(body.replace('<forward>', '<note><rest/>').replace('</forward>', '</note>'))
        self.assertEqual(rest['losses'], [])
        self.assertIsNone(rest['score']['voices'][0][0]['pitch'])
        self.assertEqual(rest['score']['voices'][0][0]['duration'], [1, 3])

    def test_written_marks_and_unsupported_projection(self):
        change = '<transpose><diatonic>-1</diatonic><chromatic>-2</chromatic></transpose>'
        record = self.parse_xml('<measure number="1">'+attributes(1, 1, change)+
                                f'<note><grace slash="yes"/>{C4}</note><note><cue/>{C4}<duration>1</duration></note>'
                                '<barline><ending number="1" type="start"/><repeat direction="backward"/></barline>'
                                '</measure>')
        self.assertEqual(len(record['events']), 2)
        self.assertEqual(record['events'][0]['duration_qb'], '0')
        self.assertEqual(record['events'][1]['sounding_midi'], 58)
        self.assertEqual(record['events'][1]['midi'], 60)
        self.assertTrue({'grace', 'cue', 'repeat', 'ending', 'transposition'} <= set(record['losses']))
        self.assertIn('slash="yes"', record['events'][0]['source']['marks'][0])
        self.assertIn('number="1"', record['notation']['marks'][-1]['xml'])
        self.assertIsNone(record['score'])
        micro = self.parse_xml('<measure number="1">'+attributes(1, 1)+
                               '<note><pitch><step>C</step><alter>0.5</alter><octave>4</octave></pitch>'
                               '<duration>1</duration></note></measure>')
        self.assertEqual(micro['events'][0]['midi'], '121/2')
        self.assertIn('microtone', micro['losses'])

    def test_corrupt_position_or_score(self):
        for malformed in ('<backup><duration>1</duration></backup>',
                          f'<note><chord/>{C4}<duration>1</duration></note>'):
            with self.assertRaises(ValueError):
                self.parse_xml('<measure number="1">'+attributes(1, 1)+malformed+'</measure>')
        record = structure.parse(FIXTURES/'hello-world.musicxml', 'lieder')
        for change, reason in [({'id': 'different'}, 'event_id'), ({'pitch': None}, 'rest'),
                               ({'duration': [2, 1]}, 'duration')]:
            damaged = deepcopy(record)
            damaged['score']['voices'][0][0].update(change)
            self.assertIn(reason, structure.verify(record, damaged)['losses'])

    def test_verify_recomputes_projection_metadata(self):
        record = structure.parse(FIXTURES/'bwv269-pickup.musicxml', 'quartets')
        original = deepcopy(record)
        for field in ('window', 'tracks', 'counts'):
            with self.subTest(field=field):
                damaged = deepcopy(record)
                if field == 'window':
                    damaged[field]['duration_qb'] = '9'
                elif field == 'tracks':
                    damaged[field].reverse()
                else:
                    damaged[field]['scoring_voices'] = 1
                outcome = structure.verify(record, damaged)
                self.assertFalse(outcome['ok'])
                self.assertIn('projection_'+field, outcome['fields']['mapping'])
        self.assertEqual(record, original)
        malformed = deepcopy(record)
        malformed.pop('tracks')
        self.assertIn('schema', structure.verify(record, malformed)['losses'])
        damaged = deepcopy(record)
        event = damaged['events'][0]
        before = event['id']
        event['id'] = 'changed-event'
        damaged['event_map'][event['source_id']] = event['id']
        for line in damaged['score']['voices']:
            for item in line:
                if item['id'] == before:
                    item['id'] = event['id']
        self.assertIn('event_id', structure.verify(damaged, damaged)['losses'])

    def test_verify_rechecks_tie_boundaries(self):
        record = self.parse_xml('<measure number="1">'+attributes(1, 1)+
                                f'<note>{C4}<duration>1</duration><tie type="start"/></note></measure>'
                                '<measure number="2">'+
                                f'<note>{C4}<duration>1</duration><tie type="stop"/></note></measure>')
        self.assertTrue(structure.verify(record, record)['ok'])
        damaged = structure.project(record, 1, 1)
        self.assertIn('boundary_tie', damaged['losses'])
        damaged['score'] = dict(version=1, voices=[[deepcopy(record['score']['voices'][0][0])]])
        damaged['losses'] = []
        damaged['fidelity'] = dict(ok=True)
        outcome = structure.verify(record, damaged)
        self.assertFalse(outcome['ok'])
        self.assertIn('boundary_tie', outcome['fields']['tie'])

    def test_dcml_exact_times_and_companion_tables(self):
        for table in ('notes', 'measures', 'rests'):
            (self.root/table).mkdir()
        notes = self.root/'notes'/'K279-1.notes.tsv'
        notes.write_text('mc\tquarterbeats\tduration_qb\tmc_onset\tduration\tstaff\tvoice\tmidi\ttied\tname\n'
                         '1\t0.333333\t0.666667\t1/12\t1/6\t1\t1\t60\t\tB#3\n'
                         '1\t0.333333\t0.666667\t1/12\t1/6\t1\t1\t64\t\tE4\n', encoding='utf8')
        measures = self.root/'measures'/'K279-1.measures.tsv'
        measures.write_text('mc\tmn\tquarterbeats\tact_dur\ttimesig\tmc_offset\n'
                            '1\t0\t0\t1/4\t3/4\t1/2\n', encoding='utf8')
        rests = self.root/'rests'/'K279-1.rests.tsv'
        rests.write_text('mc\tmc_onset\tduration\tstaff\tvoice\n1\t0\t1/12\t1\t1\n', encoding='utf8')
        record = structure.parse(notes, 'mozart')
        self.assertEqual(record['work'], 'mozart/K279')
        self.assertEqual(set(record['companions']), {'measures', 'rests'})
        self.assertEqual(record['events'][0]['pitch'], dict(letter='B', octave=3, alter=1))
        self.assertEqual(record['events'][0]['quarterbeats'], '1/3')
        self.assertEqual(record['events'][0]['duration_qb'], '2/3')
        self.assertEqual(record['events'][0]['source']['line'], 2)
        self.assertTrue(all(e['chord'] for e in record['events'][:2]))
        self.assertTrue(record['measures'][0]['pickup'])
        self.assertIn('gap', record['losses'])
        self.assertEqual(len(record['events']), 3)
        notes.write_text('mc\tquarterbeats\tduration_qb\tmc_onset\tduration\tstaff\tvoice\tmidi\ttied\ttpc\n'
                         '1\t0.333333\t0.666667\t1/12\t1/6\t1\t1\t60\t\t0\n', encoding='utf8')
        single = structure.parse(notes, 'mozart')
        self.assertTrue(structure.verify(single, single)['ok'])
        self.assertEqual(single['score']['voices'][0][1]['duration'], [2, 3])
        self.assertEqual(single['score']['voices'][0][1]['pitch']['letter'], 'C')

    def test_dcml_missing_evidence(self):
        path = self.root/'K001.notes.tsv'
        path.write_text('mc\tquarterbeats\tduration_qb\tstaff\tvoice\tmidi\ttied\n1\t0\t1\t1\t1\t60\t-1\n',
                        encoding='utf8')
        record = structure.parse(path, 'scarlatti')
        self.assertTrue({'spelling', 'measures', 'rests'} <= set(record['missing']))
        self.assertTrue({'broken_tie', 'missing_measure', 'missing_spelling'} <= set(record['losses']))
        self.assertIsNone(record['score'])
        self.assertIsNone(record['events'][0]['pitch'])

    @unittest.skipUnless(os.environ.get('MUSICLIB_DCML_ROOT'), 'requires the licensed DCMLab research corpus')
    def test_authorized_research_tables(self):
        root = Path(os.environ['MUSICLIB_DCML_ROOT'])
        for collection in ('mozart', 'chopin', 'beethoven', 'chorales', 'scarlatti'):
            paths = sorted((root/collection/'notes').glob('*.tsv'))
            if not paths and collection in ('chorales', 'scarlatti'):
                continue
            with self.subTest(collection=collection):
                record = structure.parse(paths[0], collection)
                with paths[0].open(encoding='utf-8-sig', newline='') as stream:
                    total = sum(1 for _ in csv.DictReader(stream, delimiter='\t'))
                self.assertEqual(total, sum(e['source']['table'] == 'notes' for e in record['events']))
                self.assertEqual(len(record['events']), len(record['event_map']))
                self.assertTrue(any(Fraction(e['duration_qb']) > 0 for e in record['events'] if e['duration_qb']))
