"""按井间谱格行与 MusicXML 小节对读韩国正乐的同源谱本。"""
import argparse
import hashlib
import json
import re
import xml.etree.ElementTree as ET
from collections import Counter
from fractions import Fraction
from pathlib import Path, PurePosixPath
from unicodedata import normalize
from zipfile import ZipFile

from audit_report import check
from world import json_file


COMMIT = 'def967175be081b679a4c32307becf6a2dca92ce'
ARCHIVES = {'jg_text.zip': '5e233a2cbc859cd8e5bca3fb4f7ff88ed8e756b9a2d3b987bd2ef3704a183338',
            'musicxml.zip': '7113fbe34dba631509601356606c05d18db21397fb288555d9c8906a3c27f2ff'}


def members(archive, extensions):
    found = {}
    for raw in archive.namelist():
        path = PurePosixPath(raw)
        if path.suffix.lower() not in extensions or '__MACOSX' in path.parts or path.name.startswith('.'):
            continue
        name = normalize('NFC', path.stem)
        check(name not in found, f'duplicate score {name}')
        found[name] = raw
    return found


def text_parts(raw):
    text = raw.decode('utf-8-sig').replace('\r\n', '\n').replace('\r', '\n')
    line = text[:len(text)-len(text.lstrip())].count('\n') + 1
    parts = []
    for block in text.strip().split('\n\n'):
        rows = []
        for index, content in enumerate(block.split('\n'), 1):
            cells = content.split('|')
            positions = [[m.group() for m in re.finditer(r':\d+', cell)] for cell in cells]
            rows.append(dict(line=line, row=index, cells=cells, positions=positions))
            line += 1
        parts.append(rows)
        line += 1
    return parts


def xml_measures(part):
    divisions, meter = None, None
    measures = []
    for index, bar in enumerate(part.findall('measure'), 1):
        notes = []
        cursor = length = Fraction(0)
        for item in bar:
            if item.tag == 'attributes':
                if item.find('divisions') is not None:
                    divisions = Fraction(item.findtext('divisions'))
                    check(divisions > 0, 'positive divisions')
                if item.find('time') is not None:
                    meter = [item.findtext('time/beats'), item.findtext('time/beat-type')]
            if item.tag not in ('note', 'forward', 'backup'):
                continue
            check(divisions is not None, f'{part.get("id")} bar {index} divisions')
            duration = Fraction(item.findtext('duration', '0')) / divisions
            if item.tag != 'note':
                cursor += duration if item.tag == 'forward' else -duration
                length = max(length, cursor)
                continue
            grace = item.find('grace') is not None
            rest = item.find('rest') is not None
            chord = item.find('chord') is not None
            check(not chord or notes, f'first note in chord {index}')
            onset = Fraction(notes[-1]['onset']) if chord else cursor
            sound = None if rest else {k: item.findtext('pitch/' + k) for k in ('step', 'alter', 'octave')}
            check(grace or duration > 0, f'bar {index} empty duration')
            notes.append(dict(note=len(notes)+1, onset=str(onset), duration=str(duration), pitch=sound,
                              voice=item.findtext('voice'), kind=item.findtext('type'), grace=grace, rest=rest,
                              chord=chord, ties=[t.get('type') for t in item.findall('tie')],
                              tied=[t.get('type') for t in item.findall('notations/tied')],
                              slurs=[t.attrib for t in item.findall('notations/slur')],
                              ornaments=[t.tag for t in item.findall('notations/ornaments/*')]))
            if not chord:
                cursor += duration
            length = max(length, onset + duration)
        measures.append(dict(index=index, number=bar.get('number'), meter=meter, quarters=str(length), notes=notes))
    return measures


def align(rows, bars):
    if len(rows) != len(bars):
        return None
    pairs = []
    ratios = Counter()
    for row, bar in zip(rows, bars, strict=True):
        cells = len(row['cells'])
        duration = Fraction(bar['quarters'])
        ratio = str(duration/cells)
        ratios[ratio] += 1
        pairs.append(dict(line=row['line'], measure=bar['index'], cells=cells, quarters=str(duration),
                          quartersPerCell=ratio))
    mode = [r for r in ratios if ratios[r] == max(ratios.values())]
    different = [p['line'] for p in pairs if p['quartersPerCell'] not in mode]
    return dict(pairs=pairs, ratios=ratios, modes=mode, nonModalLines=different)


def pair(name, text, xml):
    title, *instruments = name.split('_')
    blocks = text_parts(text)
    root = ET.fromstring(xml)
    check(root.tag == 'score-partwise', f'{name} XML root')
    declarations = root.findall('part-list/score-part')
    parts = root.findall('part')
    ids = [part.get('id') for part in parts]
    check(ids == [p.get('id') for p in declarations] and len(set(ids)) == len(ids), f'{name} part order')
    check(len(instruments) == len(blocks) == len(parts), f'{name} part count')
    voices = []
    for i, (instrument, rows, part, decl) in enumerate(zip(instruments, blocks, parts, declarations, strict=True), 1):
        bars = xml_measures(part)
        voices.append(dict(index=i, instrument=instrument, partId=part.get('id'), partName=decl.findtext('part-name'),
                           rows=rows, measures=bars, alignment=align(rows, bars)))
    return dict(name=name, title=title, parts=voices)


def verify_pair(score, text, xml):
    rows = text_parts(text)
    parts = ET.fromstring(xml).findall('part')
    instruments = score['name'].split('_')[1:]
    check(len(score['parts']) == len(rows) == len(parts) == len(instruments), 'part count')
    for i, voice in enumerate(score['parts']):
        here = f'{score["name"]} part {i+1}'
        check((voice['index'], voice['instrument'], voice['partId']) ==
              (i+1, instruments[i], parts[i].get('id')), f'{here} instrument order')
        check(voice['rows'] == rows[i], f'{here} source lines')
        bars = xml_measures(parts[i])
        check(voice['measures'] == bars, f'{here} XML measures')
        check(voice['alignment'] == align(rows[i], bars), f'{here} alignment')


def collect(directory):
    for name, digest in ARCHIVES.items():
        with (directory / name).open('rb') as stream:
            check(hashlib.file_digest(stream, 'sha256').hexdigest() == digest, f'{name} SHA256')
    with ZipFile(directory / 'jg_text.zip') as jg, ZipFile(directory / 'musicxml.zip') as music:
        texts = members(jg, {'.txt'})
        scores = members(music, {'.musicxml', '.xml'})
        check(texts.keys() == scores.keys() and len(texts) == 91, 'paired filenames')
        for name in sorted(texts):
            text, xml = jg.read(texts[name]), music.read(scores[name])
            result = pair(name, text, xml)
            yield dict(text=texts[name], xml=scores[name], **result), text, xml


def count_score(score, totals, mismatches, ratios):
    totals['scores'] += 1
    totals['alignedScores'] += all(p['alignment'] is not None for p in score['parts'])
    for part in score['parts']:
        totals.update(parts=1, rows=len(part['rows']), measures=len(part['measures']))
        if part['alignment'] is None:
            mismatches.append(dict(name=score['name'], index=part['index'], instrument=part['instrument'],
                                   rows=len(part['rows']), measures=len(part['measures'])))
        else:
            totals['alignedParts'] += 1
            totals['pairedRows'] += len(part['rows'])
            aligned = part['alignment']
            totals['variableRatios'] += len(aligned['ratios']) > 1
            ratios.update(aligned['ratios'])
        for bar in part['measures']:
            for n in bar['notes']:
                totals.update(notes=1, grace=int(n['grace']), rest=int(n['rest']), ornaments=len(n['ornaments']),
                              tiedNotes=int(bool(n['ties'] or n['tied'])))


def study(directory, output):
    totals, ratios, mismatches = Counter(), Counter(), []
    output.mkdir()
    with (output / 'scores.jsonl').open('x', encoding='utf-8', newline='\n') as stream:
        for score, _, _ in collect(directory):
            count_score(score, totals, mismatches, ratios)
            stream.write(json.dumps(score, ensure_ascii=False, separators=(',', ':')) + '\n')
    fields = ('scores', 'parts', 'alignedScores', 'alignedParts', 'rows', 'measures', 'notes', 'grace', 'rest', 'ornaments')
    check(tuple(totals[k] for k in fields) == (91, 454, 82, 435, 12002, 11941, 181612, 16717, 3326, 0),
          f'Jeongganbo totals {totals}')
    check(len(mismatches) == 19 and sum(ratios.values()) == totals['pairedRows'], 'alignment coverage')
    result = dict(commit=COMMIT, sha256=ARCHIVES, totals=totals, quartersPerCell=ratios, unaligned=mismatches)
    json_file(output / 'summary.json', result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    print(json.dumps(study(args.sources, args.output)['totals']))
