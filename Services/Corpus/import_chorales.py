"""按原谱书写顺序读入 music21 10.5.2 中的 R001–R371，为每首保存人声乐谱和逐音原谱位置。"""

import argparse
import ast
import hashlib
import json
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET
from zipfile import ZipFile


WHEEL = 'music21-10.5.2-py3-none-any.whl'
SHA256 = 'dba8696eafab709a244b6f18c64399edcccf4e96ddd1e0e4de7eff0a291c2dec'
CATALOG = 'music21/corpus/chorales.py'


def catalog(wheel):
    """从指定类的源码中读取曲目表的字面值，无需执行发行包中的代码。"""
    module = ast.parse(wheel.read(CATALOG), filename=CATALOG)
    cls, = (c for c in module.body if isinstance(c, ast.ClassDef) and c.name == 'ChoraleListRKBWV')
    table, = (n for n in ast.walk(cls) if isinstance(n, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == 'allCat' for t in n.targets))
    rows = {}
    for line_no, line in enumerate(ast.literal_eval(table.value).splitlines(), table.lineno):
        number, bwv, title, kalmus = line.strip().split('---||---')
        number = int(number)
        rows[number] = dict(number=number, bwv=bwv, title=title, kalmus=int(kalmus), catalogLine=line_no)
    if set(rows) != set(range(1, 372)):
        raise ValueError('RKBWV catalog must cover R1 through R371')
    return [rows[i] for i in range(1, 372)]


def read_source(wheel, row):
    bwv = '18.5-lz' if row['number'] == 126 else row['bwv']
    base = f'music21/corpus/bach/bwv{bwv}'
    member, = (base + ext for ext in ('.mxl', '.musicxml', '.xml') if base + ext in wheel.namelist())
    data = wheel.read(member)
    rootfile = None
    if member.endswith('.mxl'):
        with ZipFile(BytesIO(data)) as archive:
            container = ET.fromstring(archive.read('META-INF/container.xml'))
            rootfile = container.find('{*}rootfiles/{*}rootfile').attrib['full-path']
            data = archive.read(rootfile)
    source = dict(member=member, rootfile=rootfile, sha256=hashlib.sha256(data).hexdigest())
    return ET.fromstring(data), source


def ratio(value):
    return [value.numerator, value.denominator]


def read_pitch(note):
    if note.find('chord') is not None or note.find('unpitched') is not None:
        raise ValueError('expected one monophonic vocal strand in each selected part')
    if note.find('rest') is not None:
        return None
    pitch = note.find('pitch')
    if pitch is None or pitch.findtext('step') not in list('ABCDEFG'):
        raise ValueError('missing or invalid written pitch')
    return dict(letter=pitch.findtext('step'), alter=int(pitch.findtext('alter', '0')),
                octave=int(pitch.findtext('octave')))


def project_part(part):
    events, event_map, graces, tie_issues, measures = [], [], [], [], []
    start = Fraction(0)
    divisions = meter = None
    # 记下最近一个带延音起始标记且在时间上仍相邻的原谱段。
    pending = None
    for measure_index, measure in enumerate(part.findall('measure')):
        offset = Fraction(0)
        note_index = 0
        for item in measure:
            if item.tag == 'attributes':
                if item.find('divisions') is not None:
                    divisions = int(item.findtext('divisions'))
                if (time := item.find('time')) is not None:
                    if offset:
                        raise ValueError('mid-measure meter change')
                    meter = [int(time.findtext('beats')), int(time.findtext('beat-type'))]
                continue
            if item.tag in ('print', 'direction', 'sound', 'barline'):
                continue
            if item.tag not in ('forward', 'note') or not divisions or divisions <= 0:
                raise ValueError(f'unsupported vocal timeline element <{item.tag}> or missing divisions')
            segment = dict(measureIndex=measure_index, offset=ratio(offset))
            pitch = None
            ties = []
            if item.tag == 'note':
                segment['noteIndex'] = note_index
                note_index += 1
                if item.findtext('voice', '1') != '1':
                    raise ValueError('multiple XML voices in vocal part')
                pitch = read_pitch(item)
                if item.find('grace') is not None:
                    # 这些装饰音没有标注时值，单独记位置，前后音符保留原时值。
                    graces.append(dict(**segment, pitch=pitch, grace=item.find('grace').attrib))
                    continue
                ties = [tie.attrib['type'] for tie in item.findall('tie')]
            duration = Fraction(int(item.findtext('duration')), divisions)
            if duration <= 0 or not set(ties) <= {'start', 'stop'}:
                raise ValueError('invalid vocal duration or tie')
            segment.update(kind='forward' if item.tag == 'forward' else 'rest' if pitch is None else 'note',
                           duration=ratio(duration), ties=ties)
            join = pending is not None and 'stop' in ties and events[-1]['pitch'] == pitch
            if pending is not None and not join:
                tie_issues.append(dict(issue='unmatched-start', **pending))
            if 'stop' in ties and not join:
                tie_issues.append(dict(issue='unmatched-stop', **segment))
            if join:
                event_map[-1]['segments'].append(segment)
                events[-1]['duration'] = ratio(Fraction(*events[-1]['duration']) + duration)
            else:
                event_map.append(dict(start=ratio(start + offset), segments=[segment]))
                events.append(dict(pitch=pitch, duration=ratio(duration)))
            pending = segment if 'start' in ties else None
            offset += duration
        if not meter or offset <= 0:
            raise ValueError('expected a time signature and a nonempty vocal measure')
        measures.append(dict(number=measure.attrib['number'], start=ratio(start), duration=ratio(offset), meter=meter))
        start += offset
    if pending is not None:
        tie_issues.append(dict(issue='unmatched-start', **pending))
    return events, measures, dict(events=event_map, graces=graces, tieIssues=tie_issues)


def project_score(root):
    if root.tag != 'score-partwise':
        raise ValueError('expected a partwise MusicXML score')
    declarations = root.findall('part-list/score-part')
    parts = root.findall('part')
    if [p.get('id') for p in parts] != [p.get('id') for p in declarations]:
        raise ValueError('part-list and part order differ')
    voices, mapped_voices, excluded = [], [], []
    measures = None
    for part_index, (declaration, part) in enumerate(zip(declarations, parts)):
        name = declaration.findtext('part-name')
        info = dict(partIndex=part_index, partId=part.attrib['id'], name=name)
        if name.split()[0] not in ('Soprano', 'Alto', 'Tenor', 'Bass'):
            excluded.append(info)
            continue
        events, bars, mapping = project_part(part)
        if measures is not None and measures != bars:
            raise ValueError(f'misaligned vocal measures in {name}')
        measures = bars
        mapped_voices.append(dict(index=len(voices), **info, **mapping))
        voices.append(events)
    layout = [v['name'].split()[0] for v in mapped_voices]
    if layout not in (['Soprano', 'Alto', 'Tenor', 'Bass'], ['Soprano', 'Soprano', 'Alto', 'Tenor', 'Bass']):
        raise ValueError(f'unexpected vocal layout {layout}')
    return dict(version=1, voices=voices), dict(version=1, measures=measures, voices=mapped_voices,
                                                excludedParts=excluded)


def fermata_starts(root, mapping, index):
    voice = mapping['voices'][index]
    part = root.findall('part')[voice['partIndex']]
    notes = [bar.findall('note') for bar in part.findall('measure')]
    times = []
    for event in voice['events']:
        for segment in event['segments']:
            if 'noteIndex' not in segment:
                continue
            bar = segment['measureIndex']
            note = notes[bar][segment['noteIndex']]
            if note.find('notations/fermata') is not None:
                times.append(Fraction(*mapping['measures'][bar]['start']) + Fraction(*segment['offset']))
    if len(times) != len(part.findall('measure/note/notations/fermata')):
        raise ValueError('unmapped fermata')
    return times


def write_json(path, value):
    with path.open('w', encoding='utf-8', newline='\n') as out:
        json.dump(value, out, ensure_ascii=False, separators=(',', ':'))
        out.write('\n')


def import_all(wheel_path, output):
    if output.exists():
        raise FileExistsError(f'use a new output directory: {output}')
    output.parent.mkdir(parents=True, exist_ok=True)
    with wheel_path.open('rb') as wheel_file:
        if hashlib.file_digest(wheel_file, 'sha256').hexdigest() != SHA256:
            raise ValueError(f'wheel SHA-256 differs from {SHA256}')
        wheel_file.seek(0)
        with ZipFile(wheel_file) as wheel, TemporaryDirectory(dir=output.parent) as tmp:
            staged = Path(tmp) / 'corpus'
            (staged / 'scores').mkdir(parents=True)
            (staged / 'locations').mkdir()
            entries = []
            for row in catalog(wheel):
                number = row['number']
                try:
                    root, source = read_source(wheel, row)
                    score, locations = project_score(root)
                except (ValueError, KeyError) as exc:
                    raise ValueError(f'R{number:03}: {exc}') from exc
                score_path = f'scores/R{number:03}.json'
                location_path = f'locations/R{number:03}.json'
                write_json(staged / score_path, score)
                write_json(staged / location_path, dict(number=number, **locations))
                entries.append(dict(**row, source=source, score=score_path, locations=location_path))
            manifest = dict(version=1, wheel=WHEEL, wheelSha256=SHA256, catalog=CATALOG, entries=entries)
            write_json(staged / 'manifest.json', manifest)
            staged.rename(output)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wheel', type=Path, required=True, help='music21 10.5.2 发行 wheel 的文件路径')
    parser.add_argument('--out', type=Path, required=True, help='要新建的输出目录，存放乐谱、逐音位置和全曲索引')
    args = parser.parse_args()
    try:
        manifest = import_all(args.wheel, args.out)
    except (OSError, ValueError) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')
    print(f"Imported {len(manifest['entries'])} chorales into {args.out}")


if __name__ == '__main__':
    main()
