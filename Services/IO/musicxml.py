"""MusicXML 4.0 score-partwise subset, one sequential voice in each part."""

import re
from fractions import Fraction
from math import lcm
from xml.etree import ElementTree as ET


def write(score):
    voices = score['voices']
    if not voices:
        raise ValueError('MusicXML requires at least one part')
    root = ET.Element('score-partwise', version='4.0')
    part_list = ET.SubElement(root, 'part-list')
    for index, events in enumerate(voices, start=1):
        part_id = f'P{index}'
        entry = ET.SubElement(part_list, 'score-part', id=part_id)
        ET.SubElement(entry, 'part-name').text = f'Voice {index}'
        measure = ET.SubElement(ET.SubElement(root, 'part', id=part_id), 'measure', number='1')
        divisions = lcm(*(event['duration'][1] for event in events))
        attributes = ET.SubElement(measure, 'attributes')
        ET.SubElement(attributes, 'divisions').text = str(divisions)
        for event in events:
            n, d = event['duration']
            if n == 0:
                raise ValueError('MusicXML requires positive note and rest durations')
            note = ET.SubElement(measure, 'note')
            p = event['pitch']
            if p is None:
                ET.SubElement(note, 'rest')
            else:
                if not 0 <= p['octave'] <= 9:
                    raise ValueError('MusicXML octave must be in 0..9')
                pitch = ET.SubElement(note, 'pitch')
                for tag, field in [('step', 'letter'), ('alter', 'alter'), ('octave', 'octave')]:
                    ET.SubElement(pitch, tag).text = str(p[field])
            ET.SubElement(note, 'duration').text = str(n * (divisions // d))
    ET.indent(root)
    return ET.tostring(root, encoding='utf-8', xml_declaration=True)


def shape(node, *children, attrs=()):
    """Structural elements must not hide unsupported attributes, elements or text."""
    if set(node.attrib) - set(attrs) or any(c.tag not in children for c in node):
        raise ValueError(f'unsupported children or attributes in <{node.tag}>')
    if (node.text or '').strip() or any((c.tail or '').strip() for c in node):
        raise ValueError(f'unexpected text in <{node.tag}>')


def text(node):
    if len(node) or node.attrib or not (node.text or '').strip():
        raise ValueError(f'expected plain text in <{node.tag}>')
    return node.text.strip()


def integer(node):
    value = text(node)
    if not re.fullmatch(r'[+-]?[0-9]+', value):
        raise ValueError(f'expected an integer in <{node.tag}>')
    return int(value)


def read_event(note, divisions):
    shape(note, 'pitch', 'rest', 'duration', 'voice')
    tags = [n.tag for n in note]
    if tags[-1:] == ['voice']:
        if text(note[-1]) != '1':
            raise ValueError('expected a single voice numbered 1 in this part')
        tags.pop()
    if tags not in (['rest', 'duration'], ['pitch', 'duration']):
        raise ValueError('expected one pitch or rest followed by duration')
    ticks = integer(note[1])
    if ticks <= 0:
        raise ValueError('MusicXML duration must be positive')
    duration = Fraction(ticks, divisions)
    p = None
    if note[0].tag == 'rest':
        shape(note[0])
    else:
        pitch = note[0]
        shape(pitch, 'step', 'alter', 'octave')
        if [c.tag for c in pitch] not in (['step', 'octave'], ['step', 'alter', 'octave']):
            raise ValueError('invalid pitch structure')
        step, octave = text(pitch[0]), integer(pitch[-1])
        if step not in tuple('CDEFGAB') or not 0 <= octave <= 9:
            raise ValueError('invalid MusicXML step or octave')
        p = dict(letter=step, alter=integer(pitch[1]) if len(pitch) == 3 else 0, octave=octave)
    return dict(pitch=p, duration=[duration.numerator, duration.denominator])


def read(data):
    root = ET.fromstring(data)
    if root.tag != 'score-partwise' or root.get('version') != '4.0':
        raise ValueError('expected MusicXML 4.0 score-partwise')
    shape(root, 'part-list', 'part', attrs=('version',))
    if len(root) < 2 or root[0].tag != 'part-list' or any(p.tag != 'part' for p in root[1:]):
        raise ValueError('expected part-list followed by parts')
    shape(root[0], 'score-part')
    ids = []
    for entry in root[0]:
        shape(entry, 'part-name', attrs=('id',))
        part_id = entry.get('id')
        if not part_id or part_id in ids or [x.tag for x in entry] != ['part-name']:
            raise ValueError('invalid score-part declaration')
        text(entry[0])
        ids.append(part_id)
    if ids != [p.get('id') for p in root[1:]]:
        raise ValueError('part IDs or order differ from the part-list')
    voices = []
    for part in root[1:]:
        shape(part, 'measure', attrs=('id',))
        if len(part) != 1:
            raise ValueError('expected one measure per part')
        measure = part[0]
        shape(measure, 'attributes', 'note', attrs=('number',))
        if not measure.get('number') or not len(measure) or measure[0].tag != 'attributes':
            raise ValueError('expected numbered measure starting with divisions')
        attributes = measure[0]
        shape(attributes, 'divisions')
        if [a.tag for a in attributes] != ['divisions']:
            raise ValueError('expected exactly one divisions value')
        divisions = integer(attributes[0])
        if divisions <= 0 or any(n.tag != 'note' for n in measure[1:]):
            raise ValueError('expected positive divisions followed by notes')
        voices.append([read_event(note, divisions) for note in measure[1:]])
    return dict(version=1, voices=voices)
