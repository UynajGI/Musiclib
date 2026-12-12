"""从 BWV 436 固定原谱导出空白分析表，逐事件核对分组、节拍和两棵树。"""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

import reduction
from audit_report import Piece, check, load
from import_chorales import SHA256, catalog, project_score, read_source, write_json


TREES = ('timeSpan', 'prolongation')
CONNECTIONS = ('strong', 'weak', 'progression', 'unknown')
METADATA = ('analyst', 'version', 'method')


def original(corpus, wheel_path):
    with wheel_path.open('rb') as stream:
        check(hashlib.file_digest(stream, 'sha256').hexdigest() == SHA256, 'music21 wheel')
    manifest = load(corpus / 'manifest.json')
    entry = manifest['entries'][277]
    with ZipFile(wheel_path) as wheel:
        row = catalog(wheel)[277]
        root, source = read_source(wheel, row)
        score, locations = project_score(root)
    check(manifest['wheelSha256'] == SHA256 and entry['number'] == row['number'] == 278 and
          entry['source'] == source, 'R278 source')
    check(load(corpus / entry['score']) == score, 'R278 score')
    check(load(corpus / entry['locations']) == dict(number=278, **locations), 'R278 locations')
    piece = Piece(corpus, entry)
    result = json.loads(json.dumps(reduction.study(piece)))
    reduction.replay(piece, result)
    return source, result


def template(source, rows):
    frames = []
    for row in rows:
        voices = [{k: v[k] for k in ('partId', 'event', 'attack', 'pitch', 'start', 'duration',
                                      'measureIndex', 'measure', 'noteIndex', 'offsetAtTime')} for v in row['voices']]
        frames.append(dict(beat=row['beat'], voices=voices, strength=None, timeSpan=None, prolongation=None))
    return dict(format='R278-1', wheel=SHA256, source=source, frames=frames, grouping=None,
                independent=None, **dict.fromkeys(METADATA))


def baseline(result, blank):
    def grouping(starts):
        if len(starts) == 1:
            return starts[0]
        cut = len(starts) // 2
        return [grouping(starts[:cut]), grouping(starts[cut:])]
    groups = grouping([g['beats'][0] for g in result['groups']])
    by_time = {r['beat']: dict(strength=r['strength'], timeSpan=[], prolongation=[]) for r in result['frames']}
    for kind in TREES:
        item = result['hierarchy'][kind]
        labels = {b['child']: b['connection'] for b in item['branches']}
        def record(node):
            if 'children' not in node:
                return node['head']
            left, right = node['children']
            record(left)
            end = record(right)
            head = node['head']
            child = left['head'] if head == right['head'] else right['head']
            by_time[end][kind].append(head if kind == 'timeSpan' else [head, labels[child]])
            return end
        record(item['root'])
    frames = [dict(f, **by_time[f['beat']]) for f in blank['frames']]
    return dict(blank, frames=frames, grouping=groups)


def requirements(grouping, beats, strengths):
    starts, spans = [], []
    def collect(node):
        if isinstance(node, str):
            check(node in strengths, f'unknown group start {node}')
            starts.append(node)
            return
        check(isinstance(node, list) and len(node) == 2, 'binary grouping')
        i = len(starts)
        for child in node:
            collect(child)
        spans.append((i, len(starts)))
    collect(grouping)
    indices = [beats.index(t) for t in starts]
    check(indices[0] == 0 and indices == sorted(set(indices)), 'group start order')
    indices.append(len(beats))
    required = [('group', tuple(beats[indices[i]:indices[j]])) for i, j in spans]
    for i, start in enumerate(indices[:-1]):
        stop = indices[i+1]
        required.append(('block', tuple(beats[start:stop])))
        for level in (1, 2):
            first = start
            for j in range(start+1, stop):
                if strengths[beats[j]] >= level:
                    required.append(('pulse', tuple(beats[first:j])))
                    first = j
            required.append(('pulse', tuple(beats[first:stop])))
    return required


def assemble(frames, kind):
    stack, labels = [], {}
    for frame in frames:
        beat = frame['beat']
        stack.append(dict(head=beat))
        joins = frame[kind]
        check(isinstance(joins, list), f'{kind} {beat} joins')
        for ordinal, join in enumerate(joins):
            here = f'{kind} {beat} join {ordinal}'
            check(len(stack) >= 2, f'{here} missing child')
            right, left = stack.pop(), stack.pop()
            head = join
            if kind == 'prolongation':
                check(isinstance(join, list) and len(join) == 2 and join[1] in CONNECTIONS, f'{here} connection')
                head, connection = join
            check(head in (left['head'], right['head']), f'{here} head {head}')
            if kind == 'prolongation':
                child = left['head'] if head == right['head'] else right['head']
                labels[child] = connection
            stack.append(dict(head=head, children=[left, right]))
    check(len(stack) == 1, f'{kind} incomplete tree {len(stack)} roots')
    return stack[0], labels


def validate_frames(doc, blank):
    check(doc.keys() == blank.keys(), 'analysis fields')
    for key in ('format', 'wheel', 'source'):
        check(doc[key] == blank[key], f'R278 {key}')
    frames = doc['frames']
    check(isinstance(frames, list) and len(frames) == len(blank['frames']), 'frame count')
    for frame, original in zip(frames, blank['frames'], strict=True):
        beat = original['beat']
        check(frame.keys() == original.keys() and frame['beat'] == beat, f'{beat} frame order')
        check(type(frame['strength']) is int and 0 <= frame['strength'] <= 2, f'{beat} strength')
        check(isinstance(frame['voices'], list) and len(frame['voices']) == 4, f'{beat} voices')
        for role, voice, source in zip('SATB', frame['voices'], original['voices'], strict=True):
            here = f'{beat} {role}{source["event"]}'
            check(voice.keys() == source.keys(), f'{here} fields')
            for k, value in source.items():
                check(type(voice[k]) is type(value) and voice[k] == value, f'{here} {k}')


def interpret(doc, blank, rows):
    validate_frames(doc, blank)
    frames = doc['frames']
    strengths = {r['beat']: r['strength'] for r in frames}
    required = requirements(doc['grouping'], list(strengths), strengths)
    harmonic = {r['beat']: reduction.harmonic(r) for r in rows}
    points = {t: dict(groupStart=False, groupsEnding=[], strength=s, timeSpanParent=None,
                      prolongationParent=None, timeSpanHeads=[], prolongationHeads=[], connection=None)
              for t, s in strengths.items()}
    for kind, beats in required:
        if kind == 'block':
            points[beats[0]]['groupStart'] = True
        if kind != 'pulse':
            points[beats[-1]]['groupsEnding'].append(beats[0])
    issues = defaultdict(list)
    roots, trees = {}, {}
    for kind in TREES:
        root, labels = assemble(frames, kind)
        tree, spans = reduction.inspect_structure(root, rows, required if kind == 'timeSpan' else [])
        roots[kind] = root['head']
        trees[kind] = tree
        order = strengths if kind == 'timeSpan' else harmonic
        for beats, head in spans.items():
            if len(beats) == 1:
                continue
            points[beats[-1]][kind + 'Heads'].append([beats[0], head])
            best = max(beats, key=order.__getitem__)
            if order[head] < order[best]:
                issues[kind].append(dict(start=beats[0], end=beats[-1], head=head, preferred=best))
        for branch in tree['branches']:
            child, parent = branch['child'], branch['parent']
            points[child][kind + 'Parent'] = parent
            if kind == 'timeSpan':
                continue
            points[child]['connection'] = labels[child]
            if labels[child] != branch['connection']:
                issues['relation'].append(dict(child=child, parent=parent, label=labels[child],
                                               computed=branch['connection']))
    importance = trees['timeSpan']['importance']
    for branch in trees['prolongation']['branches']:
        child, parent = branch['child'], branch['parent']
        if importance[child] > importance[parent]:
            issues['importance'].append(dict(child=child, parent=parent))
    return dict(roots=roots, points=points, preferenceConflicts={k: issues[k] for k in (*TREES, 'importance')},
                relationDifferences=issues['relation'])


def read_analysis(path, blank, rows):
    raw = path.read_bytes()
    doc = json.loads(raw)
    check(doc.get('independent') is True, 'independent analysis required')
    for field in METADATA:
        value = doc.get(field)
        check(isinstance(value, str) and value.strip() and value == value.strip(), f'missing {field}')
    result = interpret(doc, blank, rows)
    return dict(file=path.name, sha256=hashlib.sha256(raw).hexdigest(), **{k: doc[k] for k in METADATA}, **result)


def compare(left, right):
    totals, detail = {}, []
    first = None
    for beat, a in left['points'].items():
        b = right['points'][beat]
        states = dict(agree=[], differ=[], unresolved=[])
        for field, value in a.items():
            counts = totals.setdefault(field, Counter(agree=0, differ=0, unresolved=0))
            state = 'agree' if value == b[field] else 'differ'
            if field == 'connection' and (a['prolongationParent'] != b['prolongationParent'] or
                                          value in (None, 'unknown') or b[field] in (None, 'unknown')):
                state = 'unresolved'
            counts[state] += 1
            states[state].append(field)
        if states['differ'] and first is None:
            first = dict(beat=beat, fields=states['differ'])
        detail.append(dict(beat=beat, **states))
    return dict(counts=totals, firstDifference=first, events=detail)


def study(source, result, paths):
    blank = template(source, result['frames'])
    reference = interpret(baseline(result, blank), blank, result['frames'])
    check(len(reference['preferenceConflicts']['importance']) == len(result['hierarchy']['preferenceConflicts']),
          'reference importance')
    readings = [read_analysis(path, blank, result['frames']) for path in paths]
    check(len({r['analyst'] for r in readings}) == len(readings), 'duplicate analyst')
    profiles = [reference, *readings]
    comparisons = [dict(left=i, right=j, **compare(profiles[i], profiles[j]))
                   for i, j in combinations(range(len(profiles)), 2)]
    anchors = {row['beat']: [v['event'] for v in row['voices']] for row in blank['frames']}
    report = dict(source=source, events=anchors, reference=reference, imported=readings, comparisons=comparisons,
                  status='submitted' if readings else 'pending')
    return blank, report


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('corpus', type=Path)
    cli.add_argument('wheel', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--readings', type=Path, nargs='+', default=[])
    args = cli.parse_args()
    source, result = original(args.corpus, args.wheel)
    blank, report = study(source, result, args.readings)
    args.output.mkdir()
    write_json(args.output / 'template.json', blank)
    write_json(args.output / 'comparison.json', report)
    print(json.dumps(dict(frames=len(blank['frames']), imported=len(report['imported']), status=report['status'],
                          comparisons=len(report['comparisons']), roots=report['reference']['roots'])))
