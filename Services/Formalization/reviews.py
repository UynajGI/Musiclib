"""导出七例独立审阅表，按审阅版本核对意见、撤回及重审项。"""
import argparse
from datetime import date
from itertools import combinations
import json
from pathlib import Path
import sys

import replay
import workflow


def check(ok, message):
    if not ok:
        raise ValueError(message)


def write(path, data):
    with path.open('x', encoding='utf-8') as stream:
        json.dump(data, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write('\n')


def request(name, folder, papers):
    record = replay.entry(name, folder)
    case = workflow.read_case(folder)
    candidate = workflow.load_json(folder / 'candidate.json')
    template = workflow.review_template(case, candidate)
    if papers is not None and (papers / f'{name}.pdf').is_file():
        record['paper'] = replay.paper_fingerprint(papers / f'{name}.pdf')
    record['fingerprints'] = dict(**replay.exported(record), candidate=workflow.digest(candidate))
    binding = dict(name=name, record=record, candidate=candidate, toolchain=case['toolchain'],
                   lakeConfig=case.get('lake_config_sha256'))
    return dict(binding=binding, version=workflow.digest(binding), review=template, independent=None, withdraws=None)


def forms(papers):
    return {name: request(name, replay.directory(name), papers) for name in replay.CASES}


def recheck(previous, current):
    old, now = previous['binding'], current['binding']
    check(workflow.digest(old) == previous['version'], 'modified binding')
    check(old['name'] == now['name'], 'case mismatch')
    check(old['record']['fingerprints'] == dict(**replay.exported(old['record']), candidate=workflow.digest(old['candidate'])),
          'modified fingerprints')
    fields, pages = replay.changes(old['record'], now['record'])
    if now['record']['stale']:
        fields.append('stale')
    if previous['version'] != current['version'] and not fields:
        fields.append('version')
    return dict(fields=fields, pages=pages) if fields or pages else None


def export(directory, current):
    for name, blank in current.items():
        check(recheck(blank, blank) is None, f'{name} needs recheck')
    directory.mkdir()
    for name, blank in current.items():
        write(directory / f'{name}.json', blank)


def validate(form, blank):
    workflow.fields(form, set(blank), 'response')
    check(recheck(form, blank) is None, 'response belongs to a different version')
    check(form['independent'] is True, 'independent review required')
    opinion = workflow.validate_review(form['review'], blank['review'])
    check(opinion['status'] != 'pending', 'empty review')
    check(opinion['reviewer'] == opinion['reviewer'].strip(), 'reviewer whitespace')
    cancellation = form['withdraws']
    if cancellation is not None:
        workflow.fields(cancellation, {'opinion', 'reviewer', 'date', 'rationale'}, 'withdrawal')
        check(cancellation['opinion'] == workflow.digest(opinion), 'withdrawal digest')
        check(cancellation['reviewer'] == opinion['reviewer'], 'withdrawal reviewer')
        workflow.text(cancellation['rationale'], 'withdrawal rationale', 4000)
        workflow.text(cancellation['date'], 'withdrawal date', 32)
        check(date.fromisoformat(cancellation['date']) >= date.fromisoformat(opinion['date']), 'withdrawal date')
    return opinion, cancellation


def decisions(blank, responses):
    opinions, withdrawals = {}, {}
    for form in responses:
        opinion, cancellation = validate(form, blank)
        key = opinion['reviewer']
        if cancellation is None:
            check(key not in opinions, 'duplicate or conflicting review')
            opinions[key] = dict(review=opinion, opinion=workflow.digest(opinion), response=workflow.digest(form))
            continue
        check(key not in withdrawals, 'duplicate withdrawal')
        withdrawals[key] = cancellation
    for person, cancellation in withdrawals.items():
        check(person in opinions and opinions[person]['opinion'] == cancellation['opinion'], 'no matching opinion')
    active = sorted(opinions.keys() - withdrawals.keys())
    pairs = []
    for a, b in combinations(active, 2):
        left, right = [opinions[k]['review']['status'] for k in (a, b)]
        pairs.append(dict(reviewers=[a, b], decisions=[left, right], agree=left == right))
    if not active:
        status = 'withdrawn' if withdrawals else 'pending'
    elif not pairs:
        status = 'single'
    else:
        status = 'agreement' if all(p['agree'] for p in pairs) else 'disagreement'
    return dict(status=status, version=blank['version'], subject=blank['review']['subject_sha256'],
                active=active, opinions=opinions, withdrawals=withdrawals, pairs=pairs)


def collect(directory, current, paths):
    groups = {name: [] for name in current}
    for path in paths:
        form = workflow.load_json(path)
        name = form['binding']['name']
        check(name in groups, 'unknown case')
        groups[name].append(form)
    summary = {}
    for name, blank in current.items():
        original = workflow.load_json(directory / f'{name}.json')
        workflow.fields(original, set(blank), 'export')
        check(original['review'] == dict(blank['review'], subject_sha256=original['binding']['record']['subject'])
              and original['independent'] is None and original['withdraws'] is None, 'modified blank')
        changes = recheck(original, blank)
        if changes:
            for response in groups[name]:
                check(response['version'] == original['version'] and response['binding'] == original['binding'],
                      'cannot mix versions')
            summary[name] = dict(status='recheck', previous=original['version'], current=blank['version'],
                                 changes=changes, excluded=len(groups[name]))
            continue
        summary[name] = decisions(blank, groups[name])
    return summary


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument('--export', type=Path)
    mode.add_argument('--collect', type=Path)
    cli.add_argument('--papers', type=Path)
    cli.add_argument('--output', type=Path)
    cli.add_argument('--responses', type=Path, nargs='+', default=[])
    args = cli.parse_args()
    if args.papers and not args.papers.is_dir():
        cli.error('papers directory missing')
    current = forms(args.papers)
    if args.export:
        if args.output or args.responses:
            cli.error('output and responses require --collect')
        export(args.export, current)
        return 0
    if not args.output:
        cli.error('--collect requires --output')
    report = collect(args.collect, current, args.responses)
    write(args.output, report)
    for name, row in report.items():
        print(name, row['status'], row.get('changes', ''))
    return 2 if any(r['status'] == 'recheck' for r in report.values()) else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f'invalid review input: {exc}')
