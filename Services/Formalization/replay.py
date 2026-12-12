"""重放论文候选，分别报告内核判定和人工审阅状态。"""

import argparse
import json
from pathlib import Path
import subprocess
import sys

import workflow
import pdf_draft

CASES = ("tetrachords", "sethares", "gis", "higgs", "comma", "swing", "shannon")


SCOPE = {
    'tetrachords': ('图 1 的两组音级', 'iv(k)=4 (k=0), 2 (k=6), 1 (其他)', 'directed_tetrachords'),
    'sethares': ('同频纯音，合法频带', 'f(p)=f(q) ⇒ roughness(p,q)=0', 'roughness_unison'),
    'gis': ('集合和群，右作用', 'GIS 存在 ↔ 单传递作用存在', 'gis_iff_simply_transitive'),
    'higgs': ('守音答题，逐音上行纯五度', '字母级距 4，半音差 7', 'real_exact'),
    'comma': ('十二次纯五度与七个八度', '(3/2)^12 / 2^7 = 531441/524288 > 1', 'PaperClaim'),
    'swing': ('时值比固定 2∶1，一拍内', '1/2 ↦ 2/3', 'triplet_offbeat'),
    'shannon': ('有限非空字母表，概率和为一', '0 ≤ H(p) ≤ log₂ n = H(uniform)',
                'entropy_nonneg_and_bounded, uniform_value'),
}


REFERENCES = {
    'comma': dict(edition='Springer 出版版',
                  sha256='0618a3c8b8b4519a687f90c9e470e5cf274e748a2a8bfeb1eb7deb2945739f32',
                  pages=[dict(pdf=2, printed=26, locator='式 (3)'), dict(pdf=5, printed=29)]),
    'swing': dict(edition='Communications Physics 出版版',
                  sha256='248a479c203ba602083960b54d5c97f8882463d27b1c5e03a51be3703fee9113',
                  pages=[dict(pdf=3, locator='图 1 及讨论'), dict(pdf=7, locator='式 (2)')]),
    'shannon': dict(edition='Harvard 所藏订正重印本',
                    sha256='6e4e3411984f3edf99dbfe8b941cb5e8a321379ff0cae6ae5c1f592ad8882ca8',
                    pages=[dict(pdf=11, locator='§6 图 7 后第 1、2 条')])}


def paper_fingerprint(path):
    data = path.read_bytes()
    pages = pdf_draft.page_texts(data)
    return dict(pdf_sha256=pdf_draft.digest(data), page_text_sha256={
        str(i): pdf_draft.digest(s.encode('utf-8')) if s.strip() else None
        for i, s in enumerate(pages, 1)})


def scope_digest(record):
    return workflow.digest({k: record[k] for k in ('hypothesis', 'formula', 'related', 'declaration')})


def changes(old, current):
    prior = old.get('fingerprints', {})
    fields = sorted(k for k in set(prior) | set(current['fingerprints'])
                    if prior.get(k) != current['fingerprints'].get(k))
    if old and 'scope' not in fields and scope_digest(old) != prior.get('scope'):
        fields.append('scope')
    if old and 'reference' not in fields and workflow.digest(old.get('reference')) != prior.get('reference'):
        fields.append('reference')
    if current.get('reference') and 'paper' in current:
        if current['paper']['pdf_sha256'] != current['reference']['sha256']:
            fields.append('edition')
    before = old.get('paper', {}).get('page_text_sha256', {})
    after = current.get('paper', {}).get('page_text_sha256', {})
    pages = [int(k) for k in set(before) | set(after)
             if k not in before or k not in after or before[k] != after[k]]
    return fields, sorted(pages)


def entry(name, folder):
    case = workflow.read_case(folder)
    candidate = workflow.load_json(folder / 'candidate.json')
    review = workflow.load_json(folder / 'review.json')
    source = case['source']
    assumption, formula, related = SCOPE[name]
    record = dict(source=source, hypothesis=assumption, formula=formula,
                  quantifiers=candidate['quantifiers'], scope=candidate['translation_notes'],
                  target=case['target'], declaration=f'{name}/Target.lean#PaperClaim', related=related,
                  subject=workflow.review_template(case, candidate)['subject_sha256'],
                  review=review['status'])
    record['fingerprints'] = {k: workflow.digest(v) for k, v in {
        'source': {k: v for k, v in source.items() if k != 'claim'}, 'claim': source['claim'],
        'target': case['target'], 'candidate': candidate, 'subject': record['subject']}.items()}
    record['fingerprints']['scope'] = scope_digest(record)
    record['reference'] = REFERENCES.get(name)
    record['fingerprints']['reference'] = workflow.digest(record['reference'])
    record['stale'] = (review['subject_sha256'] != record['subject'] or
                       candidate['case_sha256'] != workflow.digest(case))
    if record['stale']:
        record['review'] = 'stale'
    else:
        workflow.read_candidate(folder / 'candidate.json', case)
        workflow.review_status(folder / 'review.json', workflow.review_template(case, candidate))
    return record


def directory(name):
    return Path(__file__).resolve().parent / 'examples' / name


def replay(name):
    folder = directory(name)
    case = workflow.read_case(folder)
    candidate, steps = workflow.read_candidate(folder / "candidate.json", case)
    review = workflow.review_status(folder / "review.json", workflow.review_template(case, candidate))
    result = workflow.check_lean(case, steps)
    print(name, "kernel", result["status"], "semantic_review", review["status"],
          "axioms", result.get("axioms"), flush=True)
    if result["status"] == "verified":
        return 0
    for diagnostic in result["diagnostics"]:
        print(name, diagnostic, file=sys.stderr)
    if result.get("forbidden"):
        print(name, "forbidden", result["forbidden"], file=sys.stderr)
    return 1


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cases", nargs="*", help=", ".join(CASES))
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--register', type=Path)
    mode.add_argument('--compare', type=Path)
    cli.add_argument('--papers', type=Path)
    opts = cli.parse_args()
    names = opts.cases or CASES
    if not set(names) <= set(CASES):
        cli.error("unknown case")
    if opts.papers and not (opts.register or opts.compare):
        cli.error('--papers requires --register or --compare')
    if opts.register or opts.compare:
        try:
            records = {name: entry(name, directory(name)) for name in names}
            if opts.papers:
                for name, record in records.items():
                    record['paper'] = paper_fingerprint(opts.papers / f'{name}.pdf')
                    record['fingerprints']['paper'] = workflow.digest(record['paper'])
            if opts.register:
                with opts.register.open('x', encoding='utf-8') as out:
                    json.dump(records, out, ensure_ascii=False, indent=2)
                    out.write('\n')
            prior = workflow.load_json(opts.compare) if opts.compare else records
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
            cli.error(str(exc))
        status = 0
        for name, current in records.items():
            changed, pages = changes(prior.get(name, {}), current)
            if current['stale'] or changed or pages:
                print(name, 'recheck', changed, 'pages', pages, 'stale', current['stale'])
                status = 2
            else:
                print(name, 'subject', current['subject'], 'semantic_review', current['review'])
        return status
    status = 0
    for name in names:
        try:
            status = max(status, replay(name))
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            print(name, exc, file=sys.stderr)
            status = 2
    return status


if __name__ == "__main__":
    sys.exit(main())
