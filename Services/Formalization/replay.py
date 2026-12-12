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
    'tetrachords': dict(edition='Journal of Mathematics and Music 5(2), 2011',
                        url='https://doi.org/10.1080/17459737.2011.608819', sha256=None,
                        pages=[dict(printed=83, locator='§1 有向音程计数'),
                               dict(printed=84, locator='图 1 及两集合共有的十二项向量')],
                        sciverse=dict(doc_id='a071d4efdb6ab5333b1fc34bdbb909eb86db41cee4da2537cb069fb672646aac',
                                      page_no=3, captionOffset=5418, textOffset=6240),
                        comparison='固定两组音级，十二项计数相同。库内另核对移调与倒影轨道。'),
    'sethares': dict(edition='Wisconsin 馆藏本',
                     url='https://minds.wisconsin.edu/bitstream/1793/9496/1/file_1.pdf',
                     sha256='e087826a9daa9baedca01e89848e24c43500ecb9ae9ff50f360a0cbc1759a5cb',
                     pages=[dict(pdf=1, printed=1218, locator='纯音同度时不协和度为零'),
                            dict(pdf=2, printed=1219, locator='图 1')],
                     comparison='核对同频纯音。复合音的其余分音配对和局部极小需另外的条件。'),
    'gis': dict(edition='arXiv:1204.5531v2 作者版 2013-02-15',
                url='https://arxiv.org/pdf/1204.5531v2',
                sha256='e8e70aa0226ac76236bad6c4ae221af908d08e140ca0498c0e928ae87ff6cc4c',
                pages=[dict(pdf=5, printed=5, locator='页末引入 int : S × S → IVLS'),
                       dict(pdf=6, printed=6, locator='(i) 目标 t 唯一，(ii) int(s,t)int(t,u)=int(s,u)')],
                comparison='原文随后用左作用，给定 s、t 有唯一 g 使 gs=t。库内右作用转左作用时取相反群。'),
    'higgs': dict(edition='Routledge 扫描版，OpenAlex W2060753091',
                  url='https://zenodo.org/records/1631005/files/article.pdf',
                  sha256='c2bfc12543706d62163c271c70fc55a027be74119d9ff70df74686888f14e157',
                  pages=[dict(pdf=6, printed=48, locator='图 1–3，图 2 为守调答题'),
                         dict(pdf=7, printed=49, locator='图 4 后的答题说明')],
                  correction='source.json 的 p. 48 有误。按印刷第 49 页图 4 后的答题段重审。',
                  comparison='原文 usually its 5th above or 4th below。守音答题精确移调，库内只取上五度。'),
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
    fields = ('hypothesis', 'formula', 'related', 'declaration', 'quantifiers', 'scope')
    return workflow.digest({k: record.get(k) for k in fields})


def exported(record):
    source = record.get('source', {})
    fingerprints = {k: workflow.digest(record.get(k)) for k in ('target', 'subject', 'reference')}
    fingerprints['claim'] = workflow.digest(source.get('claim'))
    fingerprints['source'] = workflow.digest({k: v for k, v in source.items() if k != 'claim'})
    fingerprints['scope'] = scope_digest(record)
    if 'paper' in record:
        fingerprints['paper'] = workflow.digest(record['paper'])
    return fingerprints


def changes(old, current):
    prior = old.get('fingerprints', {})
    checked = exported(old) if old else {}
    keys = set(prior) | set(current['fingerprints']) | set(checked)
    fields = sorted(k for k in keys if prior.get(k) != current['fingerprints'].get(k)
                    or (k != 'candidate' and checked.get(k) != prior.get(k)))
    reference = current['reference']['sha256']
    if reference and 'paper' in current and current['paper']['pdf_sha256'] != reference:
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
    record['reference'] = REFERENCES[name]
    record['fingerprints'] = exported(record)
    record['fingerprints']['candidate'] = workflow.digest(candidate)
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
