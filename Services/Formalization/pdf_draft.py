"""从 PDF 文本层提取带页码和摘要的定义、命题与证明待审草稿。"""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


HEADING = re.compile(r'^\s*(Definition|Theorem|Proposition|Lemma|Corollary|Proof)\b'
                     r'|^\s*(定义|定理|命题|引理|推论|证明)', re.I)
ESCAPES = {'\\': r'\textbackslash{}', '~': r'\textasciitilde{}', '^': r'\textasciicircum{}',
           '<': r'\textless{}', '>': r'\textgreater{}', **{c: '\\' + c for c in '{}$&#_%'}}


def tex(text):
    return ''.join(ESCAPES.get(c, c) for c in text if c.isprintable() or c == ' ')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def page_texts(data):
    run = subprocess.run(['pdftotext', '-enc', 'UTF-8', '-layout', '-', '-'], input=data,
                         capture_output=True, timeout=90, check=True)
    texts = run.stdout.decode('utf-8').split('\f')
    if texts and not texts[-1].strip():
        texts.pop()
    return texts


def pages(data):
    texts = page_texts(data)
    if not any(page.strip() for page in texts):
        raise ValueError('PDF 缺少可提取文本')
    return texts


def blocks(text):
    current = []
    for line in text.splitlines() + ['']:
        if not line.strip() or HEADING.match(line):
            if current:
                yield ' '.join(current)
                current = []
        if current or HEADING.match(line):
            current.append(line.strip())


def draft(pdf, out):
    data = pdf.read_bytes()
    texts = pages(data)
    source = digest(data)
    records = []
    hashes = []
    lines = [r'\section*{论文摘录待审草稿}', '文件 SHA-256 ' + source, '']
    for page, text in enumerate(texts, 1):
        hashes.append(digest(text.encode('utf-8')))
        for paragraph in blocks(text):
            marker = HEADING.match(paragraph).group().strip()
            excerpt = paragraph[:320]
            records.append(dict(page=page, kind=marker, excerpt=excerpt, truncated=len(paragraph) > 320,
                                paragraph_sha256=digest(paragraph.encode('utf-8'))))
            lines.extend([r'\paragraph{第 ' + str(page) + ' 页，' + tex(marker) + '，待审}',
                          tex(excerpt) + ('〔节选〕' if len(paragraph) > 320 else ''), ''])
    if not records:
        raise ValueError('未发现定义、定理、命题、引理、推论或证明的段首标记')
    body = '\n'.join(lines).encode('utf-8')
    meta = dict(status='pending', source=pdf.name, pdf_sha256=source, pages=len(texts),
                page_text_sha256=hashes, draft_sha256=digest(body), records=records)
    out.mkdir(parents=True, exist_ok=False)
    (out / 'draft.tex').write_bytes(body)
    (out / 'manifest.json').write_text(json.dumps(meta, ensure_ascii=False, indent=2) + '\n',
                                       encoding='utf-8')
    return meta


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pdf', type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    try:
        result = draft(args.pdf, args.out)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    print(f"{result['pages']} 页，{len(result['records'])} 段待审")
