import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import pdf_draft
import replay


def document(lines):
    kids = ' '.join(f'{4+2*i} 0 R' for i in range(len(lines)))
    objects = ['<< /Type /Catalog /Pages 2 0 R >>',
               f'<< /Type /Pages /Count {len(lines)} /Kids [{kids}] >>',
               '<< /Type /Font /Subtype /Type1 /BaseFont /Courier >>']
    for i, line in enumerate(lines):
        escaped = line.replace('\\', '\\\\').replace('(', '\\(').replace(')', '\\)')
        stream = f'BT /F1 10 Tf 30 700 Td ({escaped}) Tj ET\n'
        objects.extend(['<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] '
                        '/Resources << /Font << /F1 3 0 R >> >> '
                        f'/Contents {5+2*i} 0 R >>',
                        f'<< /Length {len(stream)} >>\nstream\n{stream}endstream'])
    source = '%PDF-1.4\n'
    offsets = []
    for i, obj in enumerate(objects, 1):
        offsets.append(len(source))
        source += f'{i} 0 obj\n{obj}\nendobj\n'
    start = len(source)
    size = len(objects)+1
    source += f'xref\n0 {size}\n0000000000 65535 f \n'
    source += ''.join(f'{pos:010} 00000 n \n' for pos in offsets)
    source += f'trailer\n<< /Root 1 0 R /Size {size} >>\nstartxref\n{start}\n%%EOF\n'
    return source.encode('ascii')


class DraftTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.pdf = Path(temp.name) / 'paper.pdf'
        self.out = Path(temp.name) / 'review'

    def cli(self):
        return subprocess.run([sys.executable, pdf_draft.__file__, self.pdf, '--out', self.out],
                              capture_output=True, check=False)

    def test_pages_hashes_and_escaping(self):
        raw = document([r'Definition 1. A_B & C 50% \input{x}', 'Introduction',
                        'Theorem 2. A = A', r'Proof. \leanok $x$ #3'])
        self.pdf.write_bytes(raw)
        run = self.cli()
        self.assertEqual(run.returncode, 0, run.stderr)
        meta = json.loads((self.out / 'manifest.json').read_text(encoding='utf-8'))
        tex = (self.out / 'draft.tex').read_bytes()
        self.assertEqual(meta['status'], 'pending')
        self.assertEqual(meta['pdf_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual(meta['draft_sha256'], hashlib.sha256(tex).hexdigest())
        self.assertEqual(len(meta['page_text_sha256']), 4)
        self.assertEqual([r['page'] for r in meta['records']], [1, 3, 4])
        self.assertNotIn(rb'\leanok', tex)
        self.assertNotIn(rb'\input', tex)
        self.assertIn(rb'A\_B \& C 50\%', tex)
        self.assertEqual(self.cli().returncode, 2)
        self.assertEqual((self.out / 'draft.tex').read_bytes(), tex)

    def test_register_pdf_replacement_and_missing_file(self):
        source = self.pdf.with_name('tetrachords.pdf')
        source.write_bytes(document(['Theorem 1', 'Proof A', '']))
        cli = [sys.executable, replay.__file__, 'tetrachords', '--papers', self.pdf.parent]
        def run(mode):
            return subprocess.run([*cli, mode, self.out], capture_output=True, check=False)
        self.assertEqual(run('--register').returncode, 0)
        self.assertEqual(run('--compare').returncode, 0)
        record = json.loads(self.out.read_text(encoding='utf-8'))['tetrachords']
        self.assertIsNone(record['paper']['page_text_sha256']['3'])
        source.write_bytes(document(['Theorem 1', 'Proof B', '']))
        changed = run('--compare')
        self.assertEqual(changed.returncode, 2)
        self.assertIn(b'pages [2]', changed.stdout)
        source.write_bytes(document(['', '']))
        self.assertEqual(replay.paper_fingerprint(source)['page_text_sha256'], {'1': None, '2': None})
        source.unlink()
        self.assertEqual(run('--compare').returncode, 2)

    def test_different_edition_requires_recheck_even_on_first_registration(self):
        source = self.pdf.with_name('swing.pdf')
        source.write_bytes(document(['A different edition']))
        run = subprocess.run([sys.executable, replay.__file__, 'swing', '--papers', self.pdf.parent,
                              '--register', self.out], capture_output=True, check=False)
        self.assertEqual(run.returncode, 2)
        self.assertIn(b'edition', run.stdout)
        record = json.loads(self.out.read_text(encoding='utf-8'))['swing']
        self.assertEqual([p['pdf'] for p in record['reference']['pages']], [3, 7])
        self.assertNotEqual(record['reference']['sha256'], record['paper']['pdf_sha256'])
        self.assertEqual(record['review'], 'pending')

    def test_no_recognized_text(self):
        for raw in (document(['Foreword']), document(['']), b'invalid pdf'):
            self.pdf.write_bytes(raw)
            self.assertEqual(self.cli().returncode, 2)
            self.assertFalse(self.out.exists())

    def test_headings_and_controls(self):
        text = '定义 1 音高\n第二行\n定理 2\n\n无关文字\nProof. A\nB'
        self.assertEqual(list(pdf_draft.blocks(text)), ['定义 1 音高 第二行', '定理 2', 'Proof. A B'])
        self.assertEqual(pdf_draft.tex('^~\x00'), r'\textasciicircum{}\textasciitilde{}')


if __name__ == '__main__':
    unittest.main()
