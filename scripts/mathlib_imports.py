"""为 lake exe cache get 列出仓库内 Lean 源码直接导入的 Mathlib 模块。"""

from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(Mathlib(?:\.\w+)+)\s*(?:--.*)?$')


def imports():
    paths = subprocess.check_output(['git', 'ls-files', '-z', '*.lean'], cwd=ROOT).decode().split('\0')
    for name in paths:
        if not name:
            continue
        for line in (ROOT / name).read_text(encoding='utf-8-sig').splitlines():
            if match := IMPORT.fullmatch(line):
                yield match[1]


if __name__ == '__main__':
    modules = sorted(set(imports()))
    if not modules:
        raise SystemExit('no Mathlib imports found')
    print(*modules, sep='\n')
