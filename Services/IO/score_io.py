"""将 Lean 乐谱导出为 MusicXML、MIDI 或 LilyPond，也可读回各格式支持的子集。"""

import argparse
import json
import subprocess
from pathlib import Path
from xml.etree.ElementTree import ParseError

if __package__:
    from . import lilypond, midi, musicxml
else:
    import lilypond, midi, musicxml

ROOT = Path(__file__).resolve().parents[2]
FORMATS = {'musicxml': musicxml, 'lilypond': lilypond, 'midi': midi}


def lean_score(command, data=None):
    result = subprocess.run(
        ['lake', 'env', 'lean', '--error=hasSorry', '--run', 'Services/IO/Main.lean', command],
        cwd=ROOT, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if result.returncode:
        detail = (result.stderr + result.stdout).decode('utf-8', errors='replace').strip()
        raise ValueError(detail or 'Lean ScoreData validation failed')
    return json.loads(result.stdout)


def as_json(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + '\n').encode('utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    example = commands.add_parser('example', help='从 Lean 写出两拍的双声部示例（C♯4、D♭4）')
    example.add_argument('output', type=Path, help='要写入的 ScoreData JSON 文件')
    for name, help_text in [('export', '让 Lean 检查 ScoreData，再写出指定谱面文件'),
                            ('import', '读回 MusicXML 或 LilyPond 为 ScoreData，或从 MIDI 读出键号与起止 tick')]:
        cmd = commands.add_parser(name, help=help_text)
        cmd.add_argument('format', choices=FORMATS, help='读取或写出的谱面格式')
        cmd.add_argument('input', type=Path, help='已有的输入文件')
        cmd.add_argument('output', type=Path, help='本次转换写入的文件')
    args = parser.parse_args()
    try:
        if args.command == 'example':
            output = as_json(lean_score('example'))
        elif args.command == 'export':
            score = lean_score('normalize', args.input.read_bytes())
            output = FORMATS[args.format].write(score)
        else:
            decoded = FORMATS[args.format].read(args.input.read_bytes())
            if args.format != 'midi':
                decoded = lean_score('normalize', as_json(decoded))
            output = as_json(decoded)
        args.output.write_bytes(output)
    except (ValueError, OSError, EOFError, ParseError) as error:
        parser.exit(1, f'score_io: {error}\n')


if __name__ == '__main__':
    main()
