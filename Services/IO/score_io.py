"""File conversion at the Core.Score boundary. Run with --help for usage."""

import argparse
import json
import subprocess
from pathlib import Path
from xml.etree.ElementTree import ParseError

import lilypond
import midi
import musicxml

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
    example = commands.add_parser('example', help='encode the two-voice Lean Score fixture')
    example.add_argument('output', type=Path)
    for name, help_text in [('export', 'write a format from validated ScoreData'),
                            ('import', 'read a supported format into ScoreData, or MIDI sounding notes')]:
        cmd = commands.add_parser(name, help=help_text)
        cmd.add_argument('format', choices=FORMATS)
        cmd.add_argument('input', type=Path)
        cmd.add_argument('output', type=Path)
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
