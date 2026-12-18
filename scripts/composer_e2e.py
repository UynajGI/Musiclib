import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory


def run(folder: Path, command: list[str]) -> None:
    if command[0] == 'python':
        command[0] = sys.executable
    subprocess.run(command, cwd=folder, check=True)


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    text = (root / 'Services/Composer/README.md').read_text(encoding='utf-8')
    shell = re.findall(r'```sh\n(.*?)```', text, re.S)
    snippets = re.findall(r'```python\n(.*?)```', text, re.S)
    installation, commands = shell[0].split("python - <<'PY'\n")
    install, switch = installation.splitlines()
    if switch != 'cd "$(mktemp -d)"':
        raise ValueError('unexpected installation instructions')
    run(root, shlex.split(install))
    program, commands = commands.split('\nPY\n')
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        run(folder, ['python','-I','-c',program])
        for command in commands.splitlines():
            run(folder, shlex.split(command))
        project = json.loads((folder/'work.json').read_bytes())
        imported = json.loads((folder/'imported.json').read_bytes())
        def events(data: dict) -> list:
            return [[(e['pitch'],e['duration']) for e in line]
                    for line in data['versions'][-1]['score']['voices']]
        if events(imported) != events(project):
            raise ValueError('installed CLI changed MusicXML pitches or durations')
        caller = next(s for s in snippets if 'def run(seed)' in s)
        (folder/'piece.py').write_text(caller,encoding='utf-8')
        for command in next(s for s in shell if '--trusted-program' in s).splitlines():
            run(folder, shlex.split(command))
        for snippet in snippets:
            if snippet != caller:
                run(folder, ['python','-I','-c',snippet])
        export, = (s for s in shell if ' performance-midi ' in s)
        run(folder, shlex.split(export))
        if (folder/'performance-cli.mid').read_bytes() != (folder/'performance-sdk.mid').read_bytes():
            raise ValueError('installed CLI and SDK produced different performance MIDI bytes')
        for name in ('band', 'movements'):
            command, = re.findall(rf'`python (examples/composer_{name}\.py \d+ [\w.-]+\.json)`', text)
            script, seed, output = shlex.split(command)
            run(folder, ['python','-I',str(root/script),seed,output])


if __name__ == '__main__':
    main()
