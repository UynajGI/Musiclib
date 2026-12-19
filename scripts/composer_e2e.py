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
        quartet, = (s for s in shell if ' continue_piece ' in s)
        for command in quartet.splitlines():
            run(folder, shlex.split(command))
        theme = json.loads((folder/'theme.json').read_bytes())['voices'][0]
        continued = json.loads((folder/'continued.json').read_bytes())
        revised = json.loads((folder/'revised.json').read_bytes())
        before = continued['versions'][-1]['score']['voices']
        after = revised['versions'][-1]['score']['voices']
        if before[0][:len(theme)] != theme or [len(line) for line in before] != [128]*4:
            raise ValueError('quartet continuation changed theme or produced an incomplete score')
        if revised['versions'][:-1] != continued['versions'] or before == after:
            raise ValueError('quartet revision changed parent history or preserved the entire score')
        if any(a[:32]+a[96:] != b[:32]+b[96:] for a,b in zip(before, after, strict=True)):
            raise ValueError('quartet revision changed events outside bars 9–24')
        proof = folder/'quartet-proof'/'ComposerProof.lean'
        if not proof.is_file() or not proof.stat().st_size:
            raise ValueError('quartet replay did not rebuild the Lean certificate')
        export, = (s for s in shell if ' performance-midi ' in s)
        run(folder, shlex.split(export))
        if (folder/'performance-cli.mid').read_bytes() != (folder/'performance-sdk.mid').read_bytes():
            raise ValueError('installed CLI and SDK produced different performance MIDI bytes')
        for name in ('band', 'movements', 'orchestral', 'media', 'jazz', 'completion', 'modes', 'counterpoint'):
            command, = re.findall(rf'`python (examples/composer_{name}\.py \d+ [\w.-]+)`', text)
            script, seed, output = shlex.split(command)
            run(folder, ['python','-I',str(root/script),seed,output])
            if name == 'orchestral':
                check_orchestral(folder/output)
        route, = (s for s in shell if ' path-midi ' in s)
        run(folder, shlex.split(route))
        run(folder, ['python', '-I', '-c', '''
from pathlib import Path
from Services.Composer import current, performance_midi, read_project
version = current(read_project('media.json'))
payload, report = performance_midi(version, follow_path=True)
if payload != Path('game.mid').read_bytes() or len(report['path_cues']) != 4:
    raise ValueError('installed path MIDI differs from SDK or lacks repeated cues')
'''])


def check_orchestral(folder: Path) -> None:
    from xml.etree import ElementTree
    for stage, count in [('quartet', 4), ('chamber', 8), ('orchestra', 16)]:
        project = json.loads((folder/f'{stage}.json').read_bytes())
        version = project['versions'][-1]
        parts = version['spec']['generator']['plan']['names']
        score = ElementTree.parse(folder/f'{stage}.musicxml')
        if len(parts) != count or len(version['score']['voices']) != count or len(score.findall('part')) != count:
            raise ValueError(f'unexpected ensemble size for {stage}')
        if stage == 'orchestra':
            for part in parts:
                if len(ElementTree.parse(folder/f'{part}.musicxml').findall('part')) != 1:
                    raise ValueError(f'invalid individual score for {part}')


if __name__ == '__main__':
    main()
