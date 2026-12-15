import argparse
import json
from pathlib import Path
import runpy
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from Services.Composer import composer


def run(family, material, options, stage, control):
    if options['backend_name'] not in ('rule', 'constraint', 'probability'):
        raise ValueError('only offline backends can be rerun')
    if stage not in ('initial', 'orchestra', 'revised') or (stage == 'orchestra' and family != 'long-form'):
        raise ValueError('unknown program stage')
    project = composer.generate(family, material=material, **options)
    if family == 'long-form' and stage != 'initial':
        composer.arrange(project, 'orchestra')
    if stage == 'revised':
        if family == 'quartet-32':
            composer.rewrite_middle(project)
        else:
            composer.revise(project, control)
    return project


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('inputs', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--trusted-program')
    args = parser.parse_args()
    entry = runpy.run_path(args.trusted_program)['run'] if args.trusted_program else run
    composer.write_project(entry(**json.loads(args.inputs.read_bytes())), args.output)
