import argparse
import json
from pathlib import Path

if __package__:
    from . import composer
else:
    import composer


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
    args = parser.parse_args()
    composer.write_project(run(**json.loads(args.inputs.read_bytes())), args.output)
