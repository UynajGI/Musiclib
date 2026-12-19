import os
from pathlib import Path
from tempfile import TemporaryDirectory

from Services.Composer import audit_generator
from examples.composer_rule_matrix import rule_matrix


def checked_matrix(plan, score, harmony):
    root = os.environ.get('COMPOSER_LEAN_ROOT')
    if not root:
        return rule_matrix(plan, score, harmony)
    with TemporaryDirectory() as directory:
        audit = audit_generator(plan, score, harmony, Path(directory) / 'Matrix.lean', Path(root))
    report = rule_matrix(plan, score, harmony, audit=audit)
    if report['audit'] != 'external_report_checked':
        raise AssertionError(report['audit'])
    for row in report['rows'].values():
        for check in row['checks']:
            if check['declaration'] is None:
                continue
            name = 'ComposerProof.' + check['declaration']
            if check['audit'] != report['audit'] or check['axioms'] != audit['axioms'][name]:
                raise AssertionError(name)
    return report
