"""Registered two-bar study and its independent training material."""

import hashlib
import random
import sys
from collections import Counter
from itertools import product

from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan, in_scale, scale
from .baselines import composer_candidate
from .benchmark import BenchmarkError, add_composer_rule, audit_candidate, digest, make_task, validate_corpus
from .cli import _read
from .pilot import PROFILE, pentatonic


WESTERN, MODAL, RHYTHMIC = DOMAINS = ('western_tonal', 'modal_traditional', 'rhythmic_traditional')
KINDS = ('constrained_generation', 'continuation', 'local_edit')
SEEDS = (17, 41, 103)
COUNTS = {'train': 24, 'dev': 36, 'test': 18}


def _text_hash(path):
    normalized = path.read_text(encoding='utf-8').encode('utf-8')
    return hashlib.sha256(normalized).hexdigest()


def _runtime():
    services = PROFILE.parent.parent
    sources = {}
    for package in ('Benchmark', 'Composer', 'IO'):
        for path in sorted((services / package).glob('*.py')):
            if not path.name.startswith('test_'):
                sources[path.relative_to(services).as_posix()] = _text_hash(path)
    return {'python': sys.version.split()[0], 'implementation': sys.implementation.name,
            'source_sha256': sources, 'requirements_sha256': _text_hash(PROFILE.with_name('requirements.txt'))}


def registration():
    base = _read(PROFILE)
    return {'schema': 'musiclib.benchmark.study', 'version': 2, 'profile_id': 'symbolic-study-v2',
            'runtime': _runtime(),
            'counts': COUNTS, 'domains': list(DOMAINS), 'task_types': list(KINDS),
            'seeds': list(SEEDS), 'submission_seed': SEEDS[0], 'random_filter_limit': 4,
            'feedback': 'one_train_sample_per_task_add_distinct_new_passing_voices',
            'selection_rule': 'total_dev_successes_tie_initial',
            'primary_comparison': 'seed_mean_paired_difference_by_task',
            'rules_hash': digest(_read(PROFILE.with_name('rules.json'))),
            **{key: base[key] for key in ('decoding', 'budgets', 'interval', 'hidden_test', 'primary_metric')}}


TRAIN = {
    WESTERN: [
        [60, 62, 64, 65, 67, 65, 64, 62], [64, 65, 64, 62, 60, 59, 60, 62],
        [67, 69, 71, 72, 71, 69, 67, 65], [62, 60, 59, 57, 55, 57, 59, 60],
        [69, 67, 65, 67, 69, 71, 72, 74], [60, 59, 60, 60, 62, 64, 62, 60],
        [65, 64, 62, 64, 65, 67, 69, 67], [72, 71, 69, 71, 69, 67, 65, 64]],
    MODAL: [
        [60, 64, 67, 69, 67, 64, 62, 60], [67, 69, 72, 74, 72, 69, 67, 64],
        [64, 62, 60, 57, 60, 64, 67, 64], [57, 60, 62, 64, 62, 60, 57, 55],
        [69, 72, 76, 74, 69, 67, 69, 72], [62, 64, 67, 62, 60, 62, 64, 67],
        [72, 69, 64, 67, 69, 67, 64, 62], [60, 67, 64, 69, 64, 62, 60, 57]],
    RHYTHMIC: [
        [55, 62, 59, 55, 57, 62, 60, 55], [60, 60, 67, 65, 60, 62, 67, 60],
        [65, 69, 65, 72, 69, 67, 64, 65], [67, 62, 71, 67, 69, 62, 67, 71],
        [59, 60, 64, 60, 59, 55, 59, 62], [62, 69, 65, 62, 64, 69, 67, 65],
        [69, 64, 69, 72, 71, 69, 76, 72], [64, 67, 71, 64, 62, 59, 60, 64]]}

DEV = {
    WESTERN: [[59, 60, 62, 64, 62, 64, 65, 67], [67, 65, 64, 65, 64, 62, 60, 59],
              [62, 64, 65, 67, 69, 67, 65, 64], [71, 72, 71, 69, 67, 69, 71, 72]],
    MODAL: [[60, 62, 64, 62, 60, 60, 62, 64], [69, 67, 69, 69, 67, 69, 67, 67],
            [62, 60, 62, 62, 64, 62, 60, 62], [76, 74, 72, 74, 76, 74, 74, 72]],
    RHYTHMIC: [[55, 57, 59, 57, 59, 60, 62, 60], [64, 65, 67, 67, 65, 64, 62, 64],
               [69, 71, 72, 71, 69, 67, 69, 67], [62, 62, 60, 59, 60, 62, 64, 65]]}


def _score(notes, durations):
    return build_score([[{'pitch': note, 'duration': [length, 1]}
                         for note, length in zip(notes, durations, strict=True)]])


def _task(split, domain, index, name, kind, notes, bars):
    train = split == 'train'
    group = f'study-v2/{split}/{domain}/{index}'
    margin = 0 if train else 1 + index
    bounds = (min(notes) - margin, max(notes) + margin)
    plan = Plan(key='C major', meter=(sum(bars[0]), 4), sections=[('A', len(bars))],
                parts={'lead': bounds}).harmony(['I']).rhythm('lead', bars)
    rules = ['range']
    if domain == WESTERN:
        plan = plan.require(in_scale('lead'))
    if domain == MODAL:
        plan = pentatonic(plan)
        rules.append('pentatonic')
    if domain == WESTERN or not train:
        plan = add_composer_rule(plan, 'steps', 'melodic', 'lead', allowed=[-2, -1, 0, 1, 2])
        rules.append('steps')
    durations = [d for row in bars for d in row]
    parent, window, locks = None, None, []
    if kind == 'continuation':
        parent = _score(notes[:4], durations[:4])
    if kind == 'local_edit':
        parent = _score(notes[:3] + [bounds[1] + 1, bounds[0] - 1] + notes[5:], durations)
        window = {'start': sum(durations[:3]), 'end': sum(durations[:5])}
        locks = [event['id'] for i, event in enumerate(parent['voices'][0]) if i not in (3, 4)]
    target = _score(notes, durations) if train else None
    task = make_task(name, kind, plan, source_group=group, split=split, domain=domain, rules=rules,
                     input_score=parent, locked_event_ids=locks, writable_window=window, target=target,
                     seed=index, harmony=['I'] * len(bars), training_allowed=train,
                     source_uri='urn:musiclib:' + group.replace('/', ':'))
    task['input']['durations'] = [[d, 1] for d in durations]
    task['rights']['content_sha256'] = digest(target or task['input'])
    return task


def public_tasks():
    tasks = []
    for domain, melodies in TRAIN.items():
        for i, notes in enumerate(melodies):
            durations = [1] * 8
            if domain == RHYTHMIC:
                durations[i] = 2
            tasks.append(_task('train', domain, i, f'train-{domain}-{i}', KINDS[0], notes, [durations]))
    patterns = [[2, 2, 1, 1], [1, 2, 2, 1], [2, 1, 1, 2], [1, 2, 1, 2]]
    for d, (domain, melodies) in enumerate(DEV.items()):
        for i, notes in enumerate(melodies):
            bars = [patterns[i], patterns[(i + d + 1) % len(patterns)]]
            tasks.extend(_task('dev', domain, i, f'dev-{domain}-{i}-{kind}', kind, notes, bars) for kind in KINDS)
    return tasks


def hidden_tasks(bank_seed, ids):
    rng = random.Random(bank_seed)
    names = iter(ids)
    tasks = []
    collections = {WESTERN: scale('C major'), MODAL: (0, 2, 4, 7, 9), RHYTHMIC: range(12)}
    for domain in DOMAINS:
        pitches = [n for n in range(55, 77) if n % 12 in collections[domain]]
        for i in range(2):
            notes = [rng.choice([n for n in pitches if 60 + 7*i <= n <= 64 + 7*i])]
            for _ in range(7):
                notes.append(rng.choice([n for n in pitches if 0 < abs(n - notes[-1]) <= 2]))
            first = rng.sample([2, 1, i + 1], 3) + [3]
            second = [3] + rng.sample([2, 1, i + 1], 3)
            tasks.extend(_task('test', domain, i, next(names), kind, notes, [first, second]) for kind in KINDS)
    return tasks


def preflight(tasks, split):
    assigned = [task for task in tasks if task['split'] == split]
    if len(assigned) != COUNTS[split]:
        raise BenchmarkError('study denominator changed')
    if split != 'train':
        counts = Counter((t['domain'], t['task_type']) for t in assigned)
        if counts != {cell: len(assigned) // 9 for cell in product(DOMAINS, KINDS)}:
            raise BenchmarkError('incomplete study strata')
    validate_corpus(tasks)
    for task in assigned:
        witness = composer_candidate(task)
        if not audit_candidate(dict(task, split='dev', target=None), witness).reward:
            raise BenchmarkError('infeasible study task')
