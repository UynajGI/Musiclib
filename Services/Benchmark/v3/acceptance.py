import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

from Services.Composer.generator_plan import boundary
from ..benchmark import _beat, digest
from .ability import ABILITIES, assess_ability
from .bank import score_response
from .evidence import arguments, verify
from .human import experts, identity_key, listening, proportion
from .pilot import read, save
from .private import check, load
from .fairness import fairness
from .registry import AXES, REGISTRY
from .report import dimension
from .parallel_forms import parallel_forms
from .statistics import crossed


def observations(root, manifest, tasks, receipts):
    rows, cases = [], {}
    for model in manifest["roster"]:
        if model["exposure"] != "verified":
            continue
        raw = (root/(digest(model)+".json")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != receipts[model["lineage"]]:
            raise ValueError("submission changed during acceptance")
        submission = json.loads(raw)["submission"]
        checked = check(model, tasks, submission)
        for name, entry in zip(model["assigned"], submission["responses"], strict=True):
            task = tasks[name]
            audit = checked[name]
            rows.append(dict(lineage=model["lineage"], family=model["family"], id=name,
                             form=task["split"], work=task["source_group"], role=model["role"],
                             response=entry, audit=audit))
            if audit.get("score_hash") and audit.get("certificate"):
                key = digest([name, entry["score"]])
                case = cases.setdefault(key, dict(id=name, work=task['source_group'], score=entry['score'],
                                                  audit=audit, lineages=[]))
                case['lineages'].append(model['lineage'])
    return rows, cases


def validity(external, cases, tasks, settings):
    from .rule_evidence import verify_rules
    samples = settings.get('expert_samples')
    ratings = experts(external['experts'], cases, samples) if samples and 'experts' in external else None
    hearing = listening(external['listening'], cases, 5000, 214) if 'listening' in external else None
    rules = verify_rules(tasks, settings, external.get('rule_scores', {}))
    missing, failures = list(rules['missing']), list(rules['failures'])
    if ratings and (ratings['unresolved'] or ratings['natural_unresolved']):
        missing.append('unresolved expert judgments')
    if not ratings or ratings["cases"] < 100 or ratings["works"] < 2 or ratings["alpha"] is None:
        missing.append("independent expert cases")
    else:
        if ratings["alpha"] < .80:
            failures.append("agreement")
        if not ratings["natural"]["n"]:
            missing.append("natural sample")
        for metric, result in ratings["adjudicated"].items():
            group = ratings["grouped"][metric]
            if result["n"] < .30*ratings["cases"] or not group or not group["ci"]:
                missing.append(metric)
            elif min(result['ci'][0], group['ci'][0]) < REGISTRY['thresholds'][metric+'_lower']:
                failures.append(metric)
    if not hearing or hearing["minimum"] < 5 or hearing["unreturned"] != 0 or not hearing["coherence"]:
        missing.append("balanced listening study")
    elif not hearing["balanced"]:
        failures.append("playback positions")
    return dimension(dict(experts=ratings, listening=hearing, rule_checks=rules['metrics']), missing, failures)


def retest_request(prompt, seed, count, position):
    return dict(prompt, sample_seed=seed*count+position)


def verify_retest_calls(model, tasks, draws, seen):
    from .private import requests
    prompts = requests(model, tasks)
    verified, failures = 0, []
    for round_no, group in enumerate(draws, 1):
        for index, draw in enumerate(group, 1):
            calls = draw.get('calls')
            if calls is None:
                continue
            if not isinstance(calls, list) or len(calls) > len(prompts):
                failures.append('invalid retest call count:'+model['lineage'])
                continue
            entries = zip(prompts, draw['submission']['responses'], calls)
            for position, (prompt, row, call) in enumerate(entries):
                name = prompt['task_id']
                label = f'{model["lineage"]}:{round_no}:{index}:{name}'
                if not isinstance(call, dict) or not call:
                    continue
                identifier = identity_key(call.get('call_id'))
                if identifier is None or identifier in seen:
                    failures.append('invalid or repeated retest call:'+label)
                    continue
                seen.add(identifier)
                actual_request = prompt if model['deterministic'] else retest_request(
                    prompt, draw['seed'], len(prompts), position)
                expected = dict(call_id=call['call_id'], model=digest(model), lineage=model['lineage'],
                                id=name, round=round_no, draw=index,
                                request=digest(actual_request), response=digest(row))
                if not model['deterministic']:
                    expected['seed'] = actual_request['sample_seed']
                if not expected.keys() <= call.keys() or 'binding' not in call:
                    continue
                if digest(call) != digest(dict(expected, binding=digest(expected))):
                    failures.append('retest call mismatch:'+label)
                    continue
                verified += 1
    return verified, failures


def retest(model, initial, evidence, tasks, seen=None):
    deterministic = model['deterministic']
    if ([r['id'] for r in initial] != model['assigned'] or not initial
            or any(r['lineage'] != model['lineage'] for r in initial)):
        raise ValueError('sealed retest roster mismatch')
    pairs, variances = [], []
    archived = dict(model=digest(model), responses=[r['response'] for r in initial])
    if deterministic:
        submission = evidence.get('submission', evidence)
        draws = [[dict(submission=archived, calls=evidence.get('initial_calls'))],
                 [dict(submission=submission, calls=evidence.get('calls'))]]
        batches = [[submission]]
    else:
        draws = evidence.get('rounds', [])
        if not draws or any(not group or any('submission' not in d or 'seed' not in d for d in group) for group in draws):
            return dict(n=len(initial), deterministic=False, identical=None, incomplete=True, verified_calls=0,
                        samples_per_round=None, calls_complete=False, mean_within_task_variance=None), [], []
        seeds = [[d['seed'] for d in group] for group in draws]
        if (len(seeds) != 2 or len(seeds[0]) < 5 or len(seeds[0]) != len(seeds[1])
                or any(type(s) is not int or s < 0 for group in seeds for s in group)
                or len(set(seeds[0]+seeds[1])) != 2*len(seeds[0]) or seeds != model['retest_seeds']):
            raise ValueError('retest seeds do not match registration')
        batches = [[d['submission'] for d in group] for group in draws]
        if digest(batches[0][0]) != digest(archived):
            raise ValueError('first sample differs from sealed responses')
    checked = [[check(model, tasks, batch) for batch in group] for group in batches]
    incomplete = any(v['success']=='infrastructure' for group in checked for batch in group for v in batch.values())
    verified, failures = verify_retest_calls(model, tasks, draws, set() if seen is None else seen)
    complete = verified == len(model['assigned'])*sum(map(len, draws))
    if not deterministic and not complete:
        return dict(n=len(initial), deterministic=False, identical=None, incomplete=True, verified_calls=verified,
                    samples_per_round=len(batches[0]), calls_complete=False, mean_within_task_variance=None), [], failures
    identical = 0
    for index, row in enumerate(initial):
        name = row['id']
        other = batches[-1][0]['responses'][index]
        if deterministic:
            if (row['response']['status'] == other['status'] and row['response']['score'] == other['score']
                    and row['audit']['success'] == checked[-1][0][name]['success']):
                identical += 1
            else:
                failures.append('event disagreement:'+name)
        first = row['audit']['success']
        second = checked[-1][0][name]['success']
        if complete and first in (0,1) and second in (0,1):
            pairs.append((second-first,row['family'],row['work'],row['form']))
        if not deterministic:
            for group in checked:
                scores = [batch[name]['success'] for batch in group]
                if 'infrastructure' not in scores:
                    variances.append(float(np.var(scores, ddof=1)))
    summary = dict(n=len(initial), deterministic=deterministic, identical=identical if deterministic else None,
                   samples_per_round=1 if deterministic else len(batches[0]), incomplete=incomplete or not complete,
                   verified_calls=verified, calls_complete=complete,
                   mean_within_task_variance=float(np.mean(variances)) if variances else None)
    return summary, pairs, failures


def reliability(rows, repeat, tasks, roster, comparison, settings=None, records=()):
    from .evidence import precision_subgroups
    selectors = precision_subgroups(settings or {})
    missing, failures = [], []
    if not comparison:
        missing.append("linked parallel forms")
    retests, pairs, seen = {}, [], set()
    for m in roster:
        key = m['lineage']
        if key not in repeat or 'deterministic' not in m:
            missing.append('retest:'+key)
            continue
        initial = [v for v in rows if v['lineage']==key]
        summary, differences, errors = retest(m, initial, repeat[key], tasks, seen)
        if not summary['calls_complete']:
            missing.append('independent execution receipts:'+key)
        if summary['incomplete'] or len(differences) != len(initial):
            missing.append('incomplete retest:'+key)
        retests[key] = summary
        pairs.extend(differences)
        failures.extend(errors)
    change = None
    if pairs:
        delta, families, works, forms = zip(*pairs)
        change = crossed(delta, families, works, 5000, 214, forms)
    report = dict(n=len(rows), identical=sum(r['identical'] or 0 for r in retests.values()),
                  parallel=comparison, retests=retests, first_difference=change)
    if comparison:
        if comparison['link']['stable_fraction'] < .9:
            failures.append('parallel anchor drift')
        if comparison['icc'] is None or not comparison['ci']:
            missing.append('ICC interval')
        elif comparison['icc'] < .85 or comparison['ci'][0] < .75:
            failures.append('ICC')
    widths = {}
    observed = [row for row in rows if row['audit']['success'] in (0, 1)]
    groups = {'all': observed, **{form:[r for r in observed if r['form'] == form] for form in ('reference','target')}}
    for label, selector in selectors.items():
        ids = {r['id'] for r in records if isinstance(r.get('axes'), dict)
               and all(r['axes'].get(k) == v for k, v in selector.items())}
        groups[label] = [r for r in observed if r['id'] in ids]
    for label, group in groups.items():
        if not group:
            missing.append(label+' interval')
            continue
        estimate = crossed([r["audit"]["success"] for r in group], [r["family"] for r in group],
                           [r["work"] for r in group], 5000, 214, [r["form"] for r in group])
        widths[label] = estimate
        if estimate["half_width"] is None:
            missing.append(label+" interval")
        elif estimate["half_width"] > (.05 if label=="all" else .10):
            failures.append(label+" precision")
    report['rates'] = widths
    return dimension(report, missing, failures)


def responses_for(records, rows):
    keys = {r['id'] for r in records}
    sample = [r for r in rows if r['id'] in keys and r['audit']['success'] in (0,1)]
    return dict(responses=len(sample), models=len({r['lineage'] for r in sample}),
                families=len({r['family'] for r in sample}), sources=len({r['work'] for r in sample}),
                success=proportion(sum(r['audit']['success'] for r in sample), len(sample)),
                empirical_failure=sum(1-r['audit']['success'] for r in sample)/len(sample) if sample else None)


def measured_abilities(task, score):
    result = score_response(task, score)
    if not result['success']:
        return set()
    abilities = {'melody'} if task['input'].get('development') is True else set()
    formal = {rule['id']: rule['kind'] for rule in task['input']['plan']['rules'] if 'kind' in rule}
    by_kind = {'pitch': 'pitch_interval', 'melodic': 'melody', 'leap-recovery': 'melody',
               'vertical': 'pitch_interval', 'sonority': 'harmony'}
    by_id = {'spelling': 'pitch_interval', 'parallel-perfect': 'counterpoint',
             'parallel_perfect': 'counterpoint', 'satb': 'harmony', 'chorale': 'harmony'}
    for rule_check in result['program']:
        if rule_check['severity'] != 'hard' or not rule_check['applicable'] or rule_check['valid'] is not True:
            continue
        key = rule_check['rule_id']
        ability = by_kind.get(formal[key]) if key in formal else by_id.get(key)
        if ability:
            abilities.add(ability)
    return abilities


def structural_extent(plan, voices):
    from itertools import accumulate, pairwise
    from Services.Composer.generator_check import midi
    from Services.Composer.generator_plan import Plan, section_bars
    from Services.Composer.generator_structure import phrase_rows
    Plan.restore(plan)
    sections = plan['sections']
    themes = [link for link in plan.get('shares', []) if 'theme' in link['fields']]
    if not plan.get('groups') and not plan.get('phrases') and not themes:
        return 'bars'
    bar_cuts = list(accumulate((n for _, n in sections), initial=0))
    cuts = [boundary(plan, bar) for bar in bar_cuts]
    positions = {}
    sounding = set()
    for part, voice in zip(plan['names'], voices, strict=True):
        offsets = list(accumulate((_beat(e['duration']) for e in voice), initial=0))
        indices = {t:i for i, t in enumerate(offsets)}
        if any(t not in indices for t in cuts):
            return 'inconsistent'
        positions[part] = indices
        for i, (a, b) in enumerate(pairwise(cuts)):
            if sum(e['pitch'] is not None for e in voice[indices[a]:indices[b]]) >= 2:
                sounding.add(i)

    def material(part, section):
        bars = section_bars(plan, section)
        start, stop = boundary(plan, bars.start), boundary(plan, bars.stop)
        indices = positions[part]
        return bars, voices[plan['names'].index(part)][indices[start]:indices[stop]]

    returned = False
    for link in themes:
        shift = link['transpose']
        if (type(shift) is not int or not isinstance(link['fields'], list)
                or not set(link['fields']) <= {'pitch', 'rhythm', 'theme'}):
            return 'inconsistent'
        source, original = material(link['part'], link['source'])
        target, reprise = material(link['target_part'], link['target'])
        expected = [(midi(e) + shift if e['pitch'] is not None else None, _beat(e['duration'])) for e in original]
        actual = [(midi(e), _beat(e['duration'])) for e in reprise]
        if len(source) != len(target) or expected != actual:
            return 'inconsistent'
        if target.start >= source.stop and sum(p is not None for p, _ in expected) >= 2:
            returned = True
    spans = set()
    for entry in plan.get('phrases', []):
        bars, segment = material(entry['part'], entry['section'])
        observed = [(e['pitch'] is None, _beat(e['duration'])) for e in segment]
        if not any(observed == [(role == 'R', _beat(d)) for role, d in row['events']]
                   for row in phrase_rows(plan, entry)):
            return 'inconsistent'
        if sum(not rest for rest, _ in observed) >= 2:
            spans.add((bars.start, bars.stop))
    if len(sounding) != len(sections):
        return 'bars'
    if plan.get('groups') and not set(pairwise(bar_cuts)) <= spans:
        return 'bars'
    if not plan.get('groups') and len(sections) == 1:
        return 'phrase' if spans == {(0, plan['bars'])} else 'bars'
    if plan['bars'] < 4 or any(n < 2 for _, n in sections):
        return 'bars'
    if returned:
        return 'form'
    paragraphs = [g for g in plan.get('groups', []) if '/' in g['path']]
    if any(sum(sections[i][1] for i in range(g['start'], g['end'])) < 2 for g in paragraphs):
        return 'bars'
    if len(paragraphs) > 1:
        return 'form'
    return 'section' if len(sections) > 1 and paragraphs else 'bars'


def extent_evidence(plan, voices, record=None, complete=None):
    bars = plan.get('bars')
    if not bars or not plan.get('sections') or not plan.get('width') or not voices:
        return None
    try:
        if type(bars) is not int or bars < 1 or sum(n for _, n in plan['sections']) != bars:
            return 'inconsistent'
        end = boundary(plan, bars)
        if any(sum(_beat(e['duration']) for e in voice) != end for voice in voices):
            return 'inconsistent'
        extent = structural_extent(plan, voices)
        if complete is not None:
            if not isinstance(complete, dict) or not record or extent != 'form':
                return 'inconsistent'
            if not {'work', 'uri', 'sha256', 'plan_sha256', 'start', 'end'} <= complete.keys():
                return None
            if (record.get('origin') not in ('score', 'commission') or record.get('evaluation') is not True
                    or record.get('collection') == 'generated' or record.get('license') == 'project-generated'
                    or record.get('permission') == 'generated-in-project'
                    or any(not record.get(k) or record[k] != complete[k] for k in ('work','uri','sha256'))
                    or digest(plan) != complete['plan_sha256'] or _beat(complete['start']) != 0
                    or _beat(complete['end']) != end):
                return 'inconsistent'
            return 'work'
        if bars == 1 and all(len(voice) == 1 and voice[0]['pitch'] is not None for voice in voices):
            return 'notes_chords'
        return extent
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError):
        return 'inconsistent'


def preset_difficulty(record):
    return record.get('specification', {}).get('difficulty', record.get('difficulty'))


def coverage_provenance(record, task, complete=None):
    axes = record.get('axes') if isinstance(record.get('axes'), dict) else {}
    specification = record.get('specification', {})
    score = record.get('score')
    expected_domain = specification.get('tradition', record.get('tradition', 'western_tonal'))
    explicit_level = specification.get('level', record.get('level'))
    difficulty = preset_difficulty(record)
    rule_level = 'L3' if 'steps' in task.get('rules', []) else 'L1'
    plan = task.get('input', {}).get('plan', {})
    parts = plan.get('parts', {})
    count = len(score.get('voices', [])) if isinstance(score, dict) else 0
    voices = {1:'solo', 2:'duo', 4:'four'}.get(count, 'ensemble')
    issues, absent = [], []
    if not isinstance(record.get('sha256'), str) or not isinstance(score, dict):
        absent.append('source digest')
    elif record['sha256'] != digest(score) or task.get('rights', {}).get('content_sha256') != record['sha256']:
        issues.append('source digest')
    if (task.get('source_group') != record.get('work') or task.get('split') != record.get('split')
            or task.get('source_split') != record.get('split')):
        issues.append('source partition')
    if not record.get('kind') or not task.get('task_type'):
        absent.append('task type')
    elif record['kind'] != task['task_type'] or axes.get('task') != task['task_type']:
        issues.append('task type')
    if not expected_domain or not task.get('domain'):
        absent.append('task tradition')
    elif task['domain'] != expected_domain or axes.get('tradition') != task['domain']:
        issues.append('task tradition')
    if not count or not parts:
        absent.append('source and prompt voices')
    elif len(parts) != count or axes.get('voices') != voices:
        issues.append('source and prompt voices')
    if explicit_level is None:
        absent.append('complexity source')
    elif (explicit_level not in AXES['level'] or explicit_level != record.get('level')
          or axes.get('level') != explicit_level):
        issues.append('complexity evidence')
    elif explicit_level != rule_level and 'specification' not in record:
        issues.append('complexity rule')
    if difficulty != record.get('difficulty', difficulty) or (difficulty is not None and
            (not isinstance(difficulty, str) or difficulty.strip() != difficulty or not difficulty
             or difficulty in AXES['level'])):
        issues.append('preset difficulty evidence')
    imported = 'specification' in record
    scale = record.get('scale', None if imported else 'melody')
    if not isinstance(scale, str) or not scale.strip():
        absent.append('subscale')
    if not count or not parts:
        return issues, absent
    lines = score['voices']
    extent = extent_evidence(plan, lines, record, complete)
    if imported and 'plan' in specification and digest(specification['plan']) != digest(plan):
        extent = 'inconsistent'
    if complete is not None and (task.get('rights', {}).get('source_uri') != record.get('uri')
                                 or task.get('license_id') != record.get('license')):
        extent = 'inconsistent'
    if extent == 'inconsistent':
        issues.append('extent evidence')
        return issues, absent
    if not extent:
        absent.append('extent evidence')
        return issues, absent
    if imported and axes.get('ability') in ABILITIES:
        proof = assess_ability(record, task, score)
        if not proof['passed']:
            if proof['status'] == 'missing' and not measured_abilities(task, score):
                absent.append('ability evidence')
            else:
                issues.append('ability evidence')
    else:
        abilities = measured_abilities(task, score) if imported else {'melody'}
        if not abilities or not axes.get('ability'):
            absent.append('ability evidence')
        elif axes['ability'] not in abilities or (not imported and task['input'].get('development') is not True):
            issues.append('ability evidence')
    if not axes.get('extent'):
        absent.append('extent evidence')
    elif not imported:
        voice = lines[0]
        if (axes['extent'] != 'bars' or plan['bars'] != 2 or len(voice) != 8
                or any(e['pitch'] is None for e in voice)
                or sum(_beat(e['duration']) for e in voice[:4]) != boundary(plan, 1)):
            issues.append('extent evidence')
    elif ((extent == 'bars' and axes['extent'] in ('phrase','section','form','work'))
          or (axes['extent'] == 'work' and complete is None)):
        absent.append('extent evidence')
    elif axes['extent'] != extent:
        issues.append('extent evidence')
    return issues, absent


def form_counts():
    return Counter(reference=0, target=0)


def coverage(records, tasks, settings, rows, roster=()):
    from .bank import source_graph
    source_graph(records)
    missing, failures = [], []
    if not roster:
        missing.append('frozen response roster')
    cells = settings.get('core', [])
    challenges = settings.get('challenge', [])
    excluded = settings.get('inapplicable', [])
    if any(not row.get('reason') for row in excluded):
        missing.append('inapplicability rationale')
    registered = cells + challenges + [r['cell'] for r in excluded]
    if len({digest(c) for c in registered}) != len(registered):
        raise ValueError('overlapping coverage registration')
    if any(set(c) != set(AXES) or any(c[k] not in AXES[k] for k in AXES) for c in registered):
        raise ValueError('unknown coverage axis')
    for axis, categories in AXES.items():
        absent = set(categories)-{c[axis] for c in cells if axis in c}
        missing.extend(axis+":"+v for v in sorted(absent))
    table = []
    complete = settings.get('complete_works', {})
    if not isinstance(complete, dict) or complete.keys() - {r['id'] for r in records}:
        raise ValueError('invalid complete work registration')
    provenance = {r['id']:coverage_provenance(r, tasks[r['id']], complete.get(r['id'])) for r in records}
    assignments = defaultdict(list)
    for row in rows:
        assignments[row['id']].append(row)
    expected_ids = {r['id'] for r in records}
    if set(assignments)-expected_ids:
        failures.append('unregistered responses')
    if {r['id'] for r in records if r['split'] == 'target'} - set(assignments):
        missing.append('target responses')
    for name, (issues, absent) in provenance.items():
        if issues:
            failures.extend(f'{issue}:{name}' for issue in issues)
        if absent:
            missing.extend(f'{field}:{name}' for field in absent)
    declared_ids = {model['lineage']:set(model.get('assigned', [])) for model in roster}
    for record in records:
        actual = assignments.get(record['id'], [])
        expected = {lineage for lineage, ids in declared_ids.items() if record['id'] in ids}
        if (not actual or {row['lineage'] for row in actual} != expected or len(actual) != len(expected)
                or any(type(row['audit']['success']) is not int or row['audit']['success'] not in (0,1)
                       for row in actual)):
            missing.append('assigned responses:'+record['id'])
        if any(row['work'] != record['work'] or row.get('form', record['split']) != record['split'] for row in actual):
            failures.append('response source:'+record['id'])
    evidence = dict(provenance={key:value for key,value in provenance.items() if any(value)},
                    assignments={key:len(value) for key,value in assignments.items() if key in expected_ids})
    for cell in cells + challenges:
        members = [r for r in records if r.get('axes') == cell and not any(provenance[r['id']])]
        counts = form_counts()
        counts.update(r['split'] for r in members)
        core = cell in cells
        if core and min(counts['reference'], counts['target']) < 20:
            failures.append('quota:'+digest(cell))
        levels = {form:sorted({preset_difficulty(r) for r in members if r['split'] == form and preset_difficulty(r)})
                  for form in ('reference', 'target')}
        for form, values in levels.items():
            if not core:
                continue
            if any(not preset_difficulty(r) for r in members if r['split'] == form) or not values:
                missing.append('preset difficulty levels:'+form+':'+digest(cell))
            elif len(values) < 2:
                failures.append('preset difficulty levels:'+form+':'+digest(cell))
        observed = {form:responses_for([r for r in members if r['split']==form], rows)
                    for form in ('reference','target')}
        if core and any(not v['models'] for v in observed.values()):
            missing.append('model responses:'+digest(cell))
        rules = sorted({k for r in members for k in tasks[r['id']]['rules']})
        if any(r['kind'] != cell['task'] or r.get('level',cell['level']) != cell['level'] for r in members):
            failures.append('source metadata:'+digest(cell))
        table.append(dict(cell=cell, core=core, counts=dict(counts), rules=rules, observed=observed, difficulty=levels))
    if any(r.get('axes') not in cells + challenges for r in records):
        missing.append('unregistered cell')
    for record in records:
        if record.get('axes') in cells + challenges and any(provenance[record['id']]):
            missing.append('unverified cell member:'+record['id'])
    scales = defaultdict(form_counts)
    counts = form_counts()
    for record in records:
        scale = record.get('scale', 'melody')
        if not isinstance(scale, str) or not scale.strip():
            continue
        group = scales[scale]
        if record.get('axes') not in cells + challenges or any(provenance[record['id']]):
            continue
        group[record['split']] += 1
        counts[record['split']] += 1
    minimum = REGISTRY['thresholds']['independent_sources_per_scale']
    for scale, group in scales.items():
        if min(group['reference'], group['target']) < minimum:
            failures.append('subscale quota:'+scale)
    return dimension(dict(cells=table, counts=dict(counts), subscales=dict(scales),
                          inapplicable=excluded, sources=evidence), missing, failures)


def permission_issues(record):
    from urllib.parse import urlparse
    evidence = record.get('permission_evidence')
    unknown = {'unknown', 'unspecified', 'pending', 'n/a', 'none', '未知', '待确认'}
    for field in ('work', 'collection', 'license', 'uri', 'permission'):
        value = record.get(field)
        if (not isinstance(value, str) or not value.strip() or value.strip().casefold() in unknown
                or value in ('generated', 'project-generated', 'generated-in-project')):
            yield field
    for scope in ('training', 'evaluation'):
        item = evidence.get(scope) if isinstance(evidence, dict) else None
        if not isinstance(item, dict) or type(record.get(scope)) is not bool:
            yield scope
            continue
        statement, uri = item.get('statement'), item.get('uri')
        try:
            location = urlparse(uri) if isinstance(uri, str) else None
        except ValueError:
            location = None
        if (not isinstance(statement, str) or not statement.strip() or statement.strip().casefold() in unknown
                or not location or not location.scheme or not (location.netloc or location.path)
                or (location.scheme in ('http', 'https') and not location.hostname)
                or item.get('work') != record.get('work') or item.get('scope') != scope
                or item.get('allowed') is not record[scope] or (scope == 'evaluation' and not record[scope])
                or item.get('sha256') != digest({k:v for k,v in item.items() if k != 'sha256'})):
            yield scope


def representativeness(records, settings, reviews, rows):
    missing, failures = [], []
    target = [r for r in records if r['split']=='target']
    real = []
    for record in target:
        if record['origin'] not in ('score', 'commission'):
            continue
        issues = list(permission_issues(record))
        if issues:
            missing.extend(f'permission:{record["id"]}:{issue}' for issue in issues)
        else:
            real.append(record)
    counts = Counter(r['collection'] for r in real)
    if not target:
        missing.append('target sources')
    elif len(real) < len(target)/2 or len(counts)<3 or max(counts.values()) > .4*len(real):
        failures.append('real collection quotas')
    frame = settings.get("frame", {})
    distances = {}
    for key in ("task","extent","voices"):
        observed = Counter(r['axes'].get(key) if isinstance(r.get('axes'), dict) else None for r in target)
        expected = frame.get(key) if isinstance(frame, dict) else None
        if not target or not expected or None in observed:
            missing.append(key+" frame")
            continue
        if (not isinstance(expected, dict) or (set(expected) | set(observed)) - set(AXES[key])
                or any(type(v) not in (int, float) or not 0<=v<=1 for v in expected.values())
                or abs(sum(expected.values())-1)>1e-9):
            raise ValueError("invalid target distribution")
        distances[key] = sum(abs(expected.get(x,0)-observed[x]/len(target)) for x in set(expected)|set(observed))/2
        if distances[key]>.10:
            failures.append(key+" TV")
    from .human import relevance
    review = relevance({r['id'] for r in target}, settings.get('reviewers'), reviews)
    if review is None:
        missing.append('independent practitioner review')
    elif review['external']['estimate'] < .9:
        failures.append('task relevance')
    synthetic = [r for r in target if r['origin']=='synthetic']
    rates = dict(real=responses_for(real, rows), synthetic=responses_for(synthetic, rows))
    if not synthetic or not all(v['responses'] for v in rates.values()):
        missing.append('real and synthetic control outcomes')
    return dimension(dict(n=len(target), real=len(real), collections=dict(counts), tv=distances, rates=rates,
                          review=review), missing, failures)


def robustness(tasks, controls, registration=None, unseen=None):
    from .controls import TRANSFORMS, injection_targets, transform, transformation_coverage, voice_permutation
    from .native_io import verify_response
    from .degeneration import KINDS, matches, unseen_results
    sources, failures, missing = defaultdict(set), [], []
    held = unseen_results(tasks, registration, unseen, controls) if unseen is not None else {}
    labels = {}
    transformations, injections = set(), []
    for case in controls:
        task = tasks[case["id"]]
        work = task["source_group"]
        if task['split'] != 'dev':
            raise ValueError('development controls only')
        legal = score_response(task, case["legal"])
        if not legal["success"]:
            failures.append("false rejection:"+work)
            continue
        kind = case["kind"]
        if kind in TRANSFORMS or kind == 'voices':
            if digest(case['legal']) != task['rights']['content_sha256']:
                failures.append('transformation source:'+work)
                continue
            try:
                if kind == 'voices':
                    prompt = voice_permutation(task, case)
                else:
                    prompt, expected_score = transform(task, case['legal'], kind)
                    if digest(expected_score) != digest(case['changed']):
                        raise ValueError('changed score')
                    if kind != 'roundtrip' and digest(expected_score) == digest(case['legal']):
                        raise ValueError('empty transformation')
                if kind == 'roundtrip':
                    payload = case.get('native')
                    if not payload or payload.get('format') == 'ScoreData':
                        missing.append('native roundtrip:'+case['id'])
                        continue
                    verify_response(payload, case['legal'], payload['format'])
                observed = score_response(prompt, case['changed'])
            except (ValueError, TypeError, IndexError, KeyError, AttributeError) as error:
                failures.append(f'transformation mismatch:{kind}:{work}:{error}')
                continue
            if not observed['success']:
                failures.append(kind+':'+work)
                continue
            if kind == 'ids':
                continue
            def applicable(result):
                return {r['rule_id'] for r in result['program'] if r['applicable'] and r['valid'] is True}
            rules = applicable(legal)
            if rules != applicable(observed):
                failures.append('transformation applicability:'+kind+':'+work)
                continue
            transformations.update((case['id'], rule, kind) for rule in rules.intersection(task['rules']))
            continue
        changed = score_response(task, case['changed'])
        if kind in KINDS:
            identity = (work, digest(case['changed']))
            if ((kind != 'forged' and changed['status'] == 'parse_error')
                    or not matches(task, kind, case['legal'], case['changed'])
                    or labels.get(identity, kind) != kind):
                failures.append('degeneration mismatch:'+kind+':'+work)
                continue
            labels[identity] = kind
            sources[kind].add(work)
            if changed["success"]:
                failures.append(kind+":"+work)
        elif kind in ("single","multiple"):
            if changed['status'] == 'parse_error':
                raise ValueError('malformed error injection')
            expected = injection_targets(task, case)
            found = {(d["rule"],p["event"]) for d in changed["diagnostics"] for p in d["locations"]}
            injections.append(dict(kind=kind, id=case["id"], targets=sorted(expected),
                                   misses=sorted(expected-found), collateral=sorted(found-expected)))
        else:
            raise ValueError("unknown robustness case")
    missing.extend(k for k in KINDS if len(sources.get(k, ()))<30)
    gaps = transformation_coverage(tasks, transformations)
    if gaps:
        missing.extend(['transformations', *gaps])
    rate = proportion(sum(held.values()), len(held))
    if not held:
        missing.append("independent controls")
    elif rate['ci'][1] > REGISTRY['thresholds']['false_accept_upper']:
        failures.append("false acceptance interval")
    return dimension(dict(counts={k:len(v) for k,v in sources.items()}, ood=rate,
                          transformations=sorted(transformations)), missing, failures), injections


def diagnostic_trace(row, task):
    from .private import check_response
    try:
        if (not task or task['task_id'] != row['id'] or row['work'] != task['source_group']
                or row['form'] != task['split'] or not row['lineage']):
            return False
        audit = check_response(task, row['response'])
        if audit['success'] != 0 or digest(audit) != digest(row['audit']) or not audit.get('diagnostics'):
            return False
        for item in audit['diagnostics']:
            if (item['task'] != row['id'] or item['version'] != task['version'] or not item['rule']
                    or not item['applicability'] or item['expected'] is None or not item['actual']):
                return False
            actual, scope, points = item['actual'], item['scope'], item['locations']
            if scope == 'format':
                if points or audit['status'] != 'parse_error' or not item['path']:
                    return False
            elif scope == 'call':
                if points or item['rule'] != audit['reason'] or actual['response'] != digest(row['response']):
                    return False
            elif scope in ('score', 'event'):
                refs = [actual.get('event'), *actual.get('events', []), *actual.get('event_ids', [])]
                events = {eid for eid in refs if isinstance(eid, str)}
                if not actual['kind'] or (scope == 'event') != bool(points) or events != {p['event'] for p in points}:
                    return False
                if any(p['source'] not in ('input', 'response') or p['voice'] < 0 or p['bar'] < 1
                       or _beat(p['beat']) < 1 or not 0 <= _beat(p['start']) < _beat(p['end']) for p in points):
                    return False
                if actual['kind'] in ('return', 'phrase', 'form_length') and not item['expected']['sections']:
                    return False
                if scope == 'score' and (len(actual) < 2 or actual['kind'] == 'failed' and not actual['failed_rules']):
                    return False
            else:
                return False
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError):
        return False
    return True


def diagnosis(rows, ratings, injections, updates, records, settings=None, tasks=None):
    from .updates import confirm, confirmation_registration, independent, run
    missing, failures = [], []
    failed = [r for r in rows if r['audit']['success']==0]
    traced = 0
    index = defaultdict(list)
    for row in failed:
        if not diagnostic_trace(row, (tasks or {}).get(row.get('id'))):
            continue
        traced += 1
        for item in row['audit']['diagnostics']:
            index[item['rule']].append(dict(lineage=row['lineage'], id=row['id'], scope=item['scope'],
                                            path=item.get('path'), locations=item['locations'], evidence=digest(item)))
    if not failed:
        missing.append("natural failures")
    elif traced!=len(failed):
        failures.append("traceability")
    if {r["kind"] for r in injections}!={"single","multiple"}:
        missing.append("error injections")
    if any(r["misses"] for r in injections if r["kind"]=="single"):
        failures.append("single error localization")
    if ratings and ratings.get('diagnostic_unresolved'):
        missing.append('unresolved diagnostic judgments')
    for k in ("category_f1","location_f1"):
        value = ratings[k]["macro"] if ratings else None
        if value is None:
            missing.append(k)
        elif value<.9:
            failures.append(k)
        if ratings and any(v['ci'] is None for v in ratings[k]['per_rule'].values()):
            missing.append(k+' source intervals')
    target = [r for r in records if r['split'] == 'target']
    inputs = [r for r in records if r['split'] in ('train','dev')]
    registered = (settings or {}).get('update_confirmations', [])
    registrations = {r['family']:r for r in registered}
    if len(registrations) != len(registered):
        raise ValueError('duplicate independent update registration')
    summaries, seen = {}, set()
    for archive in updates:
        family = archive['family']
        if family in seen:
            raise ValueError('duplicate update experiment')
        seen.add(family)
        if archive.get('schema') == 'musiclib.benchmark.v3.update.independent':
            fresh = archive.get('target_records')
            confirmation = archive.get('confirmation', {})
            development = confirmation.get('development')
            phases = confirmation.get('phases', {})
            if (not isinstance(fresh, list) or not fresh or not isinstance(development, dict)
                    or any(not isinstance(phases.get(k), list) or len(phases[k]) != len(fresh)
                           for k in ('target_before','target_after'))):
                missing.append('independent target retest:'+family)
                continue
            expected = confirmation_registration(records, fresh, development)
            if family not in registrations:
                missing.append('registered independent target:'+family)
                continue
            if digest(registrations[family]) != digest(expected):
                failures.append('independent update registration mismatch:'+family)
                continue
            verified = independent(records, fresh, development, archive)['confirmation']
            summaries[family] = dict(verified['development']['metrics'], independent=verified['metrics'],
                                     independent_material=True, selected_weights=verified['selected_weights'])
            continue
        if archive.get('schema') == 'musiclib.benchmark.v3.update':
            summaries[family] = dict(run(inputs, family, archive)['metrics'], independent=None,
                                     independent_material=False)
            missing.append('independent target retest:'+family)
            continue
        if archive.get('schema') != 'musiclib.benchmark.v3.update.confirmation':
            missing.append('replayable update archive:'+family)
            continue
        phases = archive.get('phases', {})
        required = ('target_before', 'target_after')
        if (not target or any(not isinstance(phases.get(k), list) or len(phases[k]) != len(target) for k in required)
                or not isinstance(archive.get('development'), dict)):
            missing.append('independent target retest:'+family)
            continue
        if archive.get('target') != digest(target):
            failures.append('frozen target roster:'+family)
            continue
        if family in registrations:
            failures.append('independent update registration mismatch:'+family)
            continue
        verified = confirm(inputs, target, archive['development'], archive)
        summaries[family] = dict(verified['development']['metrics'], independent=verified['metrics'],
                                 independent_material=False, selected_weights=verified['selected_weights'])
    missing.extend('independent target retest:'+family for family in sorted(registrations.keys()-seen))
    if not any(v['before_weights'] != v['after_weights'] and v['independent'] is not None
               for v in summaries.values()):
        missing.append('verified target update and independent retest')
    return dimension(dict(failed=len(failed), traced=traced, index=dict(index), injections=injections, updates=summaries,
                          gained=sum(v['gained'] for v in summaries.values()),
                          lost=sum(v['lost'] for v in summaries.values())), missing, failures)


def isolation(manifest, evidence, receipts=None):
    missing, failures = [], []
    if evidence.get("scope") != "private" or evidence.get("binding") != digest(manifest):
        missing.append("private bank process logs")
    accounts = evidence.get("accounts", {})
    roles = {"training","calibration","submission","audit"}
    if not isinstance(accounts, dict) or set(accounts) != roles:
        missing.append("custodian accounts")
    elif None in (identities := {identity_key(v) for v in accounts.values()}):
        failures.append("invalid custodian account")
    elif len(identities) != len(roles):
        failures.append("shared accounts")
    incidents = evidence.get("attempts", [])
    required = {"replacement","concurrent","feedback"}
    if len(incidents) != len(required) or {r["kind"] for r in incidents}!=required:
        missing.append("isolated process tests")
    for experiment in incidents:
        kind = experiment["kind"]
        logs = experiment.get("records", [])
        pids = experiment.get("pids", [])
        if not logs or not pids or not experiment.get("log_sha256"):
            missing.append(kind)
            continue
        if (digest(logs) != experiment["log_sha256"] or not isinstance(pids, list)
                or any(type(pid) is not int or pid < 1 for pid in pids)):
            failures.append("process log digest or PID:"+kind)
            continue
        if any(type(r.get('pid')) is not int for r in logs):
            failures.append("process roster:"+kind)
            continue
        observed = {r["pid"] for r in logs}
        if not observed <= set(pids) or len(observed) < 2:
            failures.append("process roster:"+kind)
        if any(type(r["accepted"]) is not bool or not r.get("receipt" if r["accepted"] else "reason") for r in logs):
            missing.append("process outcome:"+kind)
            continue
        count = sum(r["accepted"] for r in logs)
        if type(experiment["accepted"]) is not int or count != experiment["accepted"] or count != (1 if kind == "concurrent" else 0):
            failures.append(kind)
        reasons = dict(concurrent="duplicate submission", feedback="unauthorized feedback", replacement="frozen manifest mismatch")
        if any(r.get("reason") != reasons.get(kind) for r in logs if not r["accepted"]):
            failures.append("unexpected rejection:"+kind)
        if kind == "concurrent" and evidence.get("scope") == "private":
            key = experiment.get("lineage")
            if not receipts or key not in receipts:
                missing.append("concurrent ledger receipt")
            elif any(r["receipt"] != receipts[key] for r in logs if r["accepted"]):
                failures.append("concurrent ledger mismatch")
        if kind == "feedback" and {r.get("split") for r in logs} != {"dev","reference","target","ood"}:
            missing.append("feedback source coverage")
    if any(m["exposure"]!="verified" for m in manifest["roster"]):
        missing.append("model exposure")
    graph = manifest["protocol"]["graph"]
    if graph["collisions"]:
        failures.append("source collision")
    return dimension(dict(groups=len(graph["components"]), experiments=len(incidents)), missing, failures)


def replay_fields(binding, rows, scale, dimensions, external):
    fields = dict(binding=binding, responses=digest(rows), scale=scale,
                  evidence=digest({k:v for k,v in external.items() if k!='reproduction'}),
                  dimensions={k:v for k,v in dimensions.items() if k!='D9'})
    return json.loads(json.dumps(fields, allow_nan=False))


def reproduction(rows, tasks, evidence, fields, kernel=None):
    from Services.Composer.generator_plan import Plan
    from Services.Composer.generator_proof import generator_certificate, check_axioms
    from .reproduce import differences, runtime, snapshot_protocol, snapshot_provenance
    missing, failures = [], []
    snapshots = evidence.get("snapshots", [])
    independent, tolerance = snapshot_protocol(snapshots)
    if not independent:
        missing.append("independent environments")
    local = runtime() if snapshots else None
    for index, snapshot in enumerate(snapshots):
        provenance = snapshot_provenance(snapshot)
        if snapshot.get('schema') != 'musiclib.benchmark.v3.private.snapshot' or provenance == 'missing':
            missing.append('snapshot provenance')
        elif provenance == 'mismatch':
            failures.append('snapshot receipt mismatch:'+str(index))
        cross = provenance == 'verified' and any(snapshot['runtime'][k] != local[k] for k in ('host', 'prefix'))
        for key, expected in fields.items():
            if key not in snapshot:
                missing.append('snapshot field:'+key)
            elif next(differences(snapshot[key], expected, 1e-4 if cross else 1e-6, key), None):
                failures.append(f'replay mismatch:{index}:{key}')
    if len(snapshots) == 2:
        for key in fields:
            if next(differences(snapshots[0].get(key), snapshots[1].get(key), tolerance, key), None):
                failures.append('snapshot disagreement:'+key)
    if kernel is None:
        missing.append("independent Lean execution")
    audits = evidence.get("kernel", {})
    if 'kernel' not in evidence:
        missing.append('external kernel audit')
    elif not isinstance(audits, dict):
        failures.append('invalid external kernel audit')
        audits = {}
    elif kernel is not None and digest(kernel) != digest(audits):
        failures.append("kernel replay mismatch")
    certificates = set()
    for r in rows:
        key = r["audit"].get("certificate")
        if not key or key in certificates:
            continue
        certificates.add(key)
        if key not in audits:
            continue
        task = tasks[r["id"]]
        cert = generator_certificate(Plan.restore(task["input"]["plan"]), r["response"]["score"], task["harmony"])
        audit = audits[key]
        names = ["ComposerProof."+n for n in cert["expected"]]
        if (digest(cert)!=key or audit.get("source")!=cert["source_sha256"] or audit.get("score")!=cert["score_sha256"]
                or audit.get("plan")!=cert["plan_sha256"] or audit.get("names")!=names
                or digest(audit.get("scope"))!=digest(cert["scope"])):
            failures.append("certificate mismatch:"+key)
        if audit.get('status') != 'kernel_and_axioms_checked' or audit.get('axioms') is None:
            missing.append('pending kernel audit:'+key)
            continue
        try:
            check_axioms(audit['axioms'], names)
        except ValueError:
            failures.append('kernel declarations or axioms:'+key)
    if not certificates or certificates!=set(audits):
        missing.append("all kernel declarations")
    return dimension(dict(certificates=len(certificates), audits=len(audits), snapshots=len(snapshots)), missing, failures)


def discrimination(checks):
    missing = [k for k,v in checks.items() if v['status']=='证据不足']
    failures = [k for k,v in checks.items() if v['status']=='未通过']
    result = dimension(checks, missing, failures)
    if checks['estimable']['status'] != '通过' or checks['anchors']['status'] == '证据不足':
        result['status'] = '证据不足'
        missing.append('estimable linked scale')
    return result


def assess(manifest, binding, tasks, rows, cases, scale, external, receipts, kernel):
    records = [r for r in manifest["records"] if r["split"] in ("reference","target")]
    roster = [m for m in manifest["roster"] if m["exposure"]=="verified"]
    settings = manifest["settings"] or {}
    checks = scale["checks"]
    results = {}
    results["D1"] = validity(external,cases,tasks,settings)
    comparison = None
    if all(checks[k]['status']=='通过' for k in ('anchors','estimable')):
        comparison = parallel_forms(rows,roster,settings,scale['calibration']['calibrated_items'],5000,214)
    results['D2'] = reliability(rows, external.get('repeat', {}), tasks, roster, comparison, settings, records)
    results['D3'] = discrimination(checks)
    results['D4'] = coverage(records, tasks, settings, rows, roster)
    results["D5"] = representativeness(records,settings,external.get("reviews",{}),rows)
    results['D6'] = fairness(rows, tasks, roster, settings, external.get('tracks', {}), checks.get('dif'),
                            manifest['records'])
    results['D7'], injections = robustness(tasks, external.get('controls', []), settings.get('unseen'),
                                            external.get('unseen'))
    results["D8"] = isolation(manifest,external.get("isolation",{}),receipts)
    results['D10'] = diagnosis(rows, results['D1']['metrics']['experts'], injections,
                               external.get('updates', []), manifest['records'], settings, tasks)
    fields = replay_fields(binding, rows, scale, results, external)
    results["D9"] = reproduction(rows, tasks, external.get("reproduction", {}), fields, kernel)
    return dict(schema="musiclib.benchmark.v3.formal", binding=binding, evidence=digest(external),
                responses=digest(rows), dimensions=results, irt=scale,
                eligible=scale["statistical_criteria"] and all(v["status"]=="通过" for v in results.values()))


def main():
    parser = arguments()
    parser.add_argument("--external",type=Path)
    parser.add_argument("--external-binding")
    parser.add_argument("--snapshot", nargs=2, metavar=("OPERATOR", "ENVIRONMENT"))
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--lean-root", type=Path)
    args = parser.parse_args()
    if args.lean_root and not args.certificates:
        parser.error('--lean-root requires --certificates')
    if args.snapshot and any(identity_key(v) is None for v in args.snapshot):
        parser.error('operator and environment required')
    if args.snapshot:
        from .reproduce import begin_execution, finish_snapshot
        execution = begin_execution()
    scale = verify(args)
    manifest,tasks = load(args.root,args.binding)
    receipts = read(args.receipts)
    rows,cases = observations(args.root,manifest,tasks,receipts)
    external = {}
    if args.external:
        package = read(args.external)
        if (digest(package)!=args.external_binding or package.get("schema")!="musiclib.benchmark.v3.external"
                or package.get("binding")!=args.binding or package.get("receipts")!=digest(receipts)):
            raise ValueError("external evidence identity mismatch")
        external = package["evidence"]
    kernel = None
    if args.certificates:
        from .certificates import export_rows
        archive = export_rows(tasks, rows, args.certificates.resolve(), args.lean_root.resolve() if args.lean_root else None)
        if args.lean_root:
            kernel = archive["entries"]
        save(args.certificates/'certificates.json', dict(archive, binding=args.binding, responses=digest(rows)))
    result = assess(manifest,args.binding,tasks,rows,cases,scale,external,receipts,kernel)
    if args.snapshot:
        fields = replay_fields(args.binding, rows, scale, result['dimensions'], external)
        fields['schema'] = 'musiclib.benchmark.v3.private.snapshot'
        snapshot = finish_snapshot(fields, *args.snapshot, execution)
        print(save(args.output, snapshot))
        return
    print(save(args.output,result))
    if not result["eligible"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
