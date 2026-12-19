"""Versioned composition projects, deterministic transformations, verification and exchange."""

from __future__ import annotations

import copy
import hashlib
import json
import math
import re
import uuid
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Protocol

if __package__:
    from . import quartet as strings, repertoire
else:
    import quartet as strings
    import repertoire

SCHEMA = "musiclib.composer.project"
VERSION = 1
ALLOWED_CONTROLS = {"locked", "hard", "preferences", "defaults", "unresolved"}
BACKENDS = {"rule", "constraint", "probability", "llm"}


def canonical(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


_time_fraction = lru_cache(maxsize=1024)(Fraction)


def rational(value: Any) -> Fraction:
    if (not isinstance(value, (list, tuple)) or len(value) != 2
            or type(value[0]) is not int or type(value[1]) is not int or value[1] <= 0):
        raise ValueError("duration/time must be a [numerator, positive denominator] pair")
    return _time_fraction(value[0], value[1])


def event_id() -> str:
    return str(uuid.uuid4())


def build_score(voices: list[list[dict | int | None]]) -> dict:
    """Build a ScoreData v1 score from arbitrary voices and exact-duration events.

    Each event may be a MIDI key, a spelled pitch, a rest (None), or a mapping
    with ``pitch`` and ``duration``. Durations default to one quarter note.
    """
    if not isinstance(voices, list) or not voices:
        raise ValueError("at least one voice is required")
    score = {"version": 1, "voices": []}
    for voice in voices:
        if not isinstance(voice, list) or not voice:
            raise ValueError("each voice must contain at least one event")
        events = []
        for item in voice:
            if isinstance(item, dict) and set(item) == {'letter','alter','octave'}:
                event = dict(pitch=copy.deepcopy(item),duration=[1,1])
            elif isinstance(item, dict):
                event = copy.deepcopy(item)
                if type(event.get('pitch')) is int:
                    event['pitch'] = _pitch_from_midi(event['pitch'])
                event.setdefault("duration", [1, 1])
            else:
                pitch = _pitch_from_midi(item) if type(item) is int else item
                event = {"pitch": copy.deepcopy(pitch), "duration": [1, 1]}
            event.setdefault('id',f'input-v{len(score["voices"])}-e{len(events)}')
            events.append(event)
        score["voices"].append(events)
    validate_score(score)
    score_events(score)
    return score


def validate_score(score: dict) -> None:
    if not isinstance(score, dict) or score.get("version") != 1 or not isinstance(score.get("voices"), list) or not score["voices"]:
        raise ValueError("score must use ScoreData v1 with one or more voices")
    for vi, voice in enumerate(score["voices"]):
        if not isinstance(voice, list) or not voice:
            raise ValueError(f"voice {vi + 1} is empty")
        for event in voice:
            if not isinstance(event, dict) or set(event) - {"id", "pitch", "duration", "tie", "articulation", "velocity", "source"}:
                raise ValueError("invalid event fields")
            if "id" in event and (not isinstance(event["id"], str) or not event["id"]):
                raise ValueError("event id must be a non-empty string")
            if rational(event.get("duration")) <= 0:
                raise ValueError("event duration must be positive")
            pitch = event.get("pitch")
            if pitch is not None:
                if not isinstance(pitch, dict) or set(pitch) != {"letter", "alter", "octave"}:
                    raise ValueError("pitch must contain letter, alter and octave")
                if pitch["letter"] not in "CDEFGAB" or type(pitch["alter"]) is not int or type(pitch["octave"]) is not int:
                    raise ValueError("invalid spelled pitch")
            for k in ("tie", "articulation", "velocity", "source"):
                if k in event and k != "tie" and not isinstance(event[k], (str, int, dict, list, type(None))):
                    raise ValueError(f"invalid {k}")


def score_without_ids(score: dict) -> dict:
    return {"version": score["version"], "voices": [[{k: v for k, v in e.items() if k != "id"} for e in voice] for voice in score["voices"]]}


def score_events(score: dict) -> dict[str, tuple[int, int, dict]]:
    result = {}
    for vi, voice in enumerate(score["voices"]):
        for ei, event in enumerate(voice):
            if 'id' not in event:
                event['id'] = event_id()
            eid = event['id']
            if eid in result:
                raise ValueError(f"duplicate event id: {eid}")
            result[eid] = (vi, ei, event)
            rational(event['duration'])
    return result


def new_project(title: str, score: dict, spec: dict | None = None, metadata: dict | None = None) -> dict:
    validate_score(score)
    score_events(score)
    project = {"schema": SCHEMA, "schema_version": VERSION, "project_id": str(uuid.uuid4()), "title": title,
               "metadata": metadata or {}, "versions": [], "current": None}
    append_version(project, score=score, spec=spec or {"controls": {k: [] for k in ALLOWED_CONTROLS}, "rules": []},
                   operation={"kind": "create", "detail": "initial project"}, parent=None)
    return project


def validate_spec(spec: dict) -> None:
    if not isinstance(spec, dict) or not isinstance(spec.get("controls"), dict):
        raise ValueError("spec.controls is required")
    if set(spec["controls"]) != ALLOWED_CONTROLS:
        raise ValueError("spec.controls must contain locked, hard, preferences, defaults, unresolved")
    if not isinstance(spec.get("rules", []), list):
        raise ValueError("spec.rules must be a list")
    for control, items in spec["controls"].items():
        if not isinstance(items, list):
            raise ValueError(f"controls.{control} must be a list")
        for item in items:
            if not isinstance(item, dict) or not isinstance(item.get("id"), str) or not isinstance(item.get("source"), dict):
                raise ValueError(f"each {control} item needs id and source")
            if control == 'preferences':
                _weight(item.get('weight'))
                if item.get('kind') not in ('pitch_class','density') or type(item.get('value')) is not int:
                    raise ValueError('unknown preference kind or invalid target')


def _weight(value):
    if type(value) in (int,float):
        result = Fraction(str(value))
    else:
        result = rational(value)
    if result < 0:
        raise ValueError('preference weight must be non-negative')
    return result


def _cost(terms):
    return sum((rational(t['exact_cost']) for t in terms),Fraction(0))


def _number(value):
    return value.numerator if value.denominator == 1 else float(value)


def parallel_perfect_rule(profile: str) -> dict:
    if profile not in ('palestrina', 'chorale'):
        raise ValueError('parallel-perfect profile must be palestrina or chorale')
    return dict(id='parallel-perfect', version=1, profile=profile)


def _parallel_weight(rule):
    profile = rule.get('profile')
    severity = rule.get('severity', {'palestrina':'hard', 'chorale':'soft'}.get(profile))
    if rule.get('version',1)!=1 or profile not in (None,'palestrina','chorale') or severity not in ('hard','soft'):
        raise ValueError('invalid parallel-perfect version, profile or severity')
    if severity == 'hard':
        return None
    return _weight(rule.get('weight',3 if profile=='chorale' else 1))


def empty_spec(*, rules: list[dict] | None = None, **metadata) -> dict:
    spec = {'controls': {key: [] for key in ALLOWED_CONTROLS}, 'rules': copy.deepcopy(rules or [])}
    spec.update(copy.deepcopy(metadata))
    return spec


def append_version(project: dict, score: dict, spec: dict, operation: dict, parent: str | None) -> dict:
    validate_score(score)
    score_events(score)
    validate_spec(spec)
    version = {"version_id": f"v{len(project['versions']) + 1}", "parent": parent,
               "score": copy.deepcopy(score), "spec": copy.deepcopy(spec), "operation": copy.deepcopy(operation),
               "dependencies": operation.get("dependencies", []), "score_sha256": digest(score),
               "spec_sha256": digest(spec)}
    project["versions"].append(version)
    project["current"] = version["version_id"]
    return version


def current(project: dict, version_id: str | None = None) -> dict:
    if project.get("schema") != SCHEMA or project.get("schema_version") != VERSION:
        raise ValueError("unsupported Composer project schema")
    wanted = version_id or project.get("current")
    for v in project["versions"]:
        if v["version_id"] == wanted:
            if digest(v["score"]) != v["score_sha256"] or digest(v["spec"]) != v["spec_sha256"]:
                raise ValueError(f"version content hash mismatch: {wanted}")
            validate_score(v["score"])
            if any("id" not in event for voice in v["score"]["voices"] for event in voice):
                raise ValueError(f"version is missing stable event IDs: {wanted}")
            score_events(v["score"])
            validate_spec(v["spec"])
            return v
    raise ValueError(f"unknown project version: {wanted}")


def read_project(path: str | Path) -> dict:
    project = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(project, dict) or not isinstance(project.get("versions"), list):
        raise ValueError("invalid Composer project")
    for v in project["versions"]:
        current(project, v.get("version_id"))
    current(project)
    return project


def write_project(project: dict, path: str | Path) -> None:
    current(project)
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(project, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def prepare(text: str, score: dict | None = None) -> dict:
    """Retain intent verbatim alongside explicit controls."""
    controls = {k: [] for k in ALLOWED_CONTROLS}
    controls["unresolved"].append({"id": "intent-1", "text": text,
        "source": {"kind": "natural_language", "text": text}, "reason": "No semantic parser was configured; intent is not promoted to a hard constraint."})
    for pattern, name, unit in ((r'(?i)(\d+)\s*(?:小节|bars?)', 'length', 'bars'),
                                (r'(?i)(?:(\d+)\s*bpm|每分钟\s*(\d+)\s*(?:个四分音符|拍)?)', 'tempo', 'quarter_per_minute'),
                                (r'(?i)(\d+)\s*/\s*(\d+)\s*(?:拍|meter)?', 'meter', 'beats')):
        matches = list(re.finditer(pattern,text))
        if name == 'length':
            matches = [m for m in matches if not re.search(r'(?:开头|中间|最后|前|第|到|[-–—])\s*$', text[:m.start()])
                       and not re.match(r'\s*(?:的)?主题',text[m.end():])]
        for index, match in enumerate(matches):
            value = [int(match[1]),int(match[2])] if name == 'meter' else int(next(v for v in match.groups() if v))
            if any(x <= 0 for x in (value if isinstance(value,list) else [value])):
                raise ValueError(f'invalid {name} at {match.start()}')
            controls['hard'].append(dict(id=f'parsed-{name}' + (f'-{index}' if index else ''), kind=name, value=value, unit=unit,
                source=dict(kind='explicit_text',text=text,span=list(match.span()))))
    spec = {'controls': controls, 'rules': [], 'parser': {'name': 'literal-explicit-v4', 'semantic_model': None}}
    if ensemble := re.search(r'弦乐四重奏|string quartet', text, re.I):
        spec['family'] = 'quartet-32'
        controls['hard'].append(dict(id='parsed-voice_count', kind='voice_count', value=4,
            source=dict(kind='explicit_text', text=text, span=list(ensemble.span()))))
        pattern = r'(?<![a-z])([升降]?)([a-g])([#♯b♭]?)\s*(大调|小调|major|minor)'
        for i,match in enumerate(re.finditer(pattern,text,re.I)):
            accidental = (match[1] + match[3]).translate(str.maketrans('升降♯♭','#b#b'))
            mode = 'major' if match[4].lower() in ('大调','major') else 'minor'
            controls['hard'].append(dict(id='parsed-key' + (f'-{i}' if i else ''), kind='key',
                value=f'{match[2].upper()}{accidental} {mode}',
                source=dict(kind='explicit_text', text=text, span=list(match.span()))))
    spec['rules'] = [dict(id=i['kind'], value=i['value']) for i in controls['hard'] if i['kind'] in ('tempo', 'meter')]
    if score is not None:
        validate_score(score)
        return new_project('Prepared work', copy.deepcopy(score), spec)
    return spec


class Backend(Protocol):
    name: str
    def propose(self, request: dict) -> dict: ...


@dataclass
class RuleBackend:
    name: str = "rule"
    version: str = "1"

    def propose(self, request: dict) -> dict:
        if 'voicing_domain' in request['spec']:
            return _choose_voicing(request, self.name)
        if any(r['id']=='harmonic-layout' for r in request['spec'].get('rules',[])):
            if __package__:
                from . import layout
            else:
                import layout
            return layout.propose(request)
        if request['spec'].get('family') == 'quartet-32':
            return strings.generate(request, self.name)
        if request['spec'].get('family') in repertoire.FAMILIES:
            return repertoire.proposal(request, _pitch_from_midi, self.name)
        score = copy.deepcopy(request['score'])
        seed = request['seed']
        locked = {item.get("target", {}).get("event_id") for item in request["spec"]["controls"]["locked"]}
        changed = []
        letters = "CDEFGAB"
        # Generate a deterministic, bounded diatonic variation while preserving locked events and rhythm.
        for voice_index, voice in enumerate(score["voices"]):
            for event_index, event in enumerate(voice):
                pitch = event.get("pitch")
                if pitch is None or event.get("id") in locked or (event_index + voice_index) % 4 != 1:
                    continue
                step = (seed + voice_index + 1) % 3 - 1
                if step == 0: continue
                letter_index = letters.index(pitch["letter"]) + step
                pitch["letter"] = letters[letter_index % 7]
                pitch["octave"] += letter_index // 7
                changed.append(event["id"])
        return {"patch": {"score": score}, "materials": [], "parameters": {"strategy": "diatonic-neighbour-variation", "seed": seed,
                "changed_event_ids": changed}, "scores": {"hard_satisfied": True, "preferences": []},
                "stop_reason": "candidate generated by deterministic rule backend"}


@dataclass
class ConstraintBackend:
    name: str = "constraint"
    version: str = "1"

    def propose(self, request: dict) -> dict:
        if 'voicing_domain' in request['spec']:
            return _choose_voicing(request, self.name)
        if request['spec'].get('family') == 'quartet-32':
            return strings.generate(request, self.name)
        if request['spec'].get('family') not in repertoire.FAMILIES:
            raise ValueError('constraint backend needs a registered composition family')
        width = request['budget']['width']
        choices = [repertoire.proposal({**request,'seed':request['seed']+i},_pitch_from_midi,self.name)
                   for i in range(width)]
        rows = []
        for i,choice in enumerate(choices):
            patch = choice['patch']
            report = verify(patch['score'],patch['spec'])
            motion = 0
            for voice in patch['score']['voices']:
                notes = [_midi_pitch(e['pitch']) for e in voice if e['pitch']]
                motion += sum(abs(a-b) for a,b in zip(notes,notes[1:]))
            rows.append(dict(seed=request['seed']+i,score_sha256=digest(patch['score']),motion=motion,
                             terms=report['preference_costs'],violations=report['violations']))
        feasible = [i for i,row in enumerate(rows) if not row['violations']]
        if not feasible:
            raise ValueError('no feasible arrangement in seed domain: ' + json.dumps(rows))
        costs = [_cost(row['terms']) for row in rows]
        chosen = min(feasible,key=lambda i:(costs[i],rows[i]['motion'],i))
        if 'replay_solver' in request:
            solver = request['replay_solver']
        else:
            import z3
            solver = z3.get_version_string()
            optimizer = z3.Optimize()
            optimizer.set(timeout=request['budget']['timeout_ms'])
            variable = z3.Int('arrangement')
            optimizer.add(z3.Or(*[variable == i for i in feasible]))
            optimizer.minimize(z3.Sum([z3.If(variable == i,z3.RealVal(str(cost)),0) for i,cost in enumerate(costs)]))
            optimizer.minimize(z3.Sum([z3.If(variable == i,row['motion'],0) for i,row in enumerate(rows)]))
            optimizer.minimize(variable)
            if optimizer.check() != z3.sat:
                raise RuntimeError('Z3 unknown or budget exhausted in arrangement domain')
            if optimizer.model().eval(variable).as_long() != chosen:
                raise RuntimeError('Z3 optimum not established within budget')
        result = choices[chosen]
        result['parameters'].update(solver=solver,budget=request['budget'],
            choice=chosen,domain=rows,objective=['preference_cost','semitone_motion','seed_offset'])
        result.update(stop_reason='finite seed domain exhausted',optimality_scope='enumerated seed domain only')
        return result


@dataclass
class ProbabilityBackend:
    name: str = "probability"
    model: Any = None
    version: str | None = None

    def propose(self, request: dict) -> dict:
        if self.model is None and 'voicing_domain' in request['spec']:
            self.version = 'weighted-voicing-v1'
            return _choose_voicing(request, self.name)
        if self.model is None and request['spec'].get('family') in repertoire.FAMILIES | {'quartet-32'}:
            import random
            self.version = 'empirical-interval-v1'
            pitches = [_midi_pitch(e['pitch']) for e in request['score']['voices'][0] if e['pitch']]
            width = min(4, request['budget']['width'])
            counts = [1] * width
            for a, b in zip(pitches, pitches[1:]):
                counts[abs(b-a) % width] += 1
            chosen = random.Random(request['seed']).choices(range(width), weights=counts)[0]
            probability = counts[chosen] / sum(counts)
            sampled = {**request, 'seed':chosen}
            if request['spec']['family'] == 'quartet-32':
                proposal = strings.generate(sampled, 'rule')
            else:
                proposal = repertoire.proposal(sampled, _pitch_from_midi, self.name)
            proposal['parameters'].update(sample_seed=request['seed'], counts=counts, chosen=chosen,
                                          budget=request['budget'], model=self.version)
            proposal.update(conditional_probability=probability, information_bits=-math.log2(probability),
                            probability_scope='sampled interval class given input melody')
            return proposal
        if self.model is None:
            raise RuntimeError('probability backend is unavailable: configure a real model adapter')
        result = self.model(request)
        if not isinstance(result, dict) or "candidate" not in result or "conditional_probability" not in result:
            raise ValueError("probability adapter must return candidate and conditional_probability")
        p = result["conditional_probability"]
        if not isinstance(p, (int, float)) or not 0 < p <= 1:
            raise ValueError("conditional probability must be measured and in (0, 1]")
        return {"patch": {"score": result["candidate"]}, "materials": result.get("materials", []),
                "parameters": result.get("parameters", {}), "conditional_probability": p,
                "information_bits": -math.log2(p), "stop_reason": "actual conditional sample returned by adapter"}


@dataclass
class LLMBackend:
    name: str = "llm"
    adapter: Any = None
    version: str | None = None

    def propose(self, request: dict) -> dict:
        if self.adapter is None:
            raise RuntimeError("LLM backend is unavailable: configure a real adapter")
        result = self.adapter(request)
        if not isinstance(result, dict) or "proposal" not in result or not isinstance(result.get("model"), str):
            raise ValueError("LLM adapter must return a structured proposal and actual model identifier")
        return {"patch": result["proposal"], "materials": result.get("materials", []),
                "parameters": result.get("parameters", {}), "model": result["model"],
                "stop_reason": "actual structured adapter response"}


def chat_adapters(endpoint: str, model: str, api_key: str | None) -> dict:
    from urllib.parse import urlsplit
    from urllib.request import Request, urlopen
    address = urlsplit(endpoint)
    if not model or not address.hostname or '@' in address.netloc or not (
            address.scheme == 'https' or address.scheme == 'http' and address.hostname in ('localhost','127.0.0.1','::1')):
        raise ValueError('a model and HTTPS or localhost chat completions URL are required')

    def propose(request):
        choices = []
        options = []
        for i in range(request['budget']['width']):
            proposal = RuleBackend().propose({**request,'seed':request['seed']+i})
            patch = proposal['patch']
            spec = patch.get('spec',request['spec'])
            report = verify(patch['score'],spec)
            if report['violations']:
                continue
            options.append(dict(choice=len(choices),seed=request['seed']+i,terms=report['preference_costs'],
                                score_sha256=digest(patch['score']),
                                parts=[[_midi_pitch(e['pitch']) if e['pitch'] else None for e in line] for line in patch['score']['voices']]))
            choices.append(proposal)
        if not choices:
            raise ValueError('no verified choices for chat model')
        prompt = dict(intent=request['spec']['controls']['unresolved'], options=options)
        messages = [dict(role='system', content='Choose one listed musical arrangement. Return JSON with integer choice and string reason.'),
                    dict(role='user',content=canonical(prompt).decode())]
        payload = dict(model=model, messages=messages, response_format=dict(type='json_object'))
        headers = {'Content-Type':'application/json'}
        if api_key:
            headers['Authorization'] = 'Bearer ' + api_key
        with urlopen(Request(endpoint,data=canonical(payload),headers=headers),timeout=request['budget']['timeout_ms']/1000) as response:
            reply = json.loads(response.read(1024*1024))
        completion = reply['choices'][0]
        if completion['finish_reason'] != 'stop':
            raise ValueError('incomplete chat proposal')
        result = json.loads(completion['message']['content'])
        i = result.get('choice')
        if type(i) is not int or not 0 <= i < len(choices) or not isinstance(result.get('reason'),str):
            raise ValueError('invalid chat choice')
        chosen = choices[i]
        return dict(proposal=chosen['patch'], materials=chosen['materials'], model=reply['model'],
                    parameters=dict(request=payload, response=reply, selected=result, generation=chosen['parameters']))
    return dict(llm=propose, llm_version='chat-completions-choice-v1')


def resolve_backend(name: str, adapters: dict | None = None) -> Backend:
    adapters = adapters or {}
    if name == "rule": return RuleBackend()
    if name == "constraint": return ConstraintBackend()
    if name == "probability": return ProbabilityBackend(model=adapters.get(name), version=adapters.get("probability_version"))
    if name == "llm": return LLMBackend(adapter=adapters.get(name), version=adapters.get("llm_version"))
    raise ValueError(f"unknown backend: {name}")


def _item_matches(item: dict, event: dict) -> bool:
    target = item.get("target", {})
    if target.get("event_id") and target["event_id"] != event.get("id"): return False
    return True


def conflicts(spec: dict, score: dict) -> list[dict]:
    result = []
    index = score_events(score)
    if not spec['controls']['locked'] and not spec['controls']['hard']:
        return result
    locations = {e['id']: (vi, start) for vi, line in enumerate(score['voices']) for start, _, e in _time_voice(line)}
    def location(eid):
        if eid not in locations:
            return dict(missing=True)
        voice, start = locations[eid]
        return dict(voice=voice, beat=str(start))
    for item in spec["controls"]["locked"]:
        target = item.get("target", {})
        eid = target.get("event_id")
        if eid not in index:
            result.append(dict(kind='missing_locked_event', constraint_id=item['id'], event_id=eid, source=item['source']))
            continue
        event = index[eid][2]
        vi, start = locations[eid]
        if target.get('voice', vi) != vi or ('start' in target and rational(target['start']) != start):
            result.append(dict(kind='locked_position_conflict', constraint_id=item['id'], event_id=eid,
                               target=target, source=item['source'], **location(eid)))
        properties = item.get("properties", {key: item[key] for key in ("pitch", "duration", "tie", "articulation", "velocity") if key in item})
        for field, expected in properties.items():
            if event.get(field) != expected:
                result.append({"kind": "locked_value_conflict", "constraint_id": item["id"], "event_id": eid,
                               "field": field, "source": item["source"], "expected": expected, "actual": event.get(field)})
    for i, left in enumerate(spec["controls"]["hard"]):
        for right in spec["controls"]["hard"][i + 1:]:
            if left.get("target") == right.get("target") and left.get("kind") == right.get("kind") and left.get("value") != right.get("value"):
                result.append({"kind": "hard_constraint_conflict", "constraint_ids": [left["id"], right["id"]],
                               "sources": [left["source"], right["source"]], "target": left.get("target"),
                               **(location(left['target']['event_id']) if 'event_id' in left.get('target', {}) else {})})
    for item in spec["controls"]["hard"]:
        kind, value, target = item.get("kind"), item.get("value"), item.get("target", {})
        valid = True
        if kind == 'voice_count': valid = len(score['voices']) == value
        elif kind in ('meter', 'tempo'):
            valid = any(r['id'] == kind and r['value'] == value for r in spec['rules'])
        elif kind == 'key':
            valid = value == 'D major' and all(_midi_pitch(e['pitch']) % 12 in (1,2,4,6,7,9,11)
                                                for voice in score['voices'] for e in voice if e['pitch'])
        elif kind == 'length':
            meter = next((r['value'] for r in spec['rules'] if r['id'] == 'meter'), [4,4])
            valid = all(sum(rational(e['duration']) for e in voice) == value * 4 * rational(meter) for voice in score['voices'])
        elif kind == "total_duration": valid = all(sum((rational(e["duration"]) for e in voice), Fraction(0)) == rational(value) for voice in score["voices"])
        elif kind in ('event_pitch', 'event_duration'):
            eid = target.get('event_id')
            field = kind.removeprefix('event_')
            def matches(actual):
                return rational(actual) == rational(value) if field == 'duration' else actual == value
            valid = eid in index and matches(index[eid][2].get(field))
            for lock in spec['controls']['locked']:
                if lock.get('target', {}).get('event_id') != eid:
                    continue
                properties = lock.get('properties', lock)
                if field in properties and not matches(properties[field]):
                    result.append(dict(kind='lock_hard_conflict', event_id=eid, field=field, **location(eid),
                                       constraint_ids=[lock['id'], item['id']], sources=[lock['source'], item['source']]))
        elif kind == "pitch_class": valid = any(_midi_pitch(e["pitch"]) % 12 == value for voice in score["voices"] for e in voice if e.get("pitch"))
        elif kind == "pitch_range":
            vi = target.get("voice")
            valid = type(vi) is int and 0 <= vi < len(score["voices"]) and all(value[0] <= _midi_pitch(e["pitch"]) <= value[1] for e in score["voices"][vi] if e.get("pitch"))
        elif kind == "max_simultaneous_voices":
            points = sorted({t for voice in score["voices"] for a, b, e in _time_voice(voice) for t in (a, b)})
            valid = all(sum(any(a <= start and end <= b and event.get("pitch") is not None for a, b, event in _time_voice(voice)) for voice in score["voices"]) <= value
                        for start, end in zip(points, points[1:]))
        else:
            result.append({"kind": "unsupported_hard_constraint", "constraint_id": item["id"], "source": item["source"], "constraint_kind": kind})
            continue
        if not valid:
            result.append({"kind": "hard_constraint_violation", "constraint_id": item["id"], "source": item["source"], "constraint_kind": kind, "target": target, "value": value})
    return result


def _form_segments(spec: dict) -> list[dict] | None:
    rule = next((item for item in spec.get('rules', []) if item.get('id') == 'form'), None)
    return rule.get('segments') if rule else None


def preference_cost(spec: dict, score: dict) -> list[dict]:
    terms = []
    for pref in spec["controls"]["preferences"]:
        kind = pref.get("kind")
        if kind == "pitch_class":
            pitches = [e["pitch"] for voice in score["voices"] for e in voice if e.get("pitch")]
            match_count = sum((pitch["alter"] + {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}[pitch["letter"]]) % 12 == pref.get("value") for pitch in pitches)
            raw = len(pitches) - match_count
        elif kind == "density":
            sounding = sum(e.get("pitch") is not None for voice in score["voices"] for e in voice)
            raw = abs(sounding - pref.get("value", sounding))
        else:
            continue
        total = _weight(pref['weight']) * raw
        terms.append(dict(preference_id=pref['id'], weight=pref['weight'], raw_cost=raw,
                          weighted_cost=_number(total), exact_cost=[total.numerator,total.denominator]))
    for rule in spec.get('rules', []):
        if rule.get('id') != 'parallel-perfect':
            continue
        try:
            cost = _parallel_weight(rule)
        except ValueError:
            continue
        if cost is None:
            continue
        weight = cost.numerator if cost.denominator==1 else [cost.numerator,cost.denominator]
        findings = _parallel_perfect(score)
        total = cost * len(findings)
        terms.append(dict(preference_id='parallel-perfect', weight=weight, raw_cost=len(findings),
                          weighted_cost=_number(total), exact_cost=[total.numerator,total.denominator]))
    return terms


def _time_voice(voice: list[dict]) -> list[tuple[Fraction, Fraction, dict]]:
    cursor = Fraction(0)
    out = []
    for event in voice:
        stop = cursor + rational(event["duration"])
        out.append((cursor, stop, event))
        cursor = stop
    return out


def _interval_quality(left: dict, right: dict) -> tuple[int, int]:
    letters = 'CDEFGAB'
    a, b = (left, right) if _midi_pitch(left) <= _midi_pitch(right) else (right, left)
    diatonic = (b['octave'] * 7 + letters.index(b['letter'])) - (a['octave'] * 7 + letters.index(a['letter']))
    chromatic = _midi_pitch(b) - _midi_pitch(a)
    return diatonic % 7, chromatic % 12


def _parallel_quality(a, b, x, y):
    if (_midi_pitch(x)-_midi_pitch(a))*(_midi_pitch(y)-_midi_pitch(b)) <= 0:
        return None
    quality = _interval_quality(a,b)
    if quality in ((0,0),(4,7)) and quality == _interval_quality(x,y):
        return quality
    return None


def _parallel_perfect(score: dict, segments: list[dict] | None = None) -> list[dict]:
    voices = [_time_voice(voice) for voice in score['voices']]
    end = max((voice[-1][1] for voice in voices), default=Fraction(0))
    regions = [(Fraction(0), end)] if not segments else [
        (rational(segment['start']), rational(segment['end'])) for segment in segments]
    findings = []
    for start, stop in regions:
        points = sorted({start, stop} | {t for voice in voices for a, b, _ in voice
                                        for t in (a, b) if start < t < stop})
        windows = []
        indices = [0]*len(voices)
        for a, b in zip(points, points[1:]):
            active = []
            for vi, voice in enumerate(voices):
                while indices[vi]<len(voice) and voice[indices[vi]][1]<=a:
                    indices[vi] += 1
                if indices[vi]==len(voice):
                    continue
                left,right,event = voice[indices[vi]]
                if left<=a and b<=right and event.get('pitch'):
                    active.append((vi,indices[vi],event['pitch']))
            windows.append(([a.numerator, a.denominator], {vi: (ei, pitch) for vi, ei, pitch in active}))
        findings.extend(_parallel_windows(windows))
    return findings


def _parallel_windows(windows):
    from itertools import combinations
    findings = []
    previous = {}
    for start, current in windows:
        moving = [vi for vi in current if vi in previous and current[vi][0] != previous[vi][0]]
        for vi, vj in combinations(moving, 2):
            quality = _parallel_quality(previous[vi][1], previous[vj][1], current[vi][1], current[vj][1])
            if quality is not None:
                findings.append(dict(kind='parallel-perfect', start=list(start), voices=[vi, vj],
                                     events=[previous[vi][0], previous[vj][0], current[vi][0], current[vj][0]],
                                     quality=list(quality)))
        previous = current
    return findings


def _flat_notes(score: dict, voice_index: int = 0) -> list[dict]:
    return [event for event in score['voices'][voice_index] if event.get('pitch') is not None]


def _contract_errors(score: dict, spec: dict) -> list[dict]:
    family = spec.get('family')
    required = {'quartet-32': (4,128,['quartet']), 'long-form': (3,192,['movement-themes']),
                'song': (4,40,['band','chord-bass']), 'mode': (2,32,['bhupali','rhythm-cycle']),
                'serial': (2,48,['row-groups']), 'film': (2,64,['cue-timing']), 'game': (2,64,['transition-edges'])}
    if family not in required:
        return []
    count, beats, checks = required[family]
    rules = {r['id']:r for r in spec['rules']}
    if family == 'long-form' and ('doubling' in rules or len(score['voices']) == 9):
        count = 9
        checks.append('doubling')
    missing = sorted(set(checks + ['form','instrument-range','meter','tempo']) - rules.keys())
    errors = []
    if missing or len(rules) != len(spec['rules']):
        errors.append(dict(kind='invalid_rule_inventory', missing=missing, duplicate=len(rules)!=len(spec['rules'])))
    if count != len(score['voices']) or count != len(spec.get('instruments', [])):
        errors.append(dict(kind='invalid_part_count', expected=count, actual=len(score['voices'])))
    if errors:
        return errors
    if rules['meter'].get('value') != [4,4]:
        errors.append(dict(kind='invalid_family_meter'))
    if not rules['form'].get('segments'):
        errors.append(dict(kind='missing_form'))
    if rules['instrument-range'].get('ranges',{}).keys() != {str(i) for i in range(count)}:
        errors.append(dict(kind='incomplete_range_checks'))
    for vi,line in enumerate(score['voices']):
        if sum((rational(e['duration']) for e in line), Fraction(0)) != beats:
            errors.append(dict(kind='wrong_part_length',voice=vi,beats=beats))
        if family != 'mode' and (len(line) != beats or any(rational(e['duration']) != 1 for e in line)):
            errors.append(dict(kind='invalid_beat_grid',voice=vi))
    if family == 'quartet-32':
        if rules['quartet'].get('version') != 2 or not spec.get('source_materials'):
            errors.append(dict(kind='invalid_quartet_contract'))
        return errors
    source = spec.get('source_materials', [])
    material = spec.get('material', {})
    if not source or source[0].get('data') != material:
        errors.append(dict(kind='material_snapshot_mismatch'))
    if family == 'song':
        band = rules['band']
        chords = [material['chords'][i] for i in (0,1,2,3,4,5,2,3,6,7)]
        if (band['melody'] != material['theme'] or band['lyrics'] != list(material['lyrics']) or band['entries'] != [8,24]
                or band['chords'] != chords or rules['chord-bass']['roots'] != chords):
            errors.append(dict(kind='song_source_mismatch'))
    if family in ('film','game'):
        _, _, media = repertoire.media(material,spec['generation_seed'],_pitch_from_midi,family,rules['tempo']['value'])
        for expected in media:
            if rules[expected['id']] != expected:
                errors.append(dict(kind='media_source_mismatch', rule_id=expected['id']))
    if family == 'long-form' and count == 9:
        if sorted(a['target'] for a in rules['doubling']['mapping']) != list(range(3,9)):
            errors.append(dict(kind='incomplete_doubling'))
    return errors


def verify_rules(score: dict, spec: dict) -> tuple[list[dict], dict]:
    try:
        errors = _contract_errors(score,spec)
        if any(e['kind'] in ('invalid_part_count','invalid_rule_inventory','invalid_quartet_contract') for e in errors):
            return errors, {}
        issues, evidence = _verify_rules(score, spec)
        return errors + issues, evidence
    except (KeyError, TypeError, IndexError, ValueError, ZeroDivisionError) as error:
        return [dict(kind='invalid_rule_parameters', reason=str(error))], {}


def _verify_rules(score: dict, spec: dict) -> tuple[list[dict], dict]:
    """Evaluate explicit musical and media rules against final score events."""
    errors: list[dict] = []
    evidence: dict = {}
    if not spec.get('rules'):
        return errors, evidence
    timed = [_time_voice(voice) for voice in score['voices']]
    known = {'quartet', 'meter', 'tempo', 'form', 'sample-family', 'sections', 'motif-return',
             'pitch-class-set', 'prime-row', 'chord-bass', 'lyrics-alignment', 'cue-timing',
             'transition-edges', 'instrument-range', 'rhythm-cycle', 'parallel-perfect'}
    for rule in spec.get('rules', []):
        kind = rule.get('id')
        if kind == 'harmonic-layout':
            if __package__:
                from . import layout
            else:
                import layout
            failures, evidence[kind] = layout.inspect(score,rule)
            errors.extend(failures)
            continue
        if kind in repertoire.CHECKS:
            failures, evidence[kind] = repertoire.inspect(score, spec, rule)
            errors.extend(failures)
            continue
        if kind not in known:
            errors.append({'kind': 'unsupported_rule', 'rule_id': kind, 'source': rule.get('source')})
            continue
        if kind == 'quartet' and rule.get('version') == 2:
            failures, evidence[kind] = strings.inspect(score, spec, rule, _midi_pitch)
            errors.extend(failures)
        elif kind == 'parallel-perfect':
            if kind in evidence:
                errors.append(dict(kind='duplicate_rule',rule_id=kind))
                continue
            profile = rule.get('profile')
            value = _parallel_weight(rule)
            severity = 'hard' if value is None else 'soft'
            weight = None if value is None else _number(value)
            findings = _parallel_perfect(score)
            evidence[kind] = dict(profile=profile, severity=severity, weight=weight if severity == 'soft' else None,
                                  findings=findings,
                                  segment_scans=[dict(segment=segment.get('id'), findings=_parallel_perfect(score,[segment]))
                                                 for segment in (_form_segments(spec) or [])])
            if severity == 'hard':
                errors.extend(dict(rule_id=kind, severity='hard', **finding) for finding in findings)
        elif kind == 'tempo':
            if type(rule['value']) is not int or not 4 <= rule['value'] <= 1000:
                errors.append(dict(kind='invalid_tempo', value=rule['value']))
        elif kind == 'form':
            segments = rule.get('segments', [])
            bounds = [(Fraction(*s['start']), Fraction(*s['end']), s.get('id')) for s in segments]
            gaps = []
            for (_, prior_end, prior_id), (next_start, _, next_id) in zip(bounds, bounds[1:]):
                if prior_end != next_start:
                    gaps.append({'left': prior_id, 'right': next_id, 'left_end': str(prior_end), 'right_start': str(next_start)})
            if segments and bounds[0][0] != 0:
                gaps.append({'left': None, 'right': bounds[0][2], 'left_end': '0', 'right_start': str(bounds[0][0])})
            work_end = max((line[-1][1] for line in timed), default=Fraction(0))
            if bounds and bounds[-1][1] != work_end:
                gaps.append({'left': bounds[-1][2], 'right': None, 'left_end': str(bounds[-1][1]), 'right_start': str(work_end)})
            if gaps: errors.append({'kind': 'form_not_contiguous_or_complete', 'rule_id': kind, 'gaps': gaps})
            evidence[kind] = {'segments': [{'id': sid, 'start': [a.numerator,a.denominator], 'end': [b.numerator,b.denominator]} for a,b,sid in bounds]}
        elif kind == 'meter':
            numerator, denominator = rule['value']
            measure_beats = Fraction(numerator * 4, denominator)
            plan = spec.get('generator', {}).get('plan', {})
            boundaries = plan.get('boundaries')
            if boundaries and rule['value'] != plan['meter']:
                errors.append({'kind':'meter_signature_mismatch','rule_id':kind})
            bad = []
            for vi, voice in enumerate(score['voices']):
                length = sum((rational(e['duration']) for e in voice), Fraction(0))
                mismatch = length != rational(boundaries[-1]) if boundaries else length % measure_beats
                if mismatch:
                    bad.append({'voice': vi, 'duration': str(length)})
            if bad: errors.append({'kind': 'meter_duration_mismatch', 'rule_id': kind, 'voices': bad})
            evidence[kind] = ({'boundaries':boundaries, 'meters':plan['meters'], 'pickup':plan['pickup']} if boundaries else
                              {'quarter_beats_per_bar': [measure_beats.numerator, measure_beats.denominator]})
        elif kind == 'motif-return':
            source_id = rule['source_material']
            source = next((m for m in spec.get('source_materials', []) if m.get('id') == source_id), None)
            if source is None:
                errors.append({'kind': 'missing_motive_source', 'rule_id': kind, 'source_material': source_id}); continue
            reference = source['events']; start = rational(rule['start'])
            duration = sum((rational(x['duration']) for x in reference), Fraction(0))
            for vi, voice in enumerate(timed):
                actual = [(e.get('pitch'), e['duration']) for a, _, e in voice if start <= a < start + duration]
                expected = [(e.get('pitch'), e['duration']) for e in reference]
                if actual != expected: errors.append({'kind': 'motive_return_mismatch', 'rule_id': kind, 'voice': vi, 'start': str(start)})
                evidence[f'{kind}:{vi}'] = {'event_count': len(actual), 'start': [start.numerator,start.denominator]}
        elif kind == 'pitch-class-set':
            allowed = set(rule['classes']); bad=[]
            for vi, voice in enumerate(score['voices']):
                for ei, event in enumerate(voice):
                    if event.get('pitch') and _midi_pitch(event['pitch']) % 12 not in allowed:
                        bad.append({'voice':vi,'event':ei,'id':event['id'],'pitch_class':_midi_pitch(event['pitch'])%12})
            if bad: errors.append({'kind':'pitch_class_outside_set','rule_id':kind,'events':bad})
            evidence[kind] = {'allowed_classes':sorted(allowed)}
        elif kind == 'prime-row':
            row = rule['row']; vi = rule.get('voice',0); start = rule.get('start',0)
            actual = [_midi_pitch(e['pitch']) % 12 for e in _flat_notes(score,vi)][start:start+len(row)]
            if actual != row: errors.append({'kind':'prime_row_mismatch','rule_id':kind,'voice':vi,'start_index':start,'expected':row,'actual':actual})
            evidence[kind] = {'expected':row,'actual':actual}
        elif kind == 'chord-bass':
            vi = rule.get('voice',len(score['voices'])-1); roots=rule['roots']; width=rule.get('beats_per_chord',4); bad=[]
            for ci, root in enumerate(roots):
                beat=Fraction(ci*width); event=next((e for a,b,e in timed[vi] if a<=beat<b),None)
                if event is None or event.get('pitch') is None or _midi_pitch(event['pitch'])%12 != root:
                    bad.append({'chord_index':ci,'beat':str(beat),'root':root,'event_id':event.get('id') if event else None})
            if bad: errors.append({'kind':'chord_bass_mismatch','rule_id':kind,'events':bad})
            evidence[kind] = {'voice':vi,'roots_checked':len(roots)}
        elif kind == 'lyrics-alignment':
            vi=rule.get('voice',0); notes=_flat_notes(score,vi); syllables=rule['syllables']
            if len(notes)<len(syllables): errors.append({'kind':'lyric_syllable_without_note','rule_id':kind,'syllables':len(syllables),'notes':len(notes)})
            evidence[kind] = {'syllables':len(syllables),'sounding_notes':len(notes),'aligned_prefix':min(len(syllables),len(notes))}
        elif kind == 'cue-timing':
            bpm=rule['bpm']; fps=Fraction(*rule['fps']); cues=[]
            for cue in rule['cues']:
                frames=Fraction(cue['beat']*60,bpm)*fps; error=abs(frames-cue['frame'])
                entry={'cue':cue['id'],'expected_frame':cue['frame'],'actual_frame':float(frames),'error_frames':float(error),'tolerance_frames':cue['tolerance_frames']}
                cues.append(entry)
                if error>cue['tolerance_frames']: errors.append({'kind':'cue_timing_out_of_tolerance','rule_id':kind,**entry})
                if 'theme' in rule:
                    actual = [_midi_pitch(e['pitch']) if e['pitch'] else None for a, b, e in timed[0]
                              if cue['beat'] <= a < cue['beat'] + len(rule['theme']) and b-a == 1]
                    if actual != rule['theme'] or bpm != next((r['value'] for r in spec['rules'] if r['id']=='tempo'), 96):
                        errors.append(dict(kind='cue_material_mismatch', **entry))
            evidence[kind]={'fps':[fps.numerator,fps.denominator],'cues':cues}
        elif kind == 'transition-edges':
            regions = {s['id']:(rational(s['start']), rational(s['end'])) for s in rule['sections']}
            results=[]
            if not rule['edges']:
                errors.append(dict(kind='missing_transitions'))
            for edge in rule['edges']:
                left, right = regions.get(edge['from']), regions.get(edge['to'])
                valid = bool(left and right and edge.get('state','tonic') == 'tonic')
                gap = rational(edge.get('gap',[0,1]))
                valid = valid and 0 <= gap <= rational(edge['max_gap']) and gap % 4 == 0
                if valid:
                    valid = left[1] % 4 == right[0] % 4
                    for line in timed:
                        last = next((e for a,b,e in line if b == left[1]), None)
                        first = next((e for a,b,e in line if a == right[0]), None)
                        valid = valid and bool(last and first and not last.get('tie') and last['pitch'] == first['pitch'])
                entry = {'from':edge['from'],'to':edge['to'],'valid':valid,'gap':str(gap)}
                results.append(entry)
                if not valid: errors.append({'kind':'invalid_transition_edge','rule_id':kind,**entry})
            evidence[kind]={'edges':results}
            if spec.get('family') == 'game':
                for origin, target, failure in [('from','to','unreachable_section'), ('to','from','no_return_to_entry')]:
                    seen = {'calm'}
                    for _ in regions:
                        seen |= {e[target] for e in results if e['valid'] and e[origin] in seen}
                    for section in sorted(regions.keys() - seen):
                        errors.append(dict(kind=failure,rule_id=kind,entry='calm',section=section))
        elif kind == 'instrument-range':
            ranges=rule['ranges']; bad=[]
            for voice, bounds in ranges.items():
                vi=int(voice); low,high=bounds
                for ei,event in enumerate(score['voices'][vi]):
                    if event.get('pitch') and not low<=_midi_pitch(event['pitch'])<=high:
                        bad.append({'voice':vi,'event':ei,'id':event['id'],'midi':_midi_pitch(event['pitch']),'range':bounds})
            if bad: errors.append({'kind':'instrument_range_violation','rule_id':kind,'events':bad})
            evidence[kind]={'ranges':ranges}
        elif kind == 'rhythm-cycle':
            cycle=[rational(d) for d in rule['durations']]; bad=[]
            if not cycle:
                errors.append(dict(kind='empty_cycle'))
                continue
            for vi,voice in enumerate(score['voices']):
                for start in range(0, len(voice), len(cycle)):
                    actual=[rational(e['duration']) for e in voice[start:start+len(cycle)]]
                    if actual!=cycle: bad.append({'voice':vi, 'start_index':start,'expected':[str(x) for x in cycle],'actual':[str(x) for x in actual]})
            if bad: errors.append({'kind':'rhythm_cycle_mismatch','rule_id':kind,'voices':bad})
            evidence[kind]={'cycle':[str(x) for x in cycle]}
    return errors, evidence


def verify(score: dict, spec: dict, *, segments: list[dict] | None = None, quartet: bool = False) -> dict:
    return _verify(score,spec,segments,quartet,{}, {})


def verify_incremental(parent: dict, score: dict, spec: dict) -> dict:
    old = parent['score']
    if digest(old) != parent['score_sha256'] or digest(parent['spec']) != parent['spec_sha256']:
        raise ValueError('invalid verification parent')
    cached = {}
    _verify(old,parent['spec'],None,False,{},cached)
    fresh = {}
    report = _verify(score,spec,None,False,cached,fresh)
    old_rules = {r['id']:r for r in parent['spec']['rules']}
    new_rules = {r['id']:r for r in spec['rules']}
    affected = sorted(k for k in old_rules.keys() | new_rules.keys() if old_rules.get(k) != new_rules.get(k))
    reused = len(cached.keys() & fresh.keys())
    return dict(report=report, dependencies=dict(parent=parent['version_id'], changed_rules=affected,
                reused_windows=reused, recomputed_windows=len(fresh)-reused, invalidated_windows=len(cached)-reused,
                recomputed='controls, form, transitions, global rules and preferences'))


def _verify(score, spec, segments, quartet, cached, fresh):
    report = _verify_base(score, spec, segments, quartet, cached, fresh)
    if 'generator' not in spec:
        return report
    from Services.Composer.generator_plan import Plan
    from Services.Composer.generator_proof import replay_evidence
    frozen = spec['generator']
    evidence, matches = replay_evidence(Plan.restore(frozen['plan']), score, frozen)
    issues = report['violations']
    issues.extend(x for x in evidence['violations'] if x not in issues)
    if not matches:
        issues.append(dict(kind='stale_generator_evidence'))
    if 'instruments' in evidence and spec.get('instruments') != evidence['instruments']:
        issues.append(dict(kind='stale_generator_instruments'))
    report['rule_evidence']['generator'] = evidence
    report['preference_costs'].extend(t for t in evidence['terms']
                                      if t.get('preference_id') == 'motion' or 'formal_rule' in t)
    report['status'] = 'failed' if issues else 'passed'
    return report


def _verify_timeline(score, spec, voices):
    validate_spec(spec)
    violations = conflicts(spec, score)
    totals = [voice[-1][1] for voice in voices]
    if len(set(totals)) > 1:
        violations.append({"kind": "ensemble_duration_mismatch", "voice_durations": [[x.numerator, x.denominator] for x in totals]})
    rule_violations, rule_evidence = verify_rules(score, spec)
    violations.extend(rule_violations)
    return totals, violations, rule_evidence


def _verify_base(score, spec, segments, quartet, cached, fresh):
    validate_score(score)
    voices = [_time_voice(v) for v in score["voices"]]
    totals, violations, rule_evidence = _verify_timeline(score, spec, voices)
    quartet = quartet or any(r.get('id') == 'quartet' for r in spec['rules'])
    if quartet:
        for vi, voice in enumerate(voices):
            for a, b, event in voice:
                if event['pitch'] is None:
                    violations.append(dict(kind='quartet_missing_part', voice=vi, event_id=event['id'], beat=str(a)))
                    break
    if quartet and len(voices) != 4:
        violations.append({"kind": "quartet_voice_count", "expected": 4, "actual": len(voices)})
    motive_return = []
    boundary_events = []
    if not segments:
        form_rule = next((rule for rule in spec.get("rules", []) if rule.get("id") == "form"), None)
        segments = form_rule.get("segments", []) if form_rule else []
    boundaries = []
    for segment in segments or []:
        begin, end = Fraction(*segment["start"]), Fraction(*segment["end"])
        if begin < 0 or end <= begin or (totals and end > min(totals)):
            violations.append({"kind": "invalid_segment", "segment": segment.get("id")}); continue
        boundaries.append({"segment": segment.get("id"), "start": [begin.numerator, begin.denominator], "end": [end.numerator, end.denominator]})
        if begin > 0:
            boundary_events.append({"segment": segment.get("id"), "at": [begin.numerator, begin.denominator],
                "voices": [{"voice": vi, "before": next((e for a, b, e in reversed(voice) if b == begin), None),
                            "after": next((e for a, b, e in voice if a == begin), None)} for vi, voice in enumerate(voices)]})
    if quartet and len(voices) == 4:
        return_segment = next((s for s in segments or [] if s.get("id") == "return"), None)
        if return_segment:
            return_start = Fraction(*return_segment["start"])
            source = next((m for m in spec.get("source_materials", []) if m.get("id") == "opening-motive"), None)
            motive_beats = (source.get("bars", [1, 2])[1] - source.get("bars", [1, 2])[0] + 1) * 4 if source else 8
            for vi, voice in enumerate(voices):
                first = [event for start, end, event in voice if start < motive_beats]
                returned = [event for start, end, event in voice if return_start <= start < return_start + motive_beats]
                same = [(e.get("pitch"), e["duration"]) for e in first] == [(e.get("pitch"), e["duration"]) for e in returned]
                motive_return.append({"voice": vi, "start": [return_start.numerator, return_start.denominator], "events": len(returned), "matches_opening": same})
                if not same:
                    violations.append({"kind": "motive_return_mismatch", "voice": vi, "return_start": [return_start.numerator, return_start.denominator]})
        for vi, voice in enumerate(voices):
            boundary_events.append({"section": "whole-work-ends", "voice": vi,
                "first": voice[0][2], "last": voice[-1][2], "first_start": [voice[0][0].numerator, voice[0][0].denominator],
                "last_end": [voice[-1][1].numerator, voice[-1][1].denominator]})
    if len(voices) >= 2:
        # Pairwise vertical dissonance report; intentionally diagnostic, not a universal hard rule.
        windows = []
        points = sorted({t for voice in voices for a, b, e in voice for t in (a, b)})
        indices = [0] * len(voices)
        for a, b in zip(points, points[1:]):
            active = []
            for vi, voice in enumerate(voices):
                while indices[vi] < len(voice) and voice[indices[vi]][1] <= a:
                    indices[vi] += 1
                if indices[vi] == len(voice):
                    continue
                x, y, event = voice[indices[vi]]
                if x <= a and b <= y and event.get('pitch'):
                    active.append((vi, _midi_pitch(event['pitch'])))
            key = (a,b,tuple(active))
            if key in cached:
                fresh[key] = cached[key]
            else:
                fresh[key] = [[vi, vj, p - q] for vi, p in active for vj, q in active if vi < vj]
            if len(active) >= 4:
                windows.append({"start": [a.numerator, a.denominator], "end": [b.numerator, b.denominator],
                                'voices': [vi for vi, _ in active], 'simultaneous_voice_count': len(active),
                                'pairs': fresh[key]})
                if quartet and spec.get('family') == 'quartet-32' and any(d <= 0 for _, _, d in windows[-1]['pairs']):
                    violations.append(dict(kind='quartet_crossing', beat=str(a), pairs=windows[-1]['pairs']))
        ensemble = {"method": "all-voice-common-time-window", "four_voice_windows": windows, "joint_choice_scope": "2/3 voices only; not used as quartet certificate"}
    else:
        ensemble = {"method": "pairwise-temporal-scan", "joint_choice_scope": "existing JointChoice covers the declared 2/3 voice theorem only"}
    return {"status": "failed" if violations else "passed", "violations": violations,
            "voice_duration": [[x.numerator, x.denominator] for x in totals], "boundaries": boundaries,
            "boundary_events": boundary_events, "motive_return": motive_return, "rule_evidence": rule_evidence,
            "ensemble_check": ensemble, "preference_costs": preference_cost(spec, score),
            "coverage": {"program_checked": ["event schema", "stable IDs", "locked values", "duration alignment", "segment bounds", "ensemble windows"],
                         "lean_proved": [], "unverified": ["tonal counterpoint, instrument playability, listening quality"]}}


def _midi_pitch(pitch: dict) -> int:
    return 12 * (pitch["octave"] + 1) + {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}[pitch["letter"]] + pitch["alter"]


def compose(project: dict, *, backend_name: str = 'rule', seed: int = 0, adapters: dict | None = None,
            count: int = 2, width: int = 4, timeout_ms: int = 2000,
            candidate_fn: Any = None) -> list[dict]:
    if min(count, width, timeout_ms) < 1:
        raise ValueError('candidate count, width and timeout_ms must be positive')
    base = current(project)
    candidates = []
    for i in range(count):
        backend = resolve_backend(backend_name, adapters)
        if candidate_fn is not None:
            backend = copy.copy(backend)
            backend.name, backend.version = 'custom', 'caller-supplied-v1'
        request = {"spec": copy.deepcopy(base["spec"]), "score": copy.deepcopy(base["score"]),
                   'parent_version': base['version_id'], 'writable': [], 'context': {}, 'seed': seed + i,
                   'budget': dict(width=width, timeout_ms=timeout_ms)}
        try:
            proposal = (candidate_fn(copy.deepcopy(request)) if candidate_fn is not None
                        else backend.propose(copy.deepcopy(request)))
            if not isinstance(proposal, dict):
                raise ValueError('candidate function must return a proposal mapping')
        except (TimeoutError, RuntimeError) as error:
            if not candidates or (not isinstance(error, TimeoutError) and 'budget exhausted' not in str(error)):
                raise
            for candidate in candidates:
                candidate['proposal']['search_stop'] = dict(kind='budget_exhausted', reason=str(error),
                    verified=len(candidates), requested=count, remaining=count-len(candidates))
            break
        score = proposal.get("patch", {}).get("score")
        if score is None: raise ValueError("backend returned no complete score candidate")
        validate_score(score)
        spec = proposal['patch'].get('spec', base['spec'])
        if candidate_fn is not None and spec != base['spec']:
            raise ValueError('custom candidate function cannot override the specification')
        if backend_name == 'llm' or (backend_name == 'probability' and backend.model is not None):
            expected = base['spec']
            if base['spec'].get('family') == 'quartet-32':
                expected = strings.settings(base['spec'],base['score']['voices'][0][:8])
            elif base['spec'].get('family') in repertoire.FAMILIES:
                chosen_seed = spec.get('generation_seed', request['seed'])
                if type(chosen_seed) is not int or chosen_seed not in range(request['seed'],request['seed']+width):
                    raise ValueError('out-of-domain seed')
                expected = repertoire.proposal({**request,'seed':chosen_seed},_pitch_from_midi,'rule')['patch']['spec']
            if 'spec' in proposal['patch'] and spec != expected:
                raise ValueError('external adapter cannot override the specification')
            spec = copy.deepcopy(expected)
        report = verify(score, spec)
        score_digest = digest(score)
        if report["status"] != "passed": raise ValueError("backend candidate failed verification: " + json.dumps(report["violations"]))
        terms = preference_cost(base["spec"], score)
        exact = _cost(terms)
        cost = _number(exact)
        candidates.append({'candidate_id': f'c{i + 1}', 'score': score, 'score_sha256': score_digest,
                           'input_sha256': digest(base), 'spec': spec, 'spec_sha256': digest(spec),
                           "backend": {"name": backend.name, "version": getattr(backend, "version", "1")}, "seed": seed + i,
                           "proposal": proposal, "verification": report, "preference_cost": cost,
                           "scoring_rules_sha256": digest({"preferences": base["spec"]["controls"]["preferences"], "rules": base["spec"].get("rules", [])}),
                           "information_bits": proposal.get("information_bits")})
    candidates.sort(key=_ranking_key)
    for rank, candidate in enumerate(candidates, 1): candidate["rank"] = rank
    return candidates


def search_domain(spec: dict, domain: list[dict], *, limit: int | None = None) -> dict:
    if limit is not None and (type(limit) is not int or limit < 0):
        raise ValueError('nonnegative enumeration limit required')
    scores = copy.deepcopy(domain)
    rows = []
    best, tied = None, []
    for index,score in enumerate(scores[:limit]):
        if any('id' not in event for voice in score['voices'] for event in voice):
            raise ValueError('domain requires stable event IDs')
        report = verify(score,spec)
        cost = _cost(report['preference_costs'])
        rows.append(dict(index=index, score_sha256=digest(score), violations=report['violations'],
                         terms=report['preference_costs'], exact_cost=[cost.numerator,cost.denominator]))
        if report['violations']:
            continue
        if best is None or cost < best:
            best, tied = cost, [index]
        elif cost == best:
            tied.append(index)
    remaining = len(scores)-len(rows)
    status = 'budget_exhausted' if remaining else 'optimal_in_domain' if tied else 'infeasible_in_domain'
    return dict(status=status, evidence='python_enumeration', spec_sha256=digest(spec), domain_sha256=digest(scores),
                rows=rows, best_explored=tied, remaining=remaining, feasible=any(not r['violations'] for r in rows))


def _choose_voicing(request, backend):
    spec, budget = request['spec'], request['budget']
    domain = spec['voicing_domain']
    if not isinstance(domain,list) or not domain:
        raise ValueError('voicing_domain requires a nonempty list of pitch assignments')
    scores = []
    for assignment in domain[:budget['width']]:
        score = copy.deepcopy(request['score'])
        events = score_events(score)
        if not isinstance(assignment,dict) or not assignment.keys() <= events.keys():
            raise ValueError('invalid voicing event IDs')
        for eid, pitch in assignment.items():
            events[eid][2]['pitch'] = _pitch_from_midi(pitch) if type(pitch) is int else copy.deepcopy(pitch)
        scores.append(score)
    result = search_domain(spec, scores)
    result['remaining'] = len(domain)-len(scores)
    if result['remaining']:
        result['status'] = 'budget_exhausted'
    if not result['feasible']:
        raise ValueError(json.dumps(result))
    indices = [row['index'] for row in result['rows'] if not row['violations']]
    costs = {i:rational(result['rows'][i]['exact_cost']) for i in indices}
    chosen = result['best_explored'][0]
    params = dict(budget=budget,domain=result['rows'],seed=request['seed'])
    proposal = dict(parameters=params,search=result)
    if backend == 'probability':
        import random
        weights = [1/(1+costs[i]) for i in indices]
        chosen = random.Random(request['seed']).choices(indices, weights=weights)[0]
        probability = float(weights[indices.index(chosen)]/sum(weights))
        proposal.update(conditional_probability=probability,information_bits=-math.log2(probability))
    elif backend == 'constraint':
        if 'replay_solver' in request:
            params['solver'] = request['replay_solver']
        else:
            import z3
            params['solver'] = z3.get_version_string()
            optimizer = z3.Optimize()
            optimizer.set(timeout=budget['timeout_ms'])
            variable = z3.Int('voicing')
            optimizer.add(z3.Or(*[variable==i for i in indices]))
            optimizer.minimize(z3.Sum([z3.If(variable==i,z3.RealVal(str(costs[i])),0) for i in indices]))
            optimizer.minimize(variable)
            if optimizer.check()!=z3.sat or optimizer.model().eval(variable).as_long()!=chosen:
                raise RuntimeError('budget exhausted or unconfirmed voicing optimum')
    proposal.update(chosen=chosen,patch=dict(score=scores[chosen]))
    return proposal


def _ranking_key(candidate):
    return (_cost(candidate['verification']['preference_costs']), candidate['information_bits'] or 0, candidate['score_sha256'])


def _check_decisions(parent, item, decision):
    name = item['backend']['name']
    if name == 'custom':
        if 'optimality_scope' in decision:
            raise ValueError('custom candidate function has no certified optimum')
        return
    backend = resolve_backend(name)
    if name == 'llm' or (name == 'probability' and item['backend']['version'] not in ('empirical-interval-v1','weighted-voicing-v1')):
        if 'optimality_scope' in decision:
            raise ValueError('external decision has no certified optimum')
        return
    params = decision.get('parameters', {})
    budget = params.get('budget', {})
    if name in ('constraint','probability') or parent['spec'].get('family') == 'quartet-32':
        if any(type(budget.get(k)) is not int or budget[k] < 1 for k in ('width','timeout_ms')):
            raise ValueError('invalid decision budget')
    request = dict(spec=parent['spec'], score=parent['score'], seed=item['seed'], budget=budget)
    if name == 'constraint':
        solver = params.get('solver')
        if not isinstance(solver,str) or not re.fullmatch(r'\d+(?:\.\d+)+', solver):
            raise ValueError('missing decision solver version')
        expected_width = min(budget['width'],len(parent['spec']['voicing_domain'])) if 'voicing_domain' in parent['spec'] else budget['width']
        if parent['spec'].get('family') != 'quartet-32' and len(params.get('domain',[])) != expected_width:
            raise ValueError('invalid decision domain width')
        request['replay_solver'] = solver
    expected = backend.propose(request)
    patch = expected.pop('patch')
    actual = {k:v for k,v in decision.items() if k not in ('patch','search_stop')}
    if (canonical(actual) != canonical(expected) or patch['score'] != item['score']
            or patch.get('spec',parent['spec']) != item['spec'] or item['backend']['version'] != backend.version):
        raise ValueError('backend decision does not reproduce candidate or objective')


def validate_candidates(parent: dict, candidates: list[dict]) -> None:
    if not candidates or len({c['candidate_id'] for c in candidates}) != len(candidates):
        raise ValueError('empty or duplicate candidates')
    base = parent['spec']
    scoring = digest(dict(preferences=base['controls']['preferences'],rules=base['rules']))
    if candidates != sorted(candidates,key=_ranking_key):
        raise ValueError('invalid candidate order')
    for rank, item in enumerate(candidates,1):
        if item['rank'] != rank or item['scoring_rules_sha256'] != scoring or item['input_sha256'] != digest(parent):
            raise ValueError('invalid candidate rank, scoring rules or parent')
        expected = base
        if base.get('family') == 'quartet-32':
            expected = strings.settings(base,parent['score']['voices'][0][:8])
        elif base.get('family') in repertoire.FAMILIES:
            generation_seed = item['spec'].get('generation_seed')
            if type(generation_seed) is not int:
                raise ValueError('missing generation seed')
            expected = repertoire.proposal(dict(spec=base,seed=generation_seed),_pitch_from_midi,'rule')['patch']['spec']
        if item['spec'] != expected:
            raise ValueError('candidate specification does not match parent')
        if any(item[key + '_sha256'] != digest(item[key]) for key in ('score','spec')):
            raise ValueError('altered candidate')
        report = verify(item['score'],item['spec'])
        if item['verification'] != report or report['violations']:
            raise ValueError('stale verification')
        if item['preference_cost'] != _number(_cost(report['preference_costs'])):
            raise ValueError('invalid candidate cost')
        proposal = item.get('proposal',item.get('decisions',{}))
        _check_decisions(parent,item,proposal)
        probability = proposal.get('conditional_probability')
        if probability is not None and (not isinstance(probability,(int,float)) or not 0 < probability <= 1):
            raise ValueError('invalid decision probability')
        if item['information_bits'] != (-math.log2(probability) if probability is not None else None):
            raise ValueError('invalid candidate information')


def select(project: dict, candidates: list[dict], candidate_id: str, *, operation: str = 'compose') -> dict:
    parent = current(project)
    chosen = next((c for c in candidates if c['candidate_id'] == candidate_id), None)
    if not chosen or any(c['input_sha256'] != digest(parent) for c in candidates):
        raise ValueError('unknown candidate or stale parent')
    validate_candidates(parent,candidates)
    report = chosen['verification']
    record = dict(kind=operation, selected=candidate_id, comparison=compare(candidates,candidate_id), verification=report,
                  candidates=[{k: v for k, v in c.items() if k not in ('verification', 'proposal')} |
                              dict(decisions={k: v for k, v in c['proposal'].items() if k != 'patch'}) for c in candidates])
    return append_version(project, chosen['score'], chosen['spec'], record, parent['version_id'])


def fix_voice(project: dict, voice_index: int, *, properties: tuple[str, ...] = ('pitch', 'duration')) -> dict:
    parent = current(project)
    if type(voice_index) is not int or not 0 <= voice_index < len(parent['score']['voices']):
        raise ValueError('voice index is out of range')
    if not properties or set(properties) - {'pitch', 'duration', 'tie', 'articulation', 'velocity'}:
        raise ValueError('unsupported fixed voice properties')
    spec = copy.deepcopy(parent['spec'])
    for start, _, event in _time_voice(parent['score']['voices'][voice_index]):
        spec['controls']['locked'].append(dict(
            id=f'fixed-v{voice_index}-{event["id"]}', target=dict(event_id=event['id'], voice=voice_index,
                start=[start.numerator, start.denominator]),
            properties={key: copy.deepcopy(event[key]) for key in properties if key in event},
            source=dict(kind='fixed-voice', version=1)))
    report = verify(parent['score'], spec)
    if report['violations']:
        raise ValueError(json.dumps(report['violations'], ensure_ascii=False))
    return append_version(project, parent['score'], spec,
                          dict(kind='fix-voice', voice=voice_index, properties=list(properties), verification=report),
                          parent['version_id'])


def continue_piece(project: dict, *, backend_name: str = 'rule', seed: int = 0, count: int = 2,
                   width: int = 4, timeout_ms: int = 2000, candidate_id: str = 'c1', adapters: dict | None = None) -> dict:
    prefix = current(project)['score']['voices']
    candidates = compose(project, backend_name=backend_name, seed=seed, count=count, width=width, timeout_ms=timeout_ms, adapters=adapters)
    for c in candidates:
        voices = c['score']['voices']
        if len(voices) < len(prefix) or any(voices[i][:len(v)] != v for i, v in enumerate(prefix)):
            raise ValueError('continuation changed the locked prefix')
    return select(project, candidates, candidate_id, operation='continue_piece')


def _fit_voice_to_range(vi, voice, bounds, locked):
    low, high = bounds
    if type(low) is not int or type(high) is not int or not 0 <= low <= high <= 127:
        raise ValueError(f'invalid instrument range: {bounds}')
    notes = [(index, event, _midi_pitch(event['pitch'])) for index, event in enumerate(voice) if event.get('pitch')]
    domains = []
    for index, event, original in notes:
        if event['id'] in locked:
            choices = [original] if low <= original <= high else []
        else:
            choices = [pitch for pitch in range(low, high + 1) if (pitch - original) % 12 == 0]
        if not choices:
            raise ValueError(json.dumps([dict(kind='instrument_range_violation', rule_id='instrument-range',
                voice=vi, event=index, id=event['id'], midi=original, range=bounds,
                source=locked.get(event['id']))],ensure_ascii=False))
        domains.append(choices)
    if not notes:
        return copy.deepcopy(voice), []
    states = {pitch: (abs(pitch - notes[0][2]), 0, (pitch,)) for pitch in domains[0]}
    for i in range(1, len(notes)):
        original = notes[i][2]
        next_states = {}
        for pitch in domains[i]:
            options = [(cost + abs(pitch - original), motion + abs(pitch - prior), path + (pitch,))
                       for prior, (cost, motion, path) in states.items()]
            next_states[pitch] = min(options)
        states = next_states
    selected = min(states.values())[2]
    result = copy.deepcopy(voice)
    changes = []
    for (index, event, original), pitch in zip(notes, selected):
        if pitch == original:
            continue
        result[index]['pitch'] = _pitch_from_midi(pitch)
        changes.append(dict(event_id=event['id'], from_midi=original, to_midi=pitch))
    return result, changes


def arrange(project: dict, parts: list[dict] | str, *, backtrack: bool = True) -> dict:
    parent = current(project)
    spec, score = copy.deepcopy((parent['spec'], parent['score']))
    if parts == 'orchestra':
        mapping = repertoire.orchestrate(score, spec, _pitch_from_midi)
        report = verify(score, spec)
        if report['violations']:
            raise ValueError(json.dumps(report['violations']))
        return append_version(project, score, spec, dict(kind='orchestrate', verification=report,
                              voice_map=mapping), parent['version_id'])
    if len(parts) != len(score['voices']):
        raise ValueError('arrangement requires one part per voice')
    spec['instruments'] = copy.deepcopy(parts)
    ranges = {str(i): p['range'] for i, p in enumerate(parts)}
    changes = []
    if backtrack:
        locked = {item['target']['event_id']:item['source'] for item in spec['controls']['locked']
                  if 'pitch' in item.get('properties',item)}
        for rule in spec['rules']:
            if rule['id']=='movement-themes':
                indices = set(rule['cadences'])
                for start in rule['entries']:
                    indices.update(range(start,start+len(rule['theme'])))
                for index in indices:
                    locked.setdefault(score['voices'][0][index]['id'],dict(rule=rule['id'],beat=index))
            if rule['id']=='harmonic-layout':
                for index,slot in enumerate(rule['slots']):
                    event = score['voices'][slot['voice']][index]
                    locked.setdefault(event['id'],dict(rule=rule['id'],source_id=slot['source_id']))
        for vi, voice in enumerate(score['voices']):
            score['voices'][vi], moved = _fit_voice_to_range(vi, voice, ranges[str(vi)], locked)
            changes.extend(dict(voice=vi, **change) for change in moved)
    spec['rules'] = [r for r in spec['rules'] if r['id'] != 'instrument-range']
    spec['rules'].append(dict(id='instrument-range', ranges=ranges))
    report = verify(score, spec)
    if report['violations']:
        raise ValueError(json.dumps(report['violations'], ensure_ascii=False))
    return append_version(project, score, spec, dict(kind='arrange', verification=report,
                          register_changes=changes, voice_map=list(range(len(parts)))), parent['version_id'])


def rewrite_middle(project: dict) -> dict:
    parent = current(project)
    spec, score = copy.deepcopy((parent['spec'], parent['score']))
    if spec.get('family') != 'quartet-32':
        raise ValueError('requires generated quartet')
    strings.invert(score, spec)
    windows = [dict(voice=vi, start=[32,1], end=[96,1]) for vi in range(4)]
    return _commit_variant(project, parent, score, spec, windows, 'inversion-imitation')


def revise(project: dict, control: str) -> dict:
    parent = current(project)
    spec, score = copy.deepcopy((parent['spec'], parent['score']))
    windows = repertoire.variant(score, spec, control, _pitch_from_midi)
    spec['source_materials'][0]['data'] = copy.deepcopy(spec['material'])
    return _commit_variant(project, parent, score, spec, windows, control)


def _commit_variant(project, parent, score, spec, windows, operation):
    known = {lock['target']['event_id'] for lock in spec['controls']['locked'] if 'start' in lock['target']
             and 'voice' in lock['target'] and 'id' in lock.get('properties', {})}
    for vi, line in enumerate(parent['score']['voices']):
        for a, b, event in _time_voice(line):
            if event['id'] in known or any(w['voice'] == vi and rational(w['start']) <= a < b <= rational(w['end']) for w in windows):
                continue
            spec['controls']['locked'].append(dict(id='keep-' + event['id'],
                target=dict(event_id=event['id'], voice=vi, start=[a.numerator,a.denominator]),
                properties=copy.deepcopy(event), source=dict(kind='revision', parent=parent['version_id'])))
    return rewrite(project, score, writable=windows, spec=spec, operation=operation)


def generate(family: str = 'custom', *, material: dict | None = None, spec: dict | None = None, seed: int = 0,
             backend_name: str = 'rule', count: int = 2, candidate_id: str = 'c1', width: int = 4,
             timeout_ms: int = 2000, adapters: dict | None = None, candidate_fn: Any = None) -> dict:
    family = {'cross-tradition':'mode', 'media':'game'}.get(family, family)
    if spec is not None:
        validate_spec(spec)
        if spec.get('family',family) != family:
            raise ValueError('incompatible generation family')
        spec = copy.deepcopy(spec)
        spec.setdefault('rules',[])
        for name, default in [('tempo',96), ('meter',[4,4])]:
            explicit = [i['value'] for i in spec['controls']['hard'] if i.get('kind') == name]
            saved = [r['value'] for r in spec['rules'] if r['id'] == name]
            if saved and explicit and saved[0] != explicit[0]:
                raise ValueError('specification and hard constraint disagree: ' + name)
            if not saved:
                spec['rules'].append(dict(id=name,value=explicit[0] if explicit else default))
                if not explicit and family != 'quartet-32':
                    spec['controls']['defaults'].append(dict(id=family+'-'+name,kind=name,value=default,
                                                           source=dict(kind='family',version=1)))
    if family not in repertoire.FAMILIES | {'quartet-32'}:
        if spec and any(r.get('id')=='harmonic-layout' for r in spec['rules']):
            themes = [m['events'] for m in spec.get('source_materials',[]) if m.get('id')=='theme']
            if len(themes)!=1:
                raise ValueError('expected one frozen layout theme')
            frozen = dict(version=1,voices=themes)
            if material is not None and material != frozen:
                raise ValueError('material differs from frozen layout theme')
            material = frozen
        if material is None:
            raise ValueError('custom generation requires ScoreData material; use build_score for arbitrary voices')
        validate_score(material)
        source = copy.deepcopy(material)
        score_events(source)
        project_spec = copy.deepcopy(spec or empty_spec())
        project_spec['family'] = family
        project = new_project(family, source, project_spec, dict(family=family, listening_review='not performed'))
        candidates = compose(project, backend_name=backend_name, seed=seed, count=count, width=width,
                             timeout_ms=timeout_ms, adapters=adapters, candidate_fn=candidate_fn)
        select(project, candidates, candidate_id)
        return project
    if family != 'quartet-32':
        defaults = json.loads(Path(__file__).with_name('materials.json').read_text(encoding='utf-8'))
        if material and 'voices' in material:
            validate_score(material)
        data = repertoire.inputs(family, material or {}, defaults)
        notes = data['theme']
        if family == 'mode':
            notes = [62 + step for step in data['route']]
        if family == 'serial':
            notes = [60 + pc for pc in data['row']]
        if material and 'voices' in material:
            source = copy.deepcopy(material)
        else:
            source = dict(version=1, voices=[[dict(id=f'input-{i}', pitch=_pitch_from_midi(key), duration=[1,1])
                                             for i, key in enumerate(notes)]])
        score_events(source)
        data['source_ids'] = [e['id'] for e in source['voices'][0]]
        spec = copy.deepcopy(spec or prepare('4/4 拍，96 BPM'))
        spec.update(family=family, material=data)
        project = new_project(family, source, spec, dict(family=family, listening_review='not performed'))
        candidates = compose(project, backend_name=backend_name, seed=seed, count=count, width=width, timeout_ms=timeout_ms, adapters=adapters)
        select(project, candidates, candidate_id)
        return project
    if material is None:
        keys = json.loads(Path(__file__).with_name('materials.json').read_text(encoding='utf-8'))['theme']
        material = dict(version=1, voices=[[dict(id=f'input-{i}', pitch=_pitch_from_midi(key), duration=[1,1])
                                             for i, key in enumerate(keys)]])
    material = copy.deepcopy(material)
    score_events(material)
    spec = copy.deepcopy(spec or prepare('D 大调弦乐四重奏，4/4 拍，32 小节，96 BPM'))
    spec['family'] = family
    project = new_project(family, material, spec, dict(family=family, listening_review='not performed'))
    continue_piece(project, backend_name=backend_name, seed=seed, count=count, candidate_id=candidate_id,
                   width=width, timeout_ms=timeout_ms, adapters=adapters)
    return project


def transform_score(score: dict, transform: Any, *, context: dict | None = None) -> dict:
    """Apply an explicitly supplied pure transform and validate its ScoreData result."""
    if not callable(transform):
        raise ValueError('transform must be callable')
    result = transform(copy.deepcopy(score), copy.deepcopy(context or {}))
    if not isinstance(result, dict):
        raise ValueError('transform must return ScoreData')
    validate_score(result)
    score_events(result)
    return result


def rewrite_with_transform(project: dict, transform: Any, *, writable: list[dict],
                           context: dict | None = None, spec: dict | None = None,
                           operation: str = 'transform') -> dict:
    parent = current(project)
    score = transform_score(parent['score'], transform, context=context)
    return rewrite(project, score, writable=writable, spec=spec, operation=operation)


def rewrite(project: dict, score: dict, *, writable: list[dict], spec: dict | None = None, operation: str = 'rewrite') -> dict:
    parent = current(project)
    validate_score(score)
    before = parent["score"]
    score_events(before)
    score_events(score)
    def positions(piece):
        return {e['id']: (vi, start, end, e) for vi, voice in enumerate(piece['voices'])
                for start, end, e in _time_voice(voice)}
    left, right = positions(before), positions(score)
    changed = {eid for eid in left.keys() | right.keys() if left.get(eid) != right.get(eid)}
    def permitted(key, row):
        return any(s.get('event_id') == key or (s.get('voice') == row[0] and
                   rational(s['start']) <= row[1] < row[2] <= rational(s['end'])) for s in writable)
    outside = {key for key in changed for table in (left, right)
               if key in table and not permitted(key, table[key])}
    if outside:
        raise ValueError(f"rewrite changed out-of-scope events: {sorted(outside)}")
    actual_spec = copy.deepcopy(spec or parent['spec'])
    validate_spec(actual_spec)
    if actual_spec.get('family') != parent['spec'].get('family'):
        raise ValueError('rewrite cannot change the composition family')
    for group in ('locked','hard'):
        if any(item not in actual_spec['controls'][group] for item in parent['spec']['controls'][group]):
            raise ValueError('rewrite removed a parent constraint: ' + group)
    incremental = verify_incremental(parent, score, actual_spec)
    report = incremental['report']
    if report["status"] != "passed": raise ValueError("rewritten score failed verification: " + json.dumps(report["violations"]))
    changed_boundaries = []
    for boundary in report["boundary_events"]:
        boundary_ids = {event.get("id") for event in boundary.get("voices", []) for event in (event.get("before"), event.get("after")) if event}
        boundary_ids.update(event.get("id") for field in ("first", "last") if (event := boundary.get(field)))
        if boundary_ids & changed: changed_boundaries.append({"boundary": boundary.get("at", boundary.get("section")), "event_ids": sorted(boundary_ids & changed)})
    dependencies = sorted(changed | {eid for boundary in changed_boundaries for eid in boundary["event_ids"]})
    origin = parent['operation'].get('origin_decisions')
    if origin is None and 'selected' in parent['operation']:
        selected = next(c for c in parent['operation']['candidates'] if c['candidate_id'] == parent['operation']['selected'])
        origin = dict(version_id=parent['version_id'], selected=selected['candidate_id'],
                      backend=selected['backend'], parameters=selected['decisions'].get('parameters',{}))
    return append_version(project, score, actual_spec,
        {'origin_decisions': origin,
         "kind": operation, "writable": writable, "changed_event_ids": sorted(changed),
         'incremental': incremental['dependencies'],
         "dependencies": dependencies, "verification": report, "changed_boundaries": changed_boundaries}, parent["version_id"])


def compare(candidates: list[dict], selected: str | None = None) -> dict:
    if not candidates:
        raise ValueError('no candidates to compare')
    if len({(c['input_sha256'], c['scoring_rules_sha256']) for c in candidates}) != 1:
        raise ValueError('different inputs or scoring rules')
    best = min(candidates,key=_ranking_key)
    def positions(item):
        return {e['id']:(vi,a,b,e) for vi,line in enumerate(item['score']['voices']) for a,b,e in _time_voice(line)}
    reference = positions(best)
    rows = []
    for c in candidates:
        actual = positions(c)
        changed = sorted(k for k in reference.keys() | actual.keys() if reference.get(k) != actual.get(k))
        rows.append(dict(id=c['candidate_id'],rank=c['rank'],score_sha256=c['score_sha256'],
                         preference_cost=c['preference_cost'],terms=c['verification']['preference_costs'],
                         information_bits=c['information_bits'],backend=c['backend'],
                         verification=c['verification']['status'],changed_from_best=changed))
    return dict(candidates=rows, ranking_scope='provided candidates only', same_scoring_rules=True,
                tie_break=['information_bits','score_sha256'], recommended=best['candidate_id'],
                tied_preference=[c['candidate_id'] for c in candidates if _ranking_key(c)[0] == _ranking_key(best)[0]],
                selected=selected or best['candidate_id'])


def explain(version: dict, event_id_query: str | None = None) -> dict:
    score = version["score"]
    index = score_events(score)
    if event_id_query:
        if event_id_query not in index: raise ValueError(f"unknown event id: {event_id_query}")
        vi, ei, event = index[event_id_query]
        spec, op = version['spec'], version['operation']
        rules = {r['id']:r for r in spec['rules']}
        start, end, _ = _time_voice(score['voices'][vi])[ei]
        width = 4*rational(rules.get('meter',{}).get('value',[4,4]))
        section = next((s['id'] for s in rules.get('form',{}).get('segments',[])
                        if rational(s['start']) <= start < rational(s['end'])),None)
        source = event.get('source')
        source_id = source.get('event_id') if isinstance(source,dict) else None
        origin = op.get('origin_decisions') or {}
        chosen = next((x for x in op.get('candidates',[]) if x['candidate_id']==op.get('selected')), {})
        parameters = origin.get('parameters',chosen.get('decisions',{}).get('parameters',{}))
        blocks = parameters.get('generation',parameters).get('decisions',[])
        decision = next((block for block in blocks if block['offset'] <= start < block['offset']+8),None)
        return dict(version_id=version['version_id'],event=event,voice=vi,index=ei,
                    generation_record=op, original_decision=decision,
                    analysis=dict(section=section, bar=int(start//width)+1, start=str(start),end=str(end),
                                  source_event=index[source_id][2] if source_id in index else None,
                                  changed_in_revision=event_id_query in op.get('changed_event_ids',[]),
                                  bindings=[item['id'] for group in ('hard','locked') for item in spec['controls'][group]
                                            if item.get('target',{}).get('event_id')==event_id_query]))
    return {"version_id": version["version_id"], "operation": version["operation"], "score_sha256": version["score_sha256"],
            "spec_sha256": version["spec_sha256"], "verification": version["operation"].get("verification", "not stored")}


def explain_event(version: dict, event_id_query: str) -> dict:
    if not event_id_query:
        raise ValueError('brief explanation requires an event ID')
    detail = explain(version,event_id_query)
    analysis, event = detail['analysis'],detail['event']
    source = event.get('source') or {}
    op = detail['generation_record']
    origin = op.get('origin_decisions') or op
    vi = detail['voice']
    instrument = instruments(version)[vi].get('name',f'Voice {vi+1}')
    text = f"第 {analysis['bar']} 小节，{instrument}，第 {analysis['start']} 拍起。"
    if isinstance(source,dict) and source.get('event_id'):
        text += f"材料来源：{source['event_id']}。"
        if source.get('transform')=='diatonic-inversion':
            text += f"以 {source['axis']} 为轴作调内倒影，移位 {source['octaves']} 个八度，延迟 {source['delay_beats']} 拍。"
    selection = dict(version=origin.get('version_id',version['version_id']),candidate=origin.get('selected'))
    block = detail['original_decision']
    if block:
        chosen = block['domain'][block['choice']]
        selection.update(offset=block['offset'],objective=block['objective'],choice=block['choice'],
                         motion=chosen['motion'], alternatives=[dict(valid=r['valid'],motion=r['motion'])
                                                                for r in block['domain']])
        text += f"原版第 {block['offset']} 拍起的八拍段选择方案 {block['choice']}，声部移动总量 {chosen['motion']} 级。"
    return dict(summary=text,event=event_id_query,version=version['version_id'],operation=op['kind'],
                analysis=analysis,source=source,original_selection=selection,listening='unreviewed')


def certificate_bundle(project: dict, version_id: str | None = None) -> dict:
    version = current(project, version_id)
    final_score = version["score"]
    event_manifest = []
    for vi, voice in enumerate(final_score["voices"]):
        cursor = Fraction(0)
        for ei, event in enumerate(voice):
            event_manifest.append({"id": event["id"], "voice": vi, "index": ei, "start": [cursor.numerator, cursor.denominator],
                                  "duration": event["duration"], "pitch": event["pitch"]})
            cursor += rational(event["duration"])
    # This is a frozen certificate input. Lean replay is delegated to the designated remote runner.
    score_data = {"version": 1, "voices": [[{"pitch": event["pitch"], "duration": event["duration"]} for event in voice]
                                      for voice in final_score["voices"]]}
    lean_source = generate_lean_certificate(project, version['version_id'])
    declarations = re.findall(r'^theorem ([A-Za-z0-9_]+)', lean_source, re.MULTILINE)
    return {'format':'musiclib.composer.certificate-input', 'format_version':1,'project_id':project['project_id'],
            'lean_source_sha256':hashlib.sha256(lean_source.encode()).hexdigest(),
            'declarations':['ComposerProof.'+name for name in declarations],
            "version_id": version["version_id"], "score_sha256": digest(final_score), "spec_sha256": digest(version["spec"]),
            "event_manifest": event_manifest, "score_data": score_data,
            "propositions": ["ScoreData v1 decodes to a non-empty Lean score"],
            "lean_command": "python Services/Composer/extract_score_data.py certificate.json _out/score-data.json && lake env lean --error=hasSorry --run Services/Composer/Replay.lean _out/score-data.json",
            "axiom_audit_command": "lake env lean --run scripts/audit_axioms.lean Services.IO.ScoreData",
            "status": "frozen ScoreData replay input generated; Lean execution pending"}


def safe_lean_identifier(value: str) -> str:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", value): raise ValueError("unsafe Lean identifier")
    return value


def lean_score_literal(score: dict) -> str:
    validate_score(score)
    voices = []
    for voice in score["voices"]:
        events = []
        for event in voice:
            pitch = event["pitch"]
            n, d = event["duration"]
            duration = f"NNRat.divNat {n} {d}"
            if pitch is None:
                events.append(f".rest ({duration})")
            else:
                letter = safe_lean_identifier(pitch["letter"])
                events.append(f".note ⟨.{letter}, {pitch['alter']}, {pitch['octave']}⟩ ({duration})")
        voices.append("⟨[" + ", ".join(events) + "]⟩")
    return "⟨[" + ", ".join(voices) + "]⟩"


def generate_lean_certificate(project: dict, version_id: str | None = None) -> str:
    version = current(project, version_id)
    score = version["score"]
    if verify(score, version['spec'])['status'] != 'passed':
        raise ValueError('cannot certify an invalid score')
    total = sum((rational(e['duration']) for e in score['voices'][0]), Fraction(0))
    has_parallel_rule = any(r.get('id') == 'parallel-perfect' for r in version['spec']['rules'])
    imports = ['import Services.IO.ScoreData']
    opens = ['open Musiclib.Core Musiclib.ScoreIO']
    if has_parallel_rule:
        imports.append('import Services.Validation.Check')
        opens.append('open Musiclib.Syntax Musiclib.Syntax.Counterpoint')
    lines = [*imports, *opens, 'namespace ComposerProof',
             'set_option maxRecDepth 8192', 'set_option maxHeartbeats 12000000',
             f'def certifiedScore : Score := {lean_score_literal(score)}',
             f'def beats : Duration := NNRat.divNat {total.numerator} {total.denominator}',
             'def tracks := certifiedScore.voices.map Voice.events',
             f'theorem structure_ok : tracks.length = {len(score["voices"])} ∧',
             '    tracks.all (fun xs ↦ !xs.isEmpty && decide (Voice.elapsed xs = beats)) = true := by decide +kernel',
             'theorem round_trip : (ScoreData.encode certifiedScore).decode = .ok certifiedScore :=',
             '  ScoreData.decode_encode certifiedScore']
    if any(r['id'] == 'quartet' for r in version['spec']['rules']):
        source = version['spec']['source_materials'][0]
        reference = source.get('events') or source['theme']
        literal = lean_score_literal(dict(version=1, voices=[reference]))
        lines += [f'def theme : Score := {literal}',
                  'theorem quartet : tracks.length = 4 ∧ beats = 128 ∧',
                  '    (tracks.take 1).map (List.take 8) = theme.voices.map Voice.events ∧',
                  '    tracks.all (fun xs ↦ decide (xs.length = 128) &&',
                  '      decide (xs.take 8 = (xs.drop 96).take 8) &&',
                  '      xs.all (fun e ↦ match e with | .note _ d => decide (d = 1) | .rest _ => false)) = true := by decide +kernel']
    if has_parallel_rule:
        if __package__:
            from . import parallel_proof
        else:
            import parallel_proof
        rule = next(r for r in version['spec']['rules'] if r['id']=='parallel-perfect')
        weight = _parallel_weight(rule)
        lines.extend(parallel_proof.declarations(score,_parallel_perfect(score),weight))
    witnesses = []
    rules = {r['id']:r for r in version['spec']['rules']}
    def expect(voice, start, keys, durations, label):
        if type(start) is not int or start < 0:
            raise ValueError('expected a natural number event offset')
        events = [dict(pitch=_pitch_from_midi(k) if k is not None else None,duration=d)
                  for k,d in zip(keys,durations,strict=True)]
        witnesses.append((voice, start, events, label))
    if 'harmonic-layout' in rules:
        slots = rules['harmonic-layout']['slots']
        start = 0
        while start < len(slots):
            first = slots[start]
            end = start + 1
            while end < len(slots) and slots[end]['section'] == first['section'] and slots[end]['voice'] == first['voice']:
                end += 1
            reference = [dict(pitch=s['pitch'],duration=s['duration']) for s in slots[start:end]]
            witnesses.append((first['voice'], start, reference, 'layout_theme'))
            start = end
    if rules.get('quartet',{}).get('inversion'):
        degrees = strings.degrees(version['spec']['source_materials'][0]['events'])
        for entry in range(32,96,16):
            for vi,delay,axis,role in [(2,0,-7,'viola_inversion'),(0,8,7,'violin_imitation')]:
                start = entry + delay
                # Beat 95 is reserved for the connection to the reprise.
                events = [dict(pitch=strings.pitch(axis-degree),duration=[1,1])
                          for degree in degrees[:95-start]]
                witnesses.append((vi,start,events,f'{role}_{start}'))
    if 'movement-themes' in rules:
        rule = rules['movement-themes']
        for start in rule['entries']:
            expect(0,start,rule['theme'] if start in rule['returns'] else rule['theme'][::-1],[[1,1]]*8,'movement')
    if 'band' in rules:
        rule = rules['band']
        for start in rule['entries']:
            expect(0,start,rule['melody'],[[1,1]]*8,'chorus')
    if 'bhupali' in rules:
        rule = rules['bhupali']
        degrees = repertoire.cycle_degrees(rule)
        for start in range(0,4*len(degrees),len(degrees)):
            expect(0,start,[rule['tonic']+d for d in degrees],rules['rhythm-cycle']['durations'],'cycle')
    if 'row-groups' in rules:
        rule = rules['row-groups']
        row = version['spec']['material']['row']
        width = rule['width']
        for i, transform in enumerate(rule['transforms']):
            start = 12*i
            form = repertoire.row_form(row,transform)
            for vi in (0,1):
                keys = [60 - 12*vi + pc if ((start+j)//width)%2 == vi else None
                        for j,pc in enumerate(form)]
                expect(vi,start,keys,[[1,1]]*12,f'serial_{transform}_voice{vi+1}_group{width}')
    if 'cue-timing' in rules and 'theme' in rules['cue-timing']:
        rule = rules['cue-timing']
        for cue in rule['cues']:
            expect(0,cue['beat'],rule['theme'],[[1,1]]*8,'cue')
    if 'transition-edges' in rules and 'tonic' in rules['transition-edges']:
        rule = rules['transition-edges']
        for region in rule['sections']:
            for start in (int(rational(region['start'])),int(rational(region['end']))-1):
                expect(0,start,[rule['tonic']],[[1,1]],'tonic')
    for i,(vi,start,reference,label) in enumerate(witnesses):
        literal = lean_score_literal(dict(version=1,voices=[reference]))
        lines += [f'def reference{i} : Score := {literal}',
                  f'theorem material_{i}_{label} :',
                  f'    ((tracks.drop {vi}).take 1).map (fun xs ↦ (xs.drop {start}).take {len(reference)}) =',
                  f'    reference{i}.voices.map Voice.events := by decide +kernel']
    return '\n'.join([*lines, 'end ComposerProof', ''])


def replay_bundle(bundle: dict, project: dict) -> dict:
    version = current(project, bundle.get("version_id"))
    if bundle.get("format") != "musiclib.composer.certificate-input" or bundle.get("format_version") != 1:
        raise ValueError("unsupported certificate bundle")
    if bundle.get("project_id") != project["project_id"] or bundle.get("score_sha256") != digest(version["score"]) or bundle.get("spec_sha256") != digest(version["spec"]):
        raise ValueError("stale or cross-project certificate evidence")
    expected = certificate_bundle(project, version["version_id"])
    if version['version_id'] != project['current'] or canonical(bundle) != canonical(expected):
        raise ValueError('stale or altered certificate: frozen data does not match current version')
    return {"status": "frozen-input-replayed", "lean_status": "pending remote Lean execution", "score_sha256": bundle["score_sha256"],
            "checked": ["project/version binding", "score hash", "spec hash", "final event manifest"]}


def _io_module(fmt: str):
    root = Path(__file__).resolve().parents[2]
    io_path = root / "Services" / "IO"
    import sys
    if str(io_path) not in sys.path: sys.path.insert(0, str(io_path))
    modules = {"musicxml": "musicxml", "lilypond": "lilypond", "midi": "midi"}
    if fmt not in modules: raise ValueError(f"unsupported exchange format: {fmt}")
    return __import__(modules[fmt])


def _pitch_from_midi(key: int) -> dict:
    names = [('C',0),('C',1),('D',0),('D',1),('E',0),('F',0),('F',1),('G',0),('G',1),('A',0),('A',1),('B',0)]
    if not 0 <= key <= 127: raise ValueError(f'MIDI key outside 0..127: {key}')
    letter, alter = names[key % 12]
    return {'letter': letter, 'alter': alter, 'octave': key // 12 - 1}


def decode_midi_score(data: bytes) -> dict:
    try:
        import mido
    except ImportError as error:
        raise RuntimeError('MIDI import requires mido') from error
    midi_file = mido.MidiFile(file=__import__('io').BytesIO(data))
    if midi_file.ticks_per_beat <= 0: raise ValueError('SMPTE MIDI time is unsupported')
    voices=[]
    for ti, track in enumerate(midi_file.tracks):
        absolute=0; active={}; notes=[]
        for message in track:
            absolute += message.time
            if message.type in ('note_on','note_off'):
                channel_key=(message.channel,message.note)
                if message.type=='note_on' and message.velocity>0:
                    if channel_key in active: raise ValueError('overlapping repeated MIDI key in track cannot be represented as monophonic voice')
                    active[channel_key]=absolute
                else:
                    if channel_key not in active: raise ValueError('unmatched MIDI note-off')
                    start=active.pop(channel_key)
                    if absolute<=start: raise ValueError('zero-duration MIDI note')
                    notes.append((start,absolute,message.note))
        if active: raise ValueError('unterminated MIDI note')
        if not notes and (not absolute or not any(m.type in ('program_change','midi_port') for m in track)):
            continue
        notes.sort()
        events=[]; cursor=0
        for start,end,key in notes:
            if start<cursor: raise ValueError('overlapping MIDI polyphony cannot be represented by one sequential voice')
            if start>cursor: events.append({'id':event_id(),'pitch':None,'duration':[start-cursor,midi_file.ticks_per_beat], 'source':{'kind':'midi-rest','track':ti}})
            events.append({'id':event_id(),'pitch':_pitch_from_midi(key),'duration':[end-start,midi_file.ticks_per_beat],
                           'source':{'kind':'midi','track':ti,'ticks':[start,end],'key':key}})
            cursor=end
        if absolute > cursor:
            events.append(dict(id=event_id(), pitch=None, duration=[absolute-cursor,midi_file.ticks_per_beat],
                               source=dict(kind='midi-rest',track=ti)))
        voices.append(events)
    if not voices: raise ValueError('MIDI contains no pitched notes')
    score={'version':1,'voices':voices}; validate_score(score); return score


def decode_score(data: bytes, fmt: str) -> dict:
    if fmt == 'midi': return decode_midi_score(data)
    score = _io_module(fmt).read(data)
    validate_score(score)
    return score


def import_score(path: str | Path, fmt: str) -> dict:
    score = decode_score(Path(path).read_bytes(), fmt)
    for voice in score["voices"]:
        for event in voice: event["id"] = event_id()
    return score


def instruments(version: dict) -> list[dict]:
    spec = version['spec']
    if 'instruments' in spec:
        return spec['instruments']
    if any(rule['id'] == 'quartet' for rule in spec['rules']):
        return [{'program': p} for p in [40, 40, 41, 42]]
    return [{'program': 0} for _ in version['score']['voices']]


def tempo(version: dict) -> int:
    return next((r['value'] for r in version['spec']['rules'] if r['id'] == 'tempo'), 96)


def exchange(version: dict, fmt: str) -> tuple[bytes, dict]:
    payload = export_version(version, fmt)
    decoded = decode_score(payload, fmt)
    plan = version['spec'].get('generator', {}).get('plan', {})
    losses = ['event_identity', 'source', 'rules', 'structure', 'controls']
    if fmt == 'midi':
        losses.extend(['enharmonic_spelling', 'rest_segmentation', 'tempo_quantization'])
    else:
        losses.extend(['velocity', 'tempo', 'gm_program'])
    if fmt != 'musicxml':
        losses.append('meter')
        if plan.get('pickup') or any(grid['pickup'] for grid in plan.get('part_meters', {}).values()):
            losses.append('pickup')
        if 'meters' in plan:
            losses.append('meter_map')
        if 'part_meters' in plan:
            losses.append('part_meters')
    if plan.get('performance'):
        losses.append('performance_clock')
        if plan['performance']['velocity']:
            losses.append('performance_velocity')
        if plan['performance'].get('sustain'):
            losses.append('sustain_pedal')
    if plan.get('ensemble'):
        losses.extend(['player_assignment','technique'])
        if fmt != 'musicxml' and any(p['written_shift'] for p in instruments(version)):
            losses.append('written_pitch')
    if 'partch' in version['spec'] or plan.get('native') or any(r['id']=='bhupali' for r in version['spec']['rules']):
        losses.append('native_tuning')

    def projection(score):
        rows = []
        for voice in score['voices']:
            events = _time_voice(voice)
            rows.append((events[-1][1], [(a,b,_midi_pitch(e['pitch'])) for a,b,e in events if e['pitch']]))
        return rows

    if projection(decoded) != projection(version['score']):
        raise ValueError('exchange changed sounding pitches, onsets or durations')
    if fmt == 'musicxml':
        def rests(score):
            return [[(a,b) for a,b,e in _time_voice(voice) if e['pitch'] is None] for voice in score['voices']]
        if rests(decoded) != rests(version['score']):
            losses.append('rest_segmentation')
    checked = ['concert_pitch','onset','duration','voice_order','end_time']
    if fmt == 'musicxml' and 'part_meters' in plan:
        checked.append('part_meters')
    return payload, dict(format=fmt, score_sha256=digest(version['score']), losses=losses, checked=checked)


def _part_meter_grids(plan):
    from Services.Composer.generator_plan import boundary, pair
    default = dict(meters=plan.get('meters', [plan['meter']] * plan['bars']), pickup=plan.get('pickup'),
                   boundaries=[pair(boundary(plan, i)) for i in range(plan['bars'] + 1)])
    return [plan['part_meters'].get(name, default) for name in plan['names']]


def export_version(version: dict, fmt: str) -> bytes:
    data = export_score(version['score'], fmt, bpm=tempo(version), parts=instruments(version))
    if fmt == 'musicxml':
        from xml.etree import ElementTree as ET
        root = ET.fromstring(data)
        global_meter = next((r['value'] for r in version['spec']['rules'] if r['id']=='meter'), [4,4])
        chords = next((r['chords'] for r in version['spec']['rules'] if r['id']=='band'), None)
        plan = version['spec'].get('generator', {}).get('plan', {})
        grids = _part_meter_grids(plan) if 'part_meters' in plan else []
        if grids:
            shared = set.intersection(*(set(map(rational, g['boundaries'])) for g in grids))
        for vi, part in enumerate(root.findall('part')):
            grid = grids[vi] if grids else plan
            meter = grid['meters'][0] if grids else global_meter
            root.findall('part-list/score-part')[vi].find('part-name').text = instruments(version)[vi].get('name',f'Voice {vi+1}')
            first = part.find('measure')
            time = ET.SubElement(first.find('attributes'), 'time')
            ET.SubElement(time,'beats').text = str(meter[0])
            ET.SubElement(time,'beat-type').text = str(meter[1])
            measure, index = first, 1
            if grid.get('pickup'):
                first.set('implicit','yes')
            width = 4*rational(meter)
            ends = [rational(x) for x in grid.get('boundaries',[])[1:]]
            stop = ends[0] if ends else width
            if stop <= 0:
                raise ValueError('positive measure duration required')
            attributes = first.find('attributes')
            divisions = math.lcm(int(attributes.findtext('divisions')), width.denominator,
                                 *(x.denominator for x in ends))
            attributes.find('divisions').text = str(divisions)
            shift = instruments(version)[vi].get('written_shift',0)
            if shift:
                octaves, steps, semitones = _io_module('musicxml').written_interval(shift)
                transpose = ET.SubElement(attributes,'transpose')
                ET.SubElement(transpose,'diatonic').text = str(-steps)
                ET.SubElement(transpose,'chromatic').text = str(-semitones)
                if octaves:
                    ET.SubElement(transpose,'octave-change').text = str(-octaves)
            originals = first.findall('note')
            for note in originals:
                first.remove(note)
            for (a,b,event),original in zip(_time_voice(version['score']['voices'][vi]), originals, strict=True):
                if shift and event['pitch']:
                    written = _io_module('musicxml').transpose_pitch(event['pitch'],7*octaves+steps,shift)
                    for tag,field in [('step','letter'),('alter','alter'),('octave','octave')]:
                        original.find('pitch/'+tag).text = str(written[field])
                cursor = a
                while cursor < b:
                    if cursor == stop:
                        index += 1
                        measure = ET.SubElement(part,'measure',number=str(index))
                        if grids and cursor not in shared:
                            measure.set('non-controlling', 'yes')
                        stop = ends[index-1] if ends else stop + width
                        if ends and grid['meters'][index-1] != grid['meters'][index-2]:
                            n,d = grid['meters'][index-1]
                            time = ET.SubElement(ET.SubElement(measure,'attributes'),'time')
                            ET.SubElement(time,'beats').text = str(n)
                            ET.SubElement(time,'beat-type').text = str(d)
                    end = min(b,stop)
                    if end <= cursor:
                        raise ValueError('invalid measure boundaries')
                    note = copy.deepcopy(original)
                    note.find('duration').text = str((end-cursor)*divisions)
                    measure.append(note)
                    if event['pitch'] and (cursor > a or end < b):
                        ties = (['stop'] if cursor > a else []) + (['start'] if end < b else [])
                        for kind in ties:
                            ET.SubElement(note,'tie',type=kind)
                        notations = ET.SubElement(note,'notations')
                        for kind in ties:
                            ET.SubElement(notations,'tied',type=kind)
                    source = event.get('source')
                    if cursor == a and isinstance(source,dict) and 'syllable' in source:
                        ET.SubElement(ET.SubElement(note,'lyric'),'text').text = source['syllable']
                    cursor = end
            if vi == 0 and chords is not None:
                for measure, pc in zip(part.findall('measure'),chords,strict=True):
                    harmony = ET.Element('harmony')
                    chord_root = ET.SubElement(harmony,'root')
                    pitch = _pitch_from_midi(60 + pc)
                    ET.SubElement(chord_root,'root-step').text = pitch['letter']
                    if pitch['alter']:
                        ET.SubElement(chord_root,'root-alter').text = str(pitch['alter'])
                    ET.SubElement(harmony,'kind').text = 'major'
                    measure.insert(list(measure).index(measure.find('note')),harmony)
        ET.indent(root)
        data = ET.tostring(root,encoding='utf-8',xml_declaration=True)
    if fmt in ('musicxml', 'lilypond'):
        if fmt == 'musicxml' and grids:
            decoded, actual = _io_module(fmt).read_with_part_meters(data)
            validate_score(decoded)
            if actual != grids:
                raise ValueError('MusicXML part meter round trip mismatch')
        else:
            decoded = decode_score(data,fmt)
        def project_events(score):
            return [(line[-1][1], [(a,b,e['pitch']) for a,b,e in line if e['pitch']])
                    for line in map(_time_voice,score['voices'])]
        if project_events(decoded) != project_events(version['score']):
            raise ValueError('exchange round trip mismatch')
    return data


def export_score(score: dict, fmt: str, bpm: int | None = None, *, parts: list[dict] | None = None) -> bytes:
    validate_score(score)
    module = _io_module(fmt)
    # Exchange formats cannot carry Composer IDs; record and report that projection loss separately.
    data = module.write(score_without_ids(score))
    if fmt == 'midi':
        from io import BytesIO
        import mido
        midi_file = mido.MidiFile(file=BytesIO(data))
        if parts is not None and len(parts) != len(midi_file.tracks):
            raise ValueError('one instrument per voice required')
        routes = []
        drums = 0
        for vi, track in enumerate(midi_file.tracks):
            part = parts[vi] if parts else None
            port, slot = divmod(vi, len(module.CHANNELS))
            channel = module.CHANNELS[slot]
            if part and part.get('drums'):
                port, channel = drums, 9
                drums += 1
                if port >= 128:
                    raise ValueError('too many independent MIDI drum tracks')
            if track[0].type == 'midi_port':
                track.pop(0)
            routes.append((port,channel))
            notes = iter(e for e in score['voices'][vi] if e['pitch'])
            for msg in track:
                if msg.is_meta:
                    continue
                msg.channel = channel
                if msg.type == 'note_on':
                    msg.velocity = next(notes).get('velocity', 64)
            if part and channel != 9:
                track.insert(0, mido.Message('program_change', channel=channel, program=part['program'], time=0))
            if len(midi_file.tracks) > len(module.CHANNELS) or port or track[0].type == 'end_of_track':
                track.insert(0, mido.MetaMessage('midi_port', port=port, time=0))
        if bpm is not None:
            if bpm <= 0: raise ValueError('tempo must be positive quarter notes per minute')
            midi_file.tracks[0].insert(0, mido.MetaMessage('set_tempo', tempo=round(60_000_000 / bpm), time=0))
        output = BytesIO(); midi_file.save(file=output); data = output.getvalue()
        decoded = mido.MidiFile(file=BytesIO(data))
        if decoded.ticks_per_beat != module.PPQN or len(decoded.tracks) != len(score['voices']):
            raise ValueError('MIDI resolution or track count mismatch')
        tempos = [m.tempo for track in decoded.tracks for m in track if m.type == 'set_tempo']
        if tempos != ([] if bpm is None else [round(60_000_000 / bpm)]):
            raise ValueError('MIDI tempo mismatch')
        for vi,track in enumerate(decoded.tracks):
            part = parts[vi] if parts else None
            port, channel = routes[vi]
            ports = [m.port for m in track if m.type == 'midi_port']
            if (ports or [0]) != [port]:
                raise ValueError(f'MIDI port mismatch at voice {vi}')
            programs = [(m.channel,m.program) for m in track if m.type == 'program_change']
            if programs != ([(channel,part['program'])] if part and channel != 9 else []):
                raise ValueError(f'MIDI program mismatch at voice {vi}')
            expected, actual = [], []
            timed = _time_voice(score['voices'][vi])
            for a,b,e in timed:
                if not e['pitch']:
                    continue
                key = _midi_pitch(e['pitch'])
                expected.extend([(a,channel,key,e.get('velocity',64)),(b,channel,key,0)])
            ticks = 0
            for msg in track:
                ticks += msg.time
                if msg.type in ('note_on','note_off'):
                    velocity = msg.velocity if msg.type == 'note_on' else 0
                    actual.append((Fraction(ticks,module.PPQN),msg.channel,msg.note,velocity))
            if actual != expected or Fraction(ticks,module.PPQN) != timed[-1][1]:
                raise ValueError(f'MIDI event or duration mismatch at voice {vi}')
    return data


def migration(project: dict, target_version: int = VERSION) -> dict:
    if target_version != VERSION: raise ValueError(f"no migration path to schema {target_version}")
    source = copy.deepcopy(project)
    if source.get('version') == 1 and 'voices' in source:
        result = new_project('Imported ScoreData', source)
        return dict(project=result, migration=dict(source='ScoreData v1', to=target_version, created_new_version=True))
    old = source.get('schema_version')
    if old == 0 and source.get('schema') == SCHEMA:
        result = new_project(source['title'], source['score'], source.get('spec'), source.get('metadata'))
        if source.get('project_id'):
            result['project_id'] = source['project_id']
        return dict(project=result, migration={'from':0, 'to':target_version, 'created_new_version':True})
    current(source)
    return {'project': source, 'migration': {'from':old, 'to':target_version,
            'preserved_versions':len(source['versions']), 'created_new_version':False}}


def package_manifest(project: dict, files: dict[str, bytes]) -> dict:
    version = current(project)
    return {"format": "musiclib.composer.delivery", "format_version": 1, "project_id": project["project_id"],
            "version_id": version["version_id"], "score_sha256": version["score_sha256"], "spec_sha256": version["spec_sha256"],
            "files": {name: hashlib.sha256(content).hexdigest() for name, content in sorted(files.items())},
            "replay": "composer replay-package <delivery.zip>", "network_required": False}


def replay_delivery(files: dict[str, bytes]) -> dict:
    if not {'manifest.json', 'project.json', 'certificate.json', 'score.json'} <= files.keys():
        raise ValueError('missing mandatory delivery file')
    manifest = json.loads(files['manifest.json'])
    if set(manifest.get('files', {})) != set(files) - {'manifest.json'}:
        raise ValueError('incomplete delivery inventory')
    if manifest.get("format") != "musiclib.composer.delivery" or manifest.get("format_version") != 1:
        raise ValueError("unsupported delivery package")
    for name, expected in manifest.get("files", {}).items():
        if name not in files or hashlib.sha256(files[name]).hexdigest() != expected:
            raise ValueError(f"delivery package file hash mismatch: {name}")
    project = json.loads(files["project.json"])
    certificate = json.loads(files["certificate.json"])
    version = current(project)
    if digest(json.loads(files['score.json'])) != version['score_sha256']:
        raise ValueError('delivery score mismatch')
    certificate = json.loads(files['certificate.json'])
    if files.get('score-data.json') != canonical(certificate.get('score_data')):
        raise ValueError('delivery ScoreData mismatch')
    if 'certificate.lean' in files and files['certificate.lean'].decode('utf-8') != generate_lean_certificate(project, version['version_id']):
        raise ValueError('delivery Lean certificate mismatch')
    if manifest != package_manifest(project, {k: v for k, v in files.items() if k != 'manifest.json'}):
        raise ValueError('delivery manifest mismatch')
    result = replay_bundle(certificate, project)
    if project["project_id"] != manifest.get("project_id") or project["current"] != manifest.get("version_id"):
        raise ValueError("delivery package manifest project/version mismatch")
    return {"status": "package-integrity-passed", "lean_status": "pending remote Lean execution", "files_checked": len(manifest["files"]),
            "certificate": result}


def make_sample(name: str) -> dict:
    """Create deterministic, source-traceable event fixtures from authored material."""
    material_path = Path(__file__).with_name('materials.json')
    materials = json.loads(material_path.read_text(encoding='utf-8'))
    pitches = {"long-form": ["C", "E", "G"], "song": ["C", "D", "E", "G"],
               "cross-tradition": ["D", "E", "F", "A"], "media": ["C", "G", "F", "D"]}
    if name == "quartet-32":
        bases = [74, 69, 62, 57]
        theme = materials['theme']
        voices = []
        for vi, base_midi in enumerate(bases):
            events = []
            for beat in range(128):
                if beat < 8 or beat >= 96:
                    motif_index = beat % 8
                    midi_pitch = theme[motif_index] + (base_midi - 74)
                else:
                    motif_index = (beat + vi * 2) % 16
                    offsets = [0, 2, 4, 7, 4, 2, 1, 0][motif_index % 8]
                    midi_pitch = base_midi + offsets
                events.append({"id": f"q{vi+1}-e{beat+1:03d}", "pitch": _pitch_from_midi(midi_pitch), "duration": [1, 1],
                               "source": {"kind": "generated", "motif": "opening-motive", "material_event": motif_index % 8}})
            voices.append(events)
        score = {"version": 1, "voices": voices}
        spec = {"controls": {k: [] for k in ALLOWED_CONTROLS}, "rules": [{"id": "meter", "value": [4, 4]},
            {"id": "quartet", "version": 1}, {"id": "tempo", "value": 96}, {"id": "form", "segments": [
                {"id": "opening", "start": [0, 1], "end": [32, 1]},
                {"id": "development", "start": [32, 1], "end": [96, 1]},
                {"id": "return", "start": [96, 1], "end": [128, 1]}]}],
            "source_materials": [{"id": "opening-motive", "source": "materials.json", "bars": [1, 2],
                "events": copy.deepcopy(voices[0][:8])}]}
        project = new_project("32-bar string quartet", score, spec, {"family": "quartet", "bars": 32, "tempo_bpm": 96,
            "duration_seconds_at_constant_tempo": 80, "rendered": False, "listening_review": "not performed"})
        return project
    if name not in pitches: raise ValueError(f"unknown sample: {name}")
    scale = list("CDEFGAB") if name in ("long-form", "song", "media") else list("DEFGA")
    bases = [scale[0], scale[min(2, len(scale)-1)], scale[0], scale[min(3, len(scale)-1)]]
    octaves = [5, 4, 3, 3]
    patterns = {
        "long-form": [[0, 2, 4, 2, 5, 4, 2, 0], [0, 4, 2, 4], [0, 0, 4, 0], [0, 2, 0, 2]],
        "song": [[0, 2, 4, 5, 4, 2, 1, 0], [0, 2, 4, 2], [0, 0, 4, 0], [0, 0, 2, 0]],
        "cross-tradition": [[0, 2, 3, 5, 3, 2, 1, 0], [0, 3, 2, 3], [0, 0, 3, 0], [0, 2, 0, 2]],
        "media": [[0, 0, 2, 4, 2, 0, 5, 4], [0, 2, 4, 2], [0, 0, 4, 0], [0, 0, 2, 0]],
    }
    voices = []
    for vi in range(4):
        events = []
        pattern = patterns[name][vi]
        for beat in range(32):
            offset = pattern[beat % len(pattern)]
            base_index = scale.index(bases[vi])
            total = base_index + offset
            pitch = {"letter": scale[total % len(scale)], "alter": 0,
                     "octave": octaves[vi] + total // len(scale)}
            events.append({"id": f"{name}-v{vi+1}-e{beat+1:02d}", "pitch": pitch, "duration": [1, 1],
                           "source": {"kind": "authored fixture", "section": beat // 8 + 1, "pattern_event": beat % len(pattern)}})
        voices.append(events)
    score = {"version": 1, "voices": voices}
    segments = {"long-form": ["exposition", "development", "recapitulation", "coda"],
                "song": ["verse", "chorus", "bridge", "final-chorus"],
                "cross-tradition": ["mode", "cycle", "sequence", "cadence"],
                "media": ["calm", "transition", "tension", "return"]}[name]
    spec = {"controls": {k: [] for k in ALLOWED_CONTROLS}, "rules": [{"id": "sample-family", "value": name},
            {"id": "sections", "values": segments}], "source_materials": [{"id": f"{name}-theme", "source": "authored fixture"}]}
    return new_project(name, score, spec, {"family": name, "bars": 8, "meter": [4, 4], "tempo_bpm": 96,
        "sections": segments, "rendered": False, "listening_review": "not performed"})
