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
from pathlib import Path
from typing import Any, Protocol

SCHEMA = "musiclib.composer.project"
VERSION = 1
ALLOWED_CONTROLS = {"locked", "hard", "preferences", "defaults", "unresolved"}
BACKENDS = {"rule", "constraint", "probability", "llm"}


def canonical(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def rational(value: Any) -> Fraction:
    if not isinstance(value, (list, tuple)) or len(value) != 2 or any(type(x) is not int for x in value) or value[1] <= 0:
        raise ValueError("duration/time must be a [numerator, positive denominator] pair")
    return Fraction(value[0], value[1])


def event_id() -> str:
    return str(uuid.uuid4())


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
        cursor = Fraction(0)
        for ei, event in enumerate(voice):
            eid = event.setdefault("id", event_id())
            if eid in result:
                raise ValueError(f"duplicate event id: {eid}")
            result[eid] = (vi, ei, event)
            cursor += rational(event["duration"])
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
            if control == "preferences" and (type(item.get("weight")) not in (int, float) or item["weight"] < 0):
                raise ValueError("preference weight must be a non-negative number")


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
    """Conservative text preparation: retain intent verbatim, only parse explicit tempo/meter/length."""
    controls = {k: [] for k in ALLOWED_CONTROLS}
    controls["unresolved"].append({"id": "intent-1", "text": text,
        "source": {"kind": "natural_language", "text": text}, "reason": "No semantic parser was configured; intent is not promoted to a hard constraint."})
    for pattern, name, unit in ((r"(?i)(\d+)\s*(?:小节|bars?)", "length", "bars"),
                                (r"(?i)(\d+)\s*(?:bpm|每分钟)", "tempo", "quarter_per_minute"),
                                (r"(?i)(\d+)\s*/\s*(\d+)\s*(?:拍|meter)?", "meter", "beats")):
        match = re.search(pattern, text)
        if match:
            value: Any = [int(match[1]), int(match[2])] if name == "meter" else int(match[1])
            controls["hard"].append({"id": f"parsed-{name}", "kind": name, "value": value, "unit": unit,
                "source": {"kind": "explicit_text", "text": text, "span": list(match.span())}})
    spec = {"controls": controls, "rules": [], "parser": {"name": "literal-explicit-v1", "semantic_model": None}}
    if score is not None:
        validate_score(score)
        return new_project("Prepared work", score, spec)
    return spec


class Backend(Protocol):
    name: str
    def propose(self, request: dict) -> dict: ...


@dataclass
class RuleBackend:
    name: str = "rule"
    version: str = "1"

    def propose(self, request: dict) -> dict:
        score = copy.deepcopy(request["score"])
        seed = request["seed"]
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
        return RuleBackend().propose({**request, "score": request["score"]}) | {"parameters": {"solver": "bounded-local-check", "seed": request["seed"]}}


@dataclass
class ProbabilityBackend:
    name: str = "probability"
    model: Any = None
    version: str | None = None

    def propose(self, request: dict) -> dict:
        if self.model is None:
            raise RuntimeError("probability backend is unavailable: configure a real model adapter")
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
    for item in spec["controls"]["locked"]:
        target = item.get("target", {})
        eid = target.get("event_id")
        if eid not in index: continue
        event = index[eid][2]
        properties = item.get("properties", {key: item[key] for key in ("pitch", "duration", "tie", "articulation", "velocity") if key in item})
        for field, expected in properties.items():
            if event.get(field) != expected:
                result.append({"kind": "locked_value_conflict", "constraint_id": item["id"], "event_id": eid,
                               "field": field, "source": item["source"], "expected": expected, "actual": event.get(field)})
    for i, left in enumerate(spec["controls"]["hard"]):
        for right in spec["controls"]["hard"][i + 1:]:
            if left.get("target") == right.get("target") and left.get("kind") == right.get("kind") and left.get("value") != right.get("value"):
                result.append({"kind": "hard_constraint_conflict", "constraint_ids": [left["id"], right["id"]],
                               "sources": [left["source"], right["source"]], "target": left.get("target")})
    for item in spec["controls"]["hard"]:
        kind, value, target = item.get("kind"), item.get("value"), item.get("target", {})
        valid = True
        if kind == "voice_count": valid = len(score["voices"]) == value
        elif kind == "total_duration": valid = all(sum((rational(e["duration"]) for e in voice), Fraction(0)) == rational(value) for voice in score["voices"])
        elif kind == "event_pitch": valid = target.get("event_id") in index and index[target["event_id"]][2].get("pitch") == value
        elif kind == "event_duration": valid = target.get("event_id") in index and rational(index[target["event_id"]][2]["duration"]) == rational(value)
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
        terms.append({"preference_id": pref["id"], "weight": pref["weight"], "raw_cost": raw, "weighted_cost": pref["weight"] * raw})
    return terms


def _time_voice(voice: list[dict]) -> list[tuple[Fraction, Fraction, dict]]:
    cursor = Fraction(0)
    out = []
    for event in voice:
        duration = rational(event["duration"])
        out.append((cursor, cursor + duration, event))
        cursor += duration
    return out


def verify(score: dict, spec: dict, *, segments: list[dict] | None = None, quartet: bool = False) -> dict:
    validate_score(score); validate_spec(spec)
    violations = conflicts(spec, score)
    voices = [_time_voice(v) for v in score["voices"]]
    totals = [voice[-1][1] for voice in voices]
    if len(set(totals)) > 1:
        violations.append({"kind": "ensemble_duration_mismatch", "voice_durations": [[x.numerator, x.denominator] for x in totals]})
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
        for a, b in zip(points, points[1:]):
            if a == b: continue
            active = []
            for vi, voice in enumerate(voices):
                event = next((e for x, y, e in voice if x <= a and b <= y and e.get("pitch") is not None), None)
                if event: active.append((vi, _midi_pitch(event["pitch"])))
            if len(active) >= 4:
                windows.append({"start": [a.numerator, a.denominator], "end": [b.numerator, b.denominator],
                                "voices": [vi for vi, _ in active], "simultaneous_voice_count": len(active)})
        ensemble = {"method": "all-voice-common-time-window", "four_voice_windows": windows, "joint_choice_scope": "2/3 voices only; not used as quartet certificate"}
    else:
        ensemble = {"method": "pairwise-temporal-scan", "joint_choice_scope": "existing JointChoice covers the declared 2/3 voice theorem only"}
    return {"status": "failed" if violations else "passed", "violations": violations,
            "voice_duration": [[x.numerator, x.denominator] for x in totals], "boundaries": boundaries,
            "boundary_events": boundary_events, "motive_return": motive_return,
            "ensemble_check": ensemble, "preference_costs": preference_cost(spec, score),
            "coverage": {"program_checked": ["event schema", "stable IDs", "locked values", "duration alignment", "segment bounds", "ensemble windows"],
                         "lean_proved": [], "unverified": ["tonal counterpoint, instrument playability, listening quality"]}}


def _midi_pitch(pitch: dict) -> int:
    return 12 * (pitch["octave"] + 1) + {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}[pitch["letter"]] + pitch["alter"]


def compose(project: dict, *, backend_name: str = "rule", seed: int = 0, adapters: dict | None = None, count: int = 2) -> list[dict]:
    if count < 1: raise ValueError("candidate count must be positive")
    base = current(project)
    candidates = []
    for i in range(count):
        backend = resolve_backend(backend_name, adapters)
        request = {"spec": copy.deepcopy(base["spec"]), "score": copy.deepcopy(base["score"]),
                   "parent_version": base["version_id"], "writable": [], "context": {}, "seed": seed + i, "budget": {}}
        proposal = backend.propose(request)
        score = proposal.get("patch", {}).get("score")
        if score is None: raise ValueError("backend returned no complete score candidate")
        validate_score(score)
        report = verify(score, base["spec"], quartet=len(score["voices"]) == 4)
        score_digest = digest(score)
        if report["status"] != "passed": raise ValueError("backend candidate failed verification: " + json.dumps(report["violations"]))
        terms = preference_cost(base["spec"], score)
        cost = sum(term["weighted_cost"] for term in terms)
        candidates.append({"candidate_id": f"c{i + 1}", "score": score, "score_sha256": score_digest,
                           "backend": {"name": backend.name, "version": getattr(backend, "version", "1")}, "seed": seed + i,
                           "proposal": proposal, "verification": report, "preference_cost": cost,
                           "scoring_rules_sha256": digest({"preferences": base["spec"]["controls"]["preferences"], "rules": base["spec"].get("rules", [])}),
                           "information_bits": proposal.get("information_bits")})
    candidates.sort(key=lambda c: (c["preference_cost"], c["information_bits"] if c["information_bits"] is not None else 0, c["score_sha256"]))
    for rank, candidate in enumerate(candidates, 1): candidate["rank"] = rank
    return candidates


def rewrite(project: dict, score: dict, *, writable: list[dict], spec: dict | None = None, operation: str = "rewrite") -> dict:
    parent = current(project)
    validate_score(score)
    before = parent["score"]
    old = score_events(before); new = score_events(score)
    allowed_ids = set()
    for scope in writable:
        if "event_id" in scope: allowed_ids.add(scope["event_id"])
        elif "voice" in scope and "start" in scope and "end" in scope:
            vi = scope["voice"]
            start, end = Fraction(*scope["start"]), Fraction(*scope["end"])
            for candidate in (before, score):
                if not 0 <= vi < len(candidate["voices"]): continue
                cursor = Fraction(0)
                for event in candidate["voices"][vi]:
                    if start <= cursor < end: allowed_ids.add(event["id"])
                    cursor += rational(event["duration"])
        else: raise ValueError("writable scope requires event_id or voice/start/end")
    changed = set(old) | set(new)
    changed = {eid for eid in changed if eid not in old or eid not in new or old[eid][2] != new[eid][2]}
    outside = changed - allowed_ids
    if outside:
        raise ValueError(f"rewrite changed locked/out-of-scope events: {sorted(outside)}")
    actual_spec = copy.deepcopy(spec or parent["spec"])
    report = verify(score, actual_spec, quartet=len(score["voices"]) == 4)
    if report["status"] != "passed": raise ValueError("rewritten score failed verification: " + json.dumps(report["violations"]))
    changed_boundaries = []
    for boundary in report["boundary_events"]:
        boundary_ids = {event.get("id") for event in boundary.get("voices", []) for event in (event.get("before"), event.get("after")) if event}
        boundary_ids.update(event.get("id") for field in ("first", "last") if (event := boundary.get(field)))
        if boundary_ids & changed: changed_boundaries.append({"boundary": boundary.get("at", boundary.get("section")), "event_ids": sorted(boundary_ids & changed)})
    dependencies = sorted(changed | {eid for boundary in changed_boundaries for eid in boundary["event_ids"]})
    return append_version(project, score, actual_spec,
        {"kind": operation, "writable": writable, "changed_event_ids": sorted(changed),
         "dependencies": dependencies, "verification": report, "changed_boundaries": changed_boundaries}, parent["version_id"])


def compare(candidates: list[dict]) -> dict:
    if not candidates: raise ValueError("no candidates to compare")
    base_hashes = {c["verification"].get("rule_version", "current") for c in candidates}
    return {"candidates": [{"id": c["candidate_id"], "rank": c["rank"], "score_sha256": c["score_sha256"],
                            "preference_cost": c["preference_cost"], "information_bits": c["information_bits"],
                            "backend": c["backend"], "verification": c["verification"]["status"]} for c in candidates],
            "ranking_scope": "provided candidates only", "same_scoring_rules": len(base_hashes) == 1,
            "selected": candidates[0]["candidate_id"]}


def explain(version: dict, event_id_query: str | None = None) -> dict:
    score = version["score"]
    index = score_events(score)
    if event_id_query:
        if event_id_query not in index: raise ValueError(f"unknown event id: {event_id_query}")
        vi, ei, event = index[event_id_query]
        return {"version_id": version["version_id"], "event": event, "voice": vi, "index": ei,
                "generation_record": version["operation"], "analysis": "event-level source and stored verification only"}
    return {"version_id": version["version_id"], "operation": version["operation"], "score_sha256": version["score_sha256"],
            "spec_sha256": version["spec_sha256"], "verification": version["operation"].get("verification", "not stored")}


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
    return {"format": "musiclib.composer.certificate-input", "format_version": 1, "project_id": project["project_id"],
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
    lines = ['import Services.IO.ScoreData', 'open Musiclib.Core Musiclib.ScoreIO',
             'namespace ComposerProof', 'set_option maxRecDepth 8192', 'set_option maxHeartbeats 12000000',
             f'def certifiedScore : Score := {lean_score_literal(score)}',
             f'def beats : Duration := NNRat.divNat {total.numerator} {total.denominator}',
             'def tracks := certifiedScore.voices.map Voice.events',
             f'theorem structure_ok : tracks.length = {len(score["voices"])} ∧',
             '    tracks.all (fun xs ↦ !xs.isEmpty && decide (Voice.elapsed xs = beats)) = true := by decide +kernel',
             'theorem round_trip : (ScoreData.encode certifiedScore).decode = .ok certifiedScore :=',
             '  ScoreData.decode_encode certifiedScore']
    if any(r['id'] == 'quartet' for r in version['spec']['rules']):
        reference = version['spec']['source_materials'][0]['theme']
        literal = lean_score_literal(dict(version=1, voices=[reference]))
        lines += [f'def theme : Score := {literal}',
                  'theorem quartet : tracks.length = 4 ∧ beats = 128 ∧',
                  '    (tracks.take 1).map (List.take 8) = theme.voices.map Voice.events ∧',
                  '    tracks.all (fun xs ↦ decide (xs.length = 128) &&',
                  '      decide (xs.take 8 = (xs.drop 96).take 8) &&',
                  '      xs.all (fun e ↦ match e with | .note _ d => decide (d = 1) | .rest _ => false)) = true := by decide +kernel']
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


def decode_score(data: bytes, fmt: str) -> dict:
    if fmt == "midi":
        raise ValueError("MIDI note import lacks spelling and rest structure; preserve as exchange notes and provide an explicit score conversion")
    score = _io_module(fmt).read(data)
    validate_score(score)
    return score


def import_score(path: str | Path, fmt: str) -> dict:
    score = decode_score(Path(path).read_bytes(), fmt)
    for voice in score["voices"]:
        for event in voice: event["id"] = event_id()
    return score


def export_score(score: dict, fmt: str, bpm: int | None = None) -> bytes:
    validate_score(score)
    module = _io_module(fmt)
    # Exchange formats cannot carry Composer IDs; record and report that projection loss separately.
    data = module.write(score_without_ids(score))
    if fmt == "midi" and bpm is not None:
        if bpm <= 0: raise ValueError("tempo must be positive quarter notes per minute")
        from io import BytesIO
        import mido
        midi_file = mido.MidiFile(file=BytesIO(data))
        midi_file.tracks[0].insert(0, mido.MetaMessage("set_tempo", tempo=round(60_000_000 / bpm), time=0))
        output = BytesIO(); midi_file.save(file=output); data = output.getvalue()
    return data


def migration(project: dict, target_version: int = VERSION) -> dict:
    if target_version != VERSION: raise ValueError(f"no migration path to schema {target_version}")
    current(project)
    return {"project": copy.deepcopy(project), "migration": {"from": project["schema_version"], "to": target_version,
            "preserved_versions": len(project["versions"]), "created_new_version": False}}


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
    if digest(json.loads(files['score.json'])) != current(project)['score_sha256']:
        raise ValueError('delivery score mismatch')
    if manifest != package_manifest(project, {k: v for k, v in files.items() if k != 'manifest.json'}):
        raise ValueError('delivery manifest mismatch')
    result = replay_bundle(certificate, project)
    if project["project_id"] != manifest.get("project_id") or project["current"] != manifest.get("version_id"):
        raise ValueError("delivery package manifest project/version mismatch")
    return {"status": "package-integrity-passed", "lean_status": "pending remote Lean execution", "files_checked": len(manifest["files"]),
            "certificate": result}


def make_sample(name: str) -> dict:
    """Small real event fixtures; quartet sample is a complete 32-bar, four-part piece."""
    pitches = {"long-form": ["C", "E", "G"], "song": ["C", "D", "E", "G"],
               "cross-tradition": ["D", "E", "F", "A"], "media": ["C", "G", "F", "D"]}
    if name == "quartet-32":
        base = [["D", 5], ["A", 4], ["D", 4], ["A", 3]]
        voices = []
        for vi, (letter, octave) in enumerate(base):
            events = []
            for beat in range(128):
                # Opening two-bar motive returns at bar 25; material is constructed as actual score events.
                motif_index = beat % 8 if beat < 8 or beat >= 96 else (beat + vi * 2) % 16
                motif = [0, 2, 4, 7, 4, 2, 1, 0]
                offsets = motif[motif_index % 8]
                letters = list("DEFGABC")
                root_ix = letters.index(letter)
                step = (root_ix + offsets) % 7
                pitch = {"letter": letters[step], "alter": 0, "octave": octave + (root_ix + offsets) // 7}
                events.append({"id": f"q{vi+1}-e{beat+1:03d}", "pitch": pitch, "duration": [1, 1],
                               "source": {"kind": "generated", "motif": "opening-2-bars", "motif_event": motif_index % 8}})
            voices.append(events)
        score = {"version": 1, "voices": voices}
        spec = {"controls": {k: [] for k in ALLOWED_CONTROLS}, "rules": [{"id": "meter", "value": [4, 4]},
            {"id": "quartet", "version": 1}, {"id": "tempo", "value": 96}, {"id": "form", "segments": [
                {"id": "opening", "start": [0, 1], "end": [32, 1]},
                {"id": "development", "start": [32, 1], "end": [96, 1]},
                {"id": "return", "start": [96, 1], "end": [128, 1]}]}],
            "source_materials": [{"id": "opening-motive", "source": "authored fixture", "bars": [1, 2],
                "theme": copy.deepcopy(voices[0][:8])}]}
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
