import csv
import hashlib
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from xml.etree.ElementTree import ParseError
from zipfile import BadZipFile

from Services.Composer.composer import build_score, validate_score
from . import structure_dcml, structure_xml


FIELDS = {
    'boundary': {'missing_measure', 'missing_measure_time', 'conflicting_measure', 'discontinuous_measure',
                 'unaligned_parts', 'outside_measure', 'missing_meter', 'meter_duration', 'conflicting_meter',
                 'staff_meter', 'mid_measure_meter', 'invalid_measure_duration'},
    'time': {'missing_event_time', 'invalid_duration', 'conflicting_quarterbeats', 'conflicting_duration_qb',
             'gap', 'grace', 'onset', 'duration'},
    'pitch': {'missing_pitch', 'missing_spelling', 'conflicting_octave', 'conflicting_spelling', 'invalid_tpc',
              'unpitched', 'microtone', 'transposition', 'pitch', 'rest'},
    'voice': {'missing_voice', 'voice', 'unknown_instrument', 'multiple_instruments'},
    'tie': {'invalid_tie', 'missing_tie', 'broken_tie', 'boundary_tie', 'conflicting_tie', 'unsupported_tie', 'tie'},
    'notation': {'cue', 'repeat', 'ending'},
    'mapping': {'empty_window', 'event_id', 'schema', 'projection_window', 'projection_tracks', 'projection_counts'},
}


def voice(event):
    return event['part'], event['staff'], event['voice']


def meter_duration(meter):
    if not meter:
        return None
    beats = 0
    width = Fraction(0)
    for token in meter.split('+'):
        if token.isdecimal():
            beats += int(token)
            continue
        if token.count('/') != 1:
            return None
        numerator, denominator = token.split('/')
        if numerator.startswith('(') and numerator.endswith(')'):
            numerator = numerator[1:-1]
        if denominator.startswith('(') and denominator.endswith(')'):
            denominator = denominator[1:-1]
        if not numerator.isdecimal() or not denominator.isdecimal() or int(denominator) == 0:
            return None
        width += Fraction(4*(beats+int(numerator)), int(denominator))
        beats = 0
    return width if not beats and width > 0 else None


def normalize(record):
    mapping = {}
    pending = {}
    for event in record['events']:
        key = event['source_id']
        if key in mapping:
            raise ValueError('duplicate source event')
        event['id'] = mapping[key] = record['sha256'][:24]+':'+key
        event['tie_chain'] = None
        if not event['rest'] and event['pitch'] is None:
            event['losses'].append('missing_spelling')
        if event['grace']:
            event['losses'].append('grace')
        if event['cue']:
            event['losses'].append('cue')
    record['event_map'] = mapping
    tied = [e for e in record['events'] if e['tie'] and e['quarterbeats'] is not None and e['duration_qb'] is not None]
    for event in sorted(tied, key=lambda e: Fraction(e['quarterbeats'])):
        key = voice(event), event['midi']
        prior = pending.pop(key, None)
        if event['tie'] == 'start':
            if prior:
                prior['losses'].append('broken_tie')
            event['tie_chain'] = event['id']
        elif (not prior or event['rest'] or event['pitch'] != prior['pitch']
              or Fraction(prior['quarterbeats'])+Fraction(prior['duration_qb']) != Fraction(event['quarterbeats'])):
            event['losses'].append('broken_tie')
            if prior:
                prior['losses'].append('broken_tie')
        else:
            event['tie_chain'] = prior['tie_chain']
        if event['tie'] != 'stop':
            pending[key] = event
    for event in pending.values():
        event['losses'].append('broken_tie')
    for bar in record['measures']:
        nominal = meter_duration(bar['meter'])
        bar['nominal_qb'] = None if nominal is None else str(nominal)
        if nominal is None:
            bar['losses'].append('missing_meter')
        if bar['duration_qb'] is None:
            continue
        actual = Fraction(bar['duration_qb'])
        if actual <= 0:
            bar['losses'].append('invalid_measure_duration')
        if nominal is not None and actual != nominal:
            if not (actual < nominal and bar['pickup']):
                bar['losses'].append('meter_duration')
        elif nominal is not None:
            bar['pickup'] = False


def bounds(bars, parts, first, last, losses):
    by_mc = {}
    by_part = {}
    for bar in bars:
        mc, part = bar['mc'], bar['part']
        if not first <= mc <= last or part not in parts:
            continue
        losses.update(bar['losses'])
        if bar['quarterbeats'] is None or bar['duration_qb'] is None:
            losses.add('missing_measure_time')
            continue
        start, width = Fraction(bar['quarterbeats']), Fraction(bar['duration_qb'])
        signature = start, start+width, bar['meter']
        if by_mc.setdefault(mc, signature) != signature:
            losses.add('unaligned_parts')
        by_part[part, mc] = signature[:2]
    if not parts or len(by_part) != len(parts)*(last-first+1):
        losses.add('missing_measure')
        return by_part, None, None
    if any(by_mc[mc][1] != by_mc[mc+1][0] for mc in range(first, last)):
        losses.add('discontinuous_measure')
    return by_part, by_mc[first][0], by_mc[last][1]


def timelines(events, bars, losses):
    groups = defaultdict(list)
    polyphony = Counter()
    for event in events:
        losses.update(event['losses'])
        if event['quarterbeats'] is None or event['duration_qb'] is None:
            continue
        onset, duration = Fraction(event['quarterbeats']), Fraction(event['duration_qb'])
        end = onset+duration
        boundary = bars.get((event['part'], event['mc']))
        if boundary is not None and (onset < boundary[0] or end > boundary[1]
                                     or event['beat_offset'] != str(onset-boundary[0])):
            losses.add('outside_measure')
        if duration <= 0:
            if not event['grace']:
                losses.add('invalid_duration')
            continue
        if not event['rest']:
            polyphony[onset] += 1
            polyphony[end] -= 1
        groups[voice(event)].append((onset, end, event))
    peak = count = 0
    for moment in sorted(polyphony):
        count += polyphony[moment]
        peak = max(peak, count)
    return groups, peak


def pack(group, origin, end, losses):
    lanes, ends, chains = [], [], {}
    for onset, stop, event in sorted(group, key=lambda t: (t[0], t[1])):
        lane = None
        if event['tie'] in ('stop', 'continue'):
            lane = chains.pop(event['tie_chain'], None)
            if lane is None:
                losses.add('boundary_tie')
        if lane is None:
            lane = next((i for i, at in enumerate(ends) if at <= onset and i not in chains.values()), len(lanes))
        if lane == len(lanes):
            lanes.append([])
            ends.append(origin)
        if ends[lane] is not None and ends[lane] != onset:
            losses.add('gap')
        if event['tie'] in ('start', 'continue'):
            chains[event['tie_chain']] = lane
        ends[lane] = stop
        lanes[lane].append(event)
    if chains:
        losses.add('boundary_tie')
    if end is not None and any(at != end for at in ends):
        losses.add('gap')
    return lanes


def score_event(event):
    duration = Fraction(event['duration_qb'])
    result = dict(id=event['id'], pitch=event['pitch'], duration=[duration.numerator, duration.denominator])
    if event['tie']:
        result['tie'] = event['tie']
    return result


def comparison(events, score, tracks, origin):
    losses = set()
    expected = {event['id']: event for event in events}
    seen = set()
    try:
        validate_score(score)
        for key, lane in zip(tracks, score['voices'], strict=True):
            cursor = origin
            for item in lane:
                event = expected.get(item.get('id'))
                if event is None or item['id'] in seen:
                    losses.add('event_id')
                    continue
                seen.add(item['id'])
                if voice(event) != tuple(key):
                    losses.add('voice')
                if event['rest'] != (item['pitch'] is None):
                    losses.add('rest')
                if event['pitch'] != item['pitch']:
                    losses.add('pitch')
                if event['tie'] != item.get('tie'):
                    losses.add('tie')
                if Fraction(event['quarterbeats']) != cursor:
                    losses.add('onset')
                width = Fraction(*item['duration'])
                if Fraction(event['duration_qb']) != width:
                    losses.add('duration')
                cursor += width
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        losses.add('schema')
    if len(seen) != len(events):
        losses.add('event_id')
    return losses, len(seen)


def report(losses, checked):
    fields = {field: sorted(losses & causes) for field, causes in FIELDS.items()}
    return dict(ok=not losses, checked_events=checked, fields=fields,
                sidecar=['measure', 'meter', 'instrument', 'staff', 'voice', 'chord', 'source', 'tie_chain'],
                losses=sorted(losses))


def selection(record, first, last, voices):
    if first > last:
        raise ValueError('empty measure interval')
    chosen = None if voices is None else [tuple(v) for v in voices]
    if chosen is not None and (len(set(chosen)) != len(chosen) or any(len(v) != 3 for v in chosen)):
        raise ValueError('invalid voice selection')
    allowed = set(chosen) if chosen is not None else None
    events = [e for e in record['events'] if first <= e['mc'] <= last and (allowed is None or voice(e) in allowed)]
    keys = list(dict.fromkeys(voice(e) for e in events))
    return events, keys if chosen is None else chosen


def verify(record: dict, projection: dict) -> dict:
    try:
        window = projection['window']
        canonical = project(record, window['first_mc'], window['last_mc'], window['voices'])
        events, _ = selection(record, window['first_mc'], window['last_mc'], window['voices'])
        losses = set(canonical['losses'])
        for field in ('window', 'tracks', 'counts'):
            if projection[field] != canonical[field]:
                losses.add('projection_'+field)
        for event in events:
            expected_id = record['sha256'][:24]+':'+event['source_id']
            if record['event_map'].get(event['source_id']) != event['id'] or event['id'] != expected_id:
                losses.add('event_id')
        start = canonical['window']['quarterbeats']
        if projection['score'] is None or start is None:
            return report(losses | {'schema'}, 0)
        mismatches, checked = comparison(events, projection['score'], canonical['tracks'], Fraction(start))
        return report(losses | mismatches, checked)
    except (KeyError, TypeError, ValueError, IndexError, ZeroDivisionError):
        return report({'schema'}, 0)


def project(record: dict, first_mc: int, last_mc: int, voices=None) -> dict:
    events, keys = selection(record, first_mc, last_mc, voices)
    losses = set()
    if not events:
        losses.add('empty_window')
    parts = {key[0] for key in keys} if voices is not None else {b['part'] for b in record['measures']}
    bars, origin, end = bounds(record['measures'], parts, first_mc, last_mc, losses)
    groups, peak = timelines(events, bars, losses)
    if any(key not in groups for key in keys):
        losses.add('missing_voice')
    lanes, tracks = [], []
    for key in keys:
        for lane in pack(groups[key], origin, end, losses):
            lanes.append(lane)
            tracks.append(list(key))
    instruments = {(e['part'], e['instrument']) for e in events}
    n_instruments = None if any(i is None for _, i in instruments) else len(instruments)
    counts = dict(instruments=n_instruments, notated_voices=len({voice(e) for e in events}), peak_polyphony=peak,
                  scoring_voices=len(keys), tracks=len(tracks))
    score, checked = None, 0
    if not losses:
        score = build_score([[score_event(event) for event in lane] for lane in lanes])
        losses, checked = comparison(events, score, tracks, origin)
        if losses:
            score = None
    window = dict(first_mc=first_mc, last_mc=last_mc, voices=[list(k) for k in keys],
                  quarterbeats=None if origin is None else str(origin), duration_qb=None if end is None else str(end-origin))
    return dict(score=score, tracks=tracks, window=window, counts=counts, losses=sorted(losses),
                fidelity=report(losses, checked))


def parse(path: Path, collection: str) -> dict:
    path = Path(path)
    try:
        data = path.read_bytes()
        suffix = path.suffix.lower()
        if suffix == '.tsv':
            record = structure_dcml.read(path, data, collection)
        elif suffix in {'.musicxml', '.xml', '.mxl'}:
            record = structure_xml.read(path, data)
        else:
            raise ValueError('unsupported score format')
        record.update(schema='musiclib.structure.v1', collection=collection, path=path.name,
                      sha256=hashlib.sha256(data).hexdigest())
        normalize(record)
        indices = [item['mc'] for key in ('events', 'measures') for item in record[key]]
        record.update(project(record, min(indices), max(indices)))
        return record
    except (BadZipFile, ParseError, csv.Error, OSError, TypeError, KeyError, ZeroDivisionError) as exc:
        raise ValueError(f'invalid {path.name}: {exc}') from exc
