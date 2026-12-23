import base64
import hashlib
import json
import struct
from fractions import Fraction
from xml.etree.ElementTree import ParseError

from Services.Composer.composer import validate_score
from Services.IO import lilypond, midi, musicxml
from ..benchmark import canonical, digest

FORMATS = {'musicxml': musicxml, 'lilypond': lilypond, 'midi': midi}
TRANSPORTS = ('ScoreData', 'musicxml', 'lilypond')


def metadata(score, name):
    validate_score(score)
    if type(score['version']) is not int or set(score) != {'version', 'voices'}:
        raise ValueError('native IO ScoreData v1 required')
    ids, durations, seen = [], [], set()
    for voice in score['voices']:
        names, lengths = [], []
        for event in voice:
            eid = event.get('id')
            if not eid or not eid.strip() or not eid.isprintable() or eid in seen:
                raise ValueError('native IO missing or duplicate event ID')
            seen.add(eid)
            duration = event['duration']
            if ('pitch' not in event or not isinstance(duration, list) or len(duration) != 2
                    or any(type(n) is not int or n <= 0 for n in duration)):
                raise ValueError('native IO pitch and duration required')
            names.append(eid)
            lengths.append(duration.copy())
        ids.append(names)
        durations.append(lengths)
    return dict(format=name, source_sha256=digest(score), ids=ids, ids_sha256=digest(ids),
                durations=durations, durations_sha256=digest(durations))


def encode(score, name):
    if name not in TRANSPORTS and name != 'midi':
        raise ValueError('native IO unknown format')
    record = metadata(score, name)
    raw = canonical(score) if name == 'ScoreData' else FORMATS[name].write(score)
    return dict(record, bytes=base64.b64encode(raw).decode('ascii'), bytes_sha256=hashlib.sha256(raw).hexdigest())


def registration(package):
    if not isinstance(package, dict) or not isinstance(package.get('records'), list):
        raise ValueError('native IO package required')
    return dict(package_sha256=digest(package), sources=sorted({row['id'] for row in package['records']}),
                formats=list(FORMATS))


def build_package(sources):
    records = []
    for source in sources:
        score = source['score']
        for name in FORMATS:
            try:
                record = dict(encode(score, name), status='encoded')
            except ValueError as error:
                if name != 'midi':
                    raise
                record = dict(metadata(score, name), status='unsupported', reason=str(error))
            records.append(dict(record, id=source['id']))
    return dict(schema='musiclib.benchmark.v3.native-io', records=records)


def unique_fields(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError('duplicate ScoreData field')
    return result


def decode(record, name):
    try:
        raw = base64.b64decode(record['bytes'], validate=True)
        if hashlib.sha256(raw).hexdigest() != record['bytes_sha256']:
            raise ValueError('original bytes digest')
        if name == 'ScoreData':
            return json.loads(raw.decode('utf-8'), object_pairs_hook=unique_fields)
        return FORMATS[name].read(raw)
    except (ValueError, TypeError, AttributeError, ArithmeticError, ParseError,
            OSError, EOFError, RecursionError, struct.error, LookupError) as error:
        raise ValueError('native IO invalid bytes: '+str(error)) from error


def check_midi(score, decoded):
    notes, ends = [], []
    for track, voice in enumerate(score['voices']):
        cursor = 0
        for event in voice:
            ticks = Fraction(*event['duration']) * midi.PPQN
            if ticks.denominator != 1:
                raise ValueError('native IO MIDI unsupported timing')
            end = cursor + ticks.numerator
            pitch = event['pitch']
            if pitch is not None:
                key = 12 * (pitch['octave'] + 1) + midi.SEMITONES[pitch['letter']] + pitch['alter']
                notes.append(dict(track=track, key=key, start=cursor, end=end))
            cursor = end
        ends.append(cursor)
    notes.sort(key=lambda row: (row['start'], row['key'], row['end'], row['track']))
    actual = [{field: row[field] for field in ('track', 'key', 'start', 'end')} for row in decoded['notes']]
    if actual != notes or [row['end_tick'] for row in decoded['tracks']] != ends:
        raise ValueError('native IO MIDI timing or pitch mismatch')


def check_content(record, score, name):
    if not isinstance(record, dict) or record.get('format') != name:
        raise ValueError('native IO missing payload or wrong format')
    expected = metadata(score, name)
    if (set(record) != {*expected, 'bytes', 'bytes_sha256'}
            or digest({k: record[k] for k in expected}) != digest(expected)):
        raise ValueError('native IO score, ID or duration binding')
    decoded = decode(record, name)
    if name == 'midi':
        check_midi(score, decoded)
        return ['event_ids', 'duration_representation', 'pitch_spelling', 'rest_identity']
    if name != 'ScoreData':
        for voice, ids, durations in zip(decoded['voices'], record['ids'], record['durations'], strict=True):
            for event, eid, duration in zip(voice, ids, durations, strict=True):
                if Fraction(*event['duration']) != Fraction(*duration):
                    raise ValueError('native IO notation duration mismatch')
                event.update(id=eid, duration=duration)
    if digest(decoded) != digest(score):
        raise ValueError('native IO score content mismatch')
    return [] if name == 'ScoreData' else ['event_ids', 'duration_representation']


def verify_response(record, score, name):
    if name not in TRANSPORTS:
        raise ValueError('native IO unsupported scoring format')
    if score is None:
        if record is not None:
            raise ValueError('native IO unexpected payload')
        return
    check_content(record, score, name)


def verify(package, sources, registered):
    if (not isinstance(package, dict) or package.get('schema') != 'musiclib.benchmark.v3.native-io'
            or digest(registration(package)) != digest(registered)):
        raise ValueError('native IO package binding')
    source_map = {source['id']: source['score'] for source in sources}
    if len(source_map) != len(sources):
        raise ValueError('native IO duplicate source')
    expected = {(name, source_id) for source_id in source_map for name in FORMATS}
    observed = []
    for row in package['records']:
        name, source_id = row['format'], row['id']
        key = name, source_id
        if key not in expected:
            raise ValueError('native IO record registration')
        expected.remove(key)
        score = source_map[source_id]
        if name == 'midi' and row.get('status') == 'unsupported':
            try:
                midi.write(score)
            except ValueError as error:
                reference = dict(metadata(score, name), id=source_id, status='unsupported', reason=str(error))
                if digest(reference) != digest(row):
                    raise ValueError('native IO unsupported reason') from error
            else:
                raise ValueError('native IO unsupported source')
            observed.append(dict(format=name, id=source_id, status='unsupported', reason=row['reason']))
            continue
        if row.get('status') != 'encoded':
            raise ValueError('native IO raw bytes required')
        payload = {k: v for k, v in row.items() if k not in ('id', 'status')}
        losses = check_content(payload, score, name)
        observed.append(dict(format=name, id=source_id, status='verified', bytes_sha256=row['bytes_sha256'],
                             events=sum(map(len, row['ids'])), native_loss=losses, scoring_input=False))
    if expected:
        raise ValueError('native IO incomplete format coverage')
    summary = {}
    for name in FORMATS:
        rows = [row for row in observed if row['format'] == name]
        summary[name] = dict(sources=len(rows), verified=sum(row['status']=='verified' for row in rows),
                             unsupported=sum(row['status']=='unsupported' for row in rows),
                             native_loss=sorted({field for row in rows for field in row.get('native_loss', [])}),
                             scoring_input=False)
    return dict(package=digest(package), sources=len(source_map), formats=summary, records=observed)
