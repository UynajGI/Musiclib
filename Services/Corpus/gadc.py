"""按原相对路径连接 GADC 散调片段与声学记录。"""
import argparse
from collections import Counter
import csv
import hashlib
from io import StringIO
import json
from math import fsum, isfinite
from pathlib import Path
from zipfile import ZipFile

from world import require


ARCHIVE = '55165b9a9c96972ef5b5a10c2d265252a09a409da815fc32ad38caf97f3c95a7'
DIGESTS = {
    'segment_metadata': 'd795a3d11e787af50fa17ee6408c68603d3d3c9d0a23698e026cce8bce1c9f71',
    'acoustic_descriptors': 'e60cd4664ff61b2a0722bc61bef34e09f21ca1a302aac7b0f942ca274f872875',
}
FIELDS = ('segment_file_id', 'segment_filename', 'segment_filename_ko', 'relative_path_segment',
          'parent_track_id_inferred', 'segment_index_within_track_inferred', 'duration_sec',
          'sampling_rate_detected', 'audio_read_status', 'primary_instrument',
          'primary_instrument_refined', 'genre_level2', 'manual_review_needed', 'jangdan_inferred')
MEANS = dict(spectral_centroid_mean=2217.02195050, onset_density=3.04537368255,
             tempo_bpm=120.03990651, rms_mean=0.06843926336)


def table(archive, kind):
    member = f'GADC_Zenodo_v1.1.0/data/GADC_{kind}_v1.1.0.csv'
    raw = archive.read(member)
    require(hashlib.sha256(raw).hexdigest() == DIGESTS[kind], member)
    rows = {}
    for number, row in enumerate(csv.DictReader(StringIO(raw.decode('utf-8-sig'))), 1):
        key = row['relative_path_segment']
        require(key and key not in rows and None not in row, f'{kind} record {number}')
        rows[key] = number, row
    require(len(rows) == 8928, kind)
    return rows


def segment(metadata, descriptors):
    left, m = metadata
    right, d = descriptors
    ref = m['segment_file_id']
    require(m['relative_path_segment'] == d['relative_path_segment'], f'{ref} path')
    genres = {key: {row[key] for row in (m, d) if key in row}
              for key in ('genre_level2', 'genre_level2_refined')}
    require(all(values == {'Sanjo'} for values in genres.values()), f'{ref} genre')
    seconds = float(d['duration_sec'])
    delta = abs(seconds - float(m['duration_sec']))
    require(seconds > 0 and delta <= 0.0005, f'{ref} duration')
    readings = {key: float(d[key]) for key in MEANS}
    require(all(isfinite(x) for x in readings.values()), f'{ref} missing descriptor')
    count = float(d['onset_count'])
    require(count.is_integer() and count >= 0, f'{ref} onset count')
    error = abs(readings['onset_density'] - count / seconds)
    require(error < 1e-6, f'{ref} onset density {error}')
    return dict(metadataRecord=left, descriptorRecord=right, metadata={k: m[k] for k in FIELDS},
                descriptors=dict(**readings, duration_sec=seconds, onset_count=int(count),
                                 tempo_valid_flag=d['tempo_valid_flag'], genre_level2_refined='Sanjo'),
                durationDifference=delta, densityDifference=error, sourceStart=None, performer=None,
                school=None, tuning=None, nonghyeon=None, sigimsae=None, phrase=None)


def study(path):
    with path.open('rb') as f:
        require(hashlib.file_digest(f, 'sha256').hexdigest() == ARCHIVE, 'GADC archive')
    with ZipFile(path) as archive:
        meta = table(archive, 'segment_metadata')
        acoustic = table(archive, 'acoustic_descriptors')
    require(meta.keys() == acoustic.keys(), 'record paths')
    require(all(float(row['sampling_rate_detected']) == 22050 for _, row in meta.values()), 'sample rate')
    keys = [k for k, (_, m) in meta.items() if m['genre_level2'] == 'Sanjo']
    rows = [segment(meta[k], acoustic[k]) for k in keys]
    require(len(rows) == len({r['metadata']['segment_file_id'] for r in rows}) == 232, 'segment IDs')
    try:
        segment(meta[keys[0]], acoustic[keys[1]])
    except ValueError as exc:
        require(str(exc).endswith(' path'), 'unexpected mismatch')
    else:
        raise ValueError('misaligned descriptor accepted')
    tracks = {r['metadata']['parent_track_id_inferred'] for r in rows}
    instruments = Counter(r['metadata']['primary_instrument'] for r in rows)
    cycles = Counter(r['metadata']['jangdan_inferred'] for r in rows)
    require(instruments == dict(Piri=62, Haegeum=44, Gayageum=34, Geomungo=34, Daegeum=30, Ajaeng=28),
            'instruments')
    require(cycles == {'Jungmori': 114, 'Jungmori;Jungjungmori': 58, 'Jajinmori': 25,
                       'Gutgeori;Jungmori;Jungjungmori': 24, 'Gutgeori;Eonmori': 6,
                       'Eonmori;Jajinmori': 5}, 'inferred cycles')
    means = {k: fsum(r['descriptors'][k] for r in rows) / len(rows) for k in MEANS}
    require(all(abs(means[k] - target) < 1e-7 for k, target in MEANS.items()), 'descriptor means')
    total = fsum(float(r['metadata']['duration_sec']) for r in rows)
    require(len(tracks) == 221 and abs(total - 2886.475) < 1e-6, 'inferred tracks or duration')
    summary = dict(matched=len(meta), segments=len(rows), inferredTracks=len(tracks),
                   metadataSeconds=total, instruments=instruments, jangdanInferred=cycles,
                   maxDurationDifference=max(r['durationDifference'] for r in rows),
                   maxDensityDifference=max(r['densityDifference'] for r in rows), means=means,
                   tempoFlags=Counter(r['descriptors']['tempo_valid_flag'] for r in rows),
                   reviewFlags=Counter(r['metadata']['manual_review_needed'] for r in rows))
    return dict(sha256=ARCHIVE, tables=DIGESTS, summary=summary, segments=rows)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.archive)
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, ensure_ascii=False, allow_nan=False, indent=2)
    print(json.dumps(report['summary']))
