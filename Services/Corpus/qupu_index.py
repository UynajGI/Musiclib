"""固定电子底本的卷级位置、句读标记和异文候选。"""
import argparse
import json
import re
from pathlib import Path

from world import qupu, require, source


BODY = (244, 334, 732, 1208, 1712, 2048, 2718, 3280, 3828, 4568, 4902, 5300, 5690, 6482)
MARK = re.compile('【([^】]*)】')
COVERAGE = (
    (42, 0, 3, 0, 2), (196, 0, 31, 0, 184), (235, 0, 42, 0, 219), (249, 0, 20, 0, 232),
    (165, 0, 31, 0, 154), (332, 16, 98, 13, 263), (278, 17, 83, 11, 202), (271, 12, 79, 16, 192),
    (367, 25, 95, 8, 290), (164, 11, 44, 4, 127), (196, 7, 68, 10, 146), (192, 10, 58, 3, 153),
    (393, 24, 121, 14, 292), (127, 8, 40, 4, 86),
)


def index(lines):
    entries = {line: (title, variant) for _, _, line, title, variant in qupu(lines)}
    require(len(entries) == 130 and entries[2054][0] == '卜算子', 'southern incipits')
    volumes = []
    for volume, (start, stop) in enumerate(zip(BODY, [*BODY[1:], len(lines) + 1], strict=True)):
        locations, head, principal = [], None, None
        for n in range(start, stop):
            text = lines[n - 1].strip()
            if not text:
                continue
            bare = MARK.sub('', text)
            marks = [dict(column=m.start() + 1, end=m.end(),
                          kind='rhyme' if '韵' in m[1] else 'line' if '句' in m[1] else 'note')
                     for m in MARK.finditer(text)]
            variant = bare in ('又', '又一体', '又一體')
            if n in entries:
                bare, named = entries[n]
                variant = bool(named)
            title = n in entries or (0 < len(bare) <= 6 and not any(m['kind'] != 'note' for m in marks))
            if title:
                head = n
                if not variant:
                    principal = n
            refs = [i + 1 for i, c in enumerate(text) if c in '合四一上尺工凡六五乙反士']
            locations.append(dict(line=n, head=head, confirmedTitle=n in entries, titleCandidate=title,
                                  variant=variant, variantOf=principal if variant else None, page=None,
                                  marks=marks, glyphCandidates=refs, checkedReading=None))
        summary = dict(volume=volume, directoryLine=volume + 1 if volume else None,
                       first=start, endExclusive=stop, nonblank=len(locations),
                       titles=sum(v['confirmedTitle'] for v in locations),
                       uncertainTitles=sum(v['titleCandidate'] and not v['confirmedTitle'] for v in locations),
                       variants=sum(v['variant'] for v in locations),
                       marked=sum(bool(v['marks']) for v in locations), missingPages=None)
        require(locations and summary['nonblank'] == sum(bool(x.strip()) for x in lines[start - 1:stop - 1]),
                f'volume {volume} text coverage')
        fields = ('nonblank', 'titles', 'uncertainTitles', 'variants', 'marked')
        require(tuple(summary[k] for k in fields) == COVERAGE[volume], f'volume {volume} counts')
        volumes.append(dict(summary=summary, locations=locations))
    require(sum(v['summary']['titles'] for v in volumes) == 130, 'incipit coverage')
    names = ['一','二','三','四','五','六','七','八','九','十','十一','十二','末']
    for i, numeral in enumerate(names, 2):
        require('卷' + numeral in lines[i - 1] and '卷' + numeral in lines[BODY[i - 1] - 1],
                f'directory line {i} and body heading')
    return dict(directory=[dict(volume=i - 1, line=i, start=BODY[i - 1]) for i in range(2, 15)],
                volumes=volumes)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    result = index(source(args.root, 'qupu').decode().splitlines())
    args.output.write_text(json.dumps(result, separators=(',', ':')) + '\n', encoding='utf-8')
    print([v['summary'] for v in result['volumes']])
