import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from Services.Composer import Grammar


JAVA = '''
import imp.lickgen.Grammar;
class Sample {
    public static void main(String[] args) {
        Grammar grammar = new Grammar(args[0]);
        int length = Integer.parseInt(args[1]);
        for (int i = 0; i < Integer.parseInt(args[2]); i++)
            System.out.println("sample=" + grammar.run(0, length, null, false, true, length));
    }
}
'''


def native(java,classpath,source,beats,count):
    with TemporaryDirectory() as folder:
        driver = Path(folder)/'Sample.java'
        driver.write_text(JAVA,encoding='utf-8')
        rules = Path(folder)/'segment.grammar'
        body = [s for s in source.splitlines() if not s.strip().startswith('(rule (P ')]
        body.append(f'(rule (P Y) (Seg{beats}) 1.0)')
        rules.write_text('\n'.join(body)+'\n',encoding='utf-8')
        cmd = [java,'-Djava.awt.headless=true','--class-path',classpath,str(driver),str(rules),str(120*beats),str(count)]
        result = subprocess.run(cmd,capture_output=True,text=True,timeout=180)
        if result.returncode:
            raise RuntimeError(result.stderr[-1200:])
        samples = [s[8:-1].split() for s in result.stdout.splitlines() if s.startswith('sample=(') and s.endswith(')')]
        if len(samples)!=count:
            raise ValueError('missing native samples: '+result.stdout[:240])
        return samples


def decoded(token):
    match = re.fullmatch(r'([CAR])(\d+)(?:/(\d+))?(\.)?',token)
    if not match:
        raise ValueError('unknown terminal '+token)
    d = Fraction(4,int(match[2]))
    if match[3]:
        d *= Fraction(int(match[3])-1,int(match[3]))
    if match[4]:
        d *= Fraction(3,2)
    return match[1],d


def distribution(rows,beats):
    counts = Counter()
    for row in rows:
        if sum(d for _,d in row)!=beats:
            raise ValueError('wrong terminal duration')
        counts[(len(row),any(k=='A' for k,_ in row),any(k=='R' for k,_ in row))]+=1
    return {str(k):v for k,v in sorted(counts.items())}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('grammar',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--java',required=True)
    parser.add_argument('--classpath',required=True)
    parser.add_argument('--count',type=int,default=5000)
    args = parser.parse_args()
    if args.count<1:
        parser.error('positive sample count required')
    text = args.grammar.read_text(encoding='utf-8')
    version = hashlib.sha256(text.encode()).hexdigest()
    args.output.mkdir()
    for beats in (2,4):
        foreign = native(args.java,args.classpath,text,beats,args.count)
        with (args.output/f'native{beats}.json').open('x') as f:
            json.dump(foreign,f)
        valid = [[decoded(t) for t in row] for row in foreign if not ''.join(t[0] for t in row).rstrip('R').endswith('A')]
        if not valid:
            raise ValueError('empty native sample')
        grammar = Grammar.from_improvisor(text,start=f'Seg{beats}',length=beats,version=version)
        records = [grammar.sample(seed=seed)[1] for seed in range(args.count)]
        with (args.output/f'musiclib{beats}.json').open('x') as f:
            json.dump(records,f,separators=(',',':'))
        ours = [[(role,Fraction(*dur)) for role,dur in r['events']] for r in records]
        left,right = distribution(valid,beats),distribution(ours,beats)
        distance = sum(abs(left.get(k,0)/len(valid)-right.get(k,0)/len(ours)) for k in left.keys()|right.keys())/2
        summary = dict(beats=beats,version=version,native_samples=len(foreign),native_rejected=len(foreign)-len(valid),
                       musiclib_samples=sum(r['attempts'] for r in records),musiclib_rejected=sum(r['attempts']-1 for r in records),
                       total_variation=distance)
        print(json.dumps(summary))
        with (args.output/f'distribution{beats}.json').open('x') as f:
            json.dump(dict(summary,native=left,musiclib=right),f)


if __name__=='__main__':
    main()
