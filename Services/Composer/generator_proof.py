from __future__ import annotations

from itertools import combinations
from pathlib import Path
import re

from . import composer as c, parallel_proof
from .generator_check import _material, edit_fields, midi, verify_plan
from .generator_harmony import analyze, harmony_parts, local_key, section_cadence_slots, slot, suspension_slots, track
from .generator_plan import Plan, boundary, pair, q, rhythm_options, scale
from .generator_rules import bounds, formal_rules, parallel_rules
from .generator_structure import fragment, valid_window


def _root_parts(data):
    parts = {x['part'] for x in data['controls'] if x['kind'] == 'root'}
    return [(i, part) for i, part in enumerate(data['names']) if part in parts]


def _controls(data):
    for i, rule in enumerate(data['controls']):
        if rule['kind'] in ('scale', 'final', 'downbeat'):
            yield f'control_{rule["kind"]}_{i}', rule
    for i, pref in enumerate(data['preferences']):
        yield f'control_motion_{i}', pref


def _material_rules(data):
    for i, part in enumerate(data['names']):
        if part in data['lines']:
            yield f'material_{i}', i, part, None
        if part in data['rhythms']:
            for bar in range(data['bars']):
                yield f'rhythm_{i}_{bar}', i, part, bar
        if data['edit']:
            yield f'edit_lock_{i}', i, part, None


def _expected(data, fingerings):
    names = ['form_checked', 'allocation_checked']
    if parallel_rules(data):
        names += [f'pair_{b}_{a}_checked' for a, b in combinations(range(len(data['names'])), 2)]
    names.extend(f'rule_{i}_checked' for i, _ in enumerate(formal_rules(data)))
    names.extend(name + '_checked' for name, _ in _controls(data))
    names.extend(name + '_checked' for name, *_ in _material_rules(data))
    if any(x['kind'] == 'root' for x in data['controls']):
        names.append('bass_checked')
        names.extend(f'root_{i}_checked' for i,part in _root_parts(data))
    if data['native']:
        names.append('mode_checked')
    names.extend(f'return_{i}_checked' for i in range(len(data['shares'])))
    if data.get('chorale'):
        names.append('chorale_checked')
    elif 'track' in data:
        names.extend(f'span_{i}_checked' for i in range(len(data['track'])))
    if 'orchestra' in data:
        names.extend(f'chair_{i}_checked' for i in range(len(data['names'])))
    names.extend(f'motive_{i}_checked' for i,_ in enumerate(data.get('motives',[])))
    if data.get('polyphony'):
        names.extend(f'poly_{i}_{j}_checked' for i,j in combinations(range(len(data['names'])),2))
    if data['version'] >= 2:
        from .generator_timeline import declarations
        names.extend(name + '_checked' for name in declarations(data, fingerings))
    return names


def check_coverage(plan, source, *, fingerings=None):
    names = re.findall(r'^theorem (\w+)', source, re.MULTILINE)
    expected = _expected(plan.data, fingerings)
    if sorted(names) != sorted(expected):
        raise ValueError('declaration coverage mismatch: ' + str(sorted(set(expected) ^ set(names))))
    return expected


def _ints(items):
    return '([' + ', '.join(str(x) for x in items) + '] : List Int)'


def _all(exprs):
    return '(' + ' &&\n      '.join(exprs or ['true']) + ')'


def _theme(events, fields, offset):
    values = []
    for e in events:
        k = midi(e)
        if 'pitch' in fields or 'theme' in fields:
            values.extend([int(k is not None), 0 if k is None else k + offset])
        if 'rhythm' in fields or 'theme' in fields:
            d = q(e['duration'])
            values.extend([int(k is not None), d.numerator, d.denominator])
    return _ints(values)


_RULE_DEFS = '''
structure RuleNote where
  idx : Nat
  start : Duration
  stop : Duration
  pitch : SpelledPitch

def ruleNotes (i : Nat) (t : Duration) : List Event → List RuleNote
  | [] => []
  | .rest d :: es => ruleNotes (i+1) (t+d) es
  | .note p d :: es => ⟨i,t,t+d,p⟩ :: ruleNotes (i+1) (t+d) es

abbrev RuleRow := Duration × List Nat × Bool

def rulePitch (a b : Duration) (ok : Int → Bool) (xs : List RuleNote) : List RuleRow :=
  xs.filterMap fun x ↦
    if a < x.stop ∧ x.start < b then some (max a x.start, [x.idx], ok x.pitch.chromatic)
    else none

def ruleTogether (a b : Duration) : List (List RuleNote) → List (Duration × List RuleNote)
  | [] => [(a, [])]
  | xs :: xss => xs.flatMap fun x ↦
    let t := max a x.start
    let u := min b x.stop
    if t < u then (ruleTogether t u xss).map fun ⟨s, ys⟩ ↦ (s, x :: ys)
    else []

def ruleVertical (a b : Duration) (ok : List Int → Bool) (vs : List (List RuleNote)) :
    List RuleRow :=
  (ruleTogether a b vs).map fun ⟨t, xs⟩ ↦
    (t, xs.map RuleNote.idx, ok (xs.map fun x ↦ x.pitch.chromatic))

def ruleMelody (a b : Duration) (ok : Option (Int → Bool)) : List RuleNote → List RuleRow
  | x :: y :: ys =>
    let rest := ruleMelody a b ok (y :: ys)
    if x.idx + 1 = y.idx ∧ a ≤ y.start ∧ y.start < b then
      match ok with
      | some f => (y.start, [x.idx,y.idx], f (y.pitch.chromatic - x.pitch.chromatic)) :: rest
      | none =>
        match ys with
        | z :: _ =>
          if y.idx + 1 = z.idx then
            (y.start, [x.idx,y.idx,z.idx],
              decide (Phrase.Large x.pitch y.pitch → Phrase.Recovered x.pitch y.pitch z.pitch)) :: rest
          else (y.start, [x.idx,y.idx], decide (¬ Phrase.Large x.pitch y.pitch)) :: rest
        | [] => (y.start, [x.idx,y.idx], decide (¬ Phrase.Large x.pitch y.pitch)) :: rest
    else rest
  | _ => []
'''


def _duration(t):
    return f'(NNRat.divNat {t.numerator} {t.denominator})'


def _analysis(a):
    tonic,mode = a['key'].split()
    key = f'⟨⟨.{tonic[0]}, {tonic.count("#")-tonic.count("b")}, 4⟩, .{mode}⟩'
    inv = ('root','first','second','third')[a['inversion']]
    size = 'triad' if len(a['tones'])==3 else 'seventh'
    dom = '.V' if size=='triad' else '.V7'
    if a.get('borrowed'):
        kind = f'.borrowed {a["degree"]} .{size}'
    elif a['applied'] is not None:
        kind = f'.applied {a["applied"]} {dom}'
    elif a['dominant']:
        kind = f'.primary {dom}'
    else:
        kind = f'.natural {a["degree"]} .{size}'
    return f'⟨{key}, {kind}, .{inv}⟩'


_MOTIVE_DEFS = '''
def phraseSlice (a b : Duration) (v : Voice) : Voice :=
  ⟨(timeline v).filterMap fun e ↦
    if a ≤ e.start ∧ e.start < b then some e.event else none⟩

def related (base shift : Int) (invert : Bool) (factor : Duration) (x y : Event) : Bool :=
  decide (x.duration * factor = y.duration) && match x,y with
    | .rest _, .rest _ => true
    | .note p _, .note r _ =>
      decide ((if invert then base - p.chromatic else p.chromatic) + shift = r.chromatic)
    | _, _ => false
'''


def _motive(lines, data, score, item, i, _test):
    a,b,t,factor = (q(item[k]) for k in ('start','end','at','stretch'))
    dur = b-a
    def window(name,p,start,end):
        v = data['names'].index(p)
        lines.append(f'def {name} : Voice := phraseSlice {_duration(start)} {_duration(end)} certifiedScore.voices[{v}]')
        return fragment(c._time_voice(score['voices'][v]),start,end)
    x,y = f'src{i}',f'dst{i}'
    src = window(x,item['part'],a,b)
    dst = window(y,item['target'],t,t+dur*factor)
    ok = valid_window(src,dur) and valid_window(dst,dur*factor)
    axis,shift = item['axis'],item['transpose']
    source = x+'.events'
    if item['reverse']:
        source += '.reverse'
        src.reverse()
    if 'anchors' in item:
        tests = []
        for label,part,start,end in ((x,item['part'],a,b),(y,item['target'],t,t+dur*factor)):
            voice = data['names'].index(part)
            tests.append(f'(timeline certifiedScore.voices[{voice}]).any (fun e ↦ decide (e.start = {_duration(start)}))')
            tests.append(f'decide (Voice.elapsed {label}.events = {_duration(end-start)})')
        for j,k in item['anchors']:
            left = midi(src[j][2]) if j < len(src) else None
            right = midi(dst[k][2]) if k < len(dst) else None
            ok = ok and left is not None and right == (left if axis is None else 2*axis-left)+shift
            base = 'p.chromatic' if axis is None else f'({2*axis}) - p.chromatic'
            tests.append(f'(match ({source}[{j}]? : Option Event), ({y}.events[{k}]? : Option Event) with '
                         f'| some (Event.note p _), some (Event.note r _) => decide ({base} + ({shift}) = r.chromatic) '
                         '| _, _ => false)')
        _test(lines,f'motive_{i}',_all(tests),ok)
        return
    ok = ok and len(src)==len(dst)
    for (l,r,e),(u,v,z) in zip(src,dst):
        k = midi(e)
        expected = None if k is None else (k if axis is None else 2*axis-k)+shift
        ok = ok and (r-l)*factor==v-u and midi(z)==expected
    tests = [f'decide (Voice.elapsed {x}.events = {_duration(dur)})',
             f'decide (Voice.elapsed {y}.events = {_duration(dur*factor)})',
             f'decide ({x}.events.length = {y}.events.length)',
             f'(({source}.zip {y}.events).all (fun p ↦ related ({2*(axis or 0)}) ({shift}) '
             f'{str(axis is not None).lower()} {_duration(factor)} p.1 p.2))']
    if axis is None and factor==1 and not item['reverse']:
        def intervals(row):
            notes = [e['pitch'] for _,_,e in row]
            if len(notes)<2 or not all(notes):
                return None
            degrees = [7*p['octave']+'CDEFGAB'.index(p['letter']) for p in notes]
            return [b-a for a,b in zip(degrees,degrees[1:])]
        same = intervals(src) is not None and intervals(src)==intervals(dst)
        tests.append(f'decide (Phrase.sameMotive {x} {y} = {str(same).lower()})')
    _test(lines,f'motive_{i}',_all(tests),ok)


def _section_cadences(lines, data, report, test):
    from .generator_structure import section_span
    lines.append('''
def closingSpan (t u : Duration) (a : Harmony.Analysis) (label : String) (size : Nat)
    (choices : List (String × Harmony.Analysis × Nat)) : Bool :=
  decide ((label, a, size) ∈ choices) && a.valid &&
    (a.kind.bass? a.key a.inversion).any fun bass ↦ checkSpan t u (pc bass) (fullChord a size)
''')
    slots = section_cadence_slots(data)
    voice = data['names'].index(harmony_parts(data)[0])
    for n, (section, i) in enumerate(slots.items()):
        start, end = section_span(data, section)
        left, right = data['track'][i-1:i+1]
        s, t, u = (_duration(q(x)) for x in (left['start'], right['start'], right['end']))
        checks = [f'decide ({_duration(start)} ≤ {s} ∧ {s} < {t} ∧ {t} < {u} ∧ {u} = {_duration(end)})']
        for j, a, b in ((i-1, s, t), (i, t, u)):
            span = data['track'][j]
            row = report['harmony'][j]
            choices = []
            for symbol in span['choices']:
                chord = analyze(span['key'], symbol)
                choices.append(f'("{symbol}", {_analysis(chord)}, {len(chord["tones"])})')
            checks.append(f'closingSpan {a} {b} analysis{j} "{row["symbol"]}" {len(row["chord"])} '
                          f'[{", ".join(choices)}]')
        form = data['section_cadences'][section]
        checks.append(f'cadenceOK .{form} analysis{i-1} analysis{i} {t} certifiedScore.voices[{voice}]')
        name = f'section_cadence_{n}'
        test(lines, name, _all(checks), report['section_cadences'][n]['valid'])
        yield name


def _library(lines,data,score,report,_test):
    scope = []
    if data.get('chorale'):
        lines.insert(1,'import Syntax.Harmony.Score')
        from .generator_harmony import harmony_windows
        voices = {p:c._time_voice(line) for p,line in zip(data['names'], score['voices'], strict=True)}
        windows = list(harmony_windows(data, voices))
        rows = [f'({_duration(b-a)}, {_analysis(report["harmony"][i]["analysis"])})' for i,a,b in windows]
        lines.append('def harmonicPlan : List (Duration × Harmony.Analysis) := ['+', '.join(rows)+']')
        cadence = data['cadence']
        test = 'Harmony.cadentialScore' if cadence else 'Harmony.checks'
        expr = f'{test} Harmony.chorale certifiedScore harmonicPlan'+(' .'+cadence if cadence else '')
        if len(windows) != len(data['track']) or len({r['key'] for r in data['track']}) > 1:
            cuts = ', '.join(_duration(q(r['start'])) for r in data['track'])
            lines.append(f'def chordStarts : List Duration := [{cuts}]')
            lines.append('''
def regionalStepOK (x y : Harmony.Moment Harmony.Analysis) : Bool :=
  let a := x.label
  let b := y.label
  Harmony.voiceLeading Harmony.chorale x.notes y.notes &&
  if decide (y.start ∈ chordStarts) then
    Harmony.tendencies a b x.notes y.notes &&
    if Harmony.sameKey a.key b.key then Harmony.connects a b else
      match a.kind, b.kind with
      | .applied _ _, .applied _ _ => false
      | .applied _ _, _ => (a.kind.target? a.key).any fun p ↦
          (b.kind.tones b.key).head?.any fun r ↦ p.chromatic % 12 == r.chromatic % 12
      | _, _ => true
  else decide (a = b)

def regionalChorale (xs : List (Harmony.Moment Harmony.Analysis)) : Bool :=
  xs.all (fun x ↦ Harmony.realization Harmony.chorale x.label x.notes) &&
  Harmony.adjacent regionalStepOK xs
''')
            test = 'regionalChorale'
            closing = (f' && Harmony.endsWithCadence .{cadence} '
                       '(xs.filter (fun x ↦ decide (x.start ∈ chordStarts)))') if cadence else ''
            expr = f'(Harmony.readScore certifiedScore harmonicPlan).any (fun xs ↦ regionalChorale xs{closing})'
        failures = {'form_length','spelling','chorale_duration','actual_inversion','chord_tone','register','spacing',
                    'inversion','distribution','function','cadence','resolution','leap','voice_leading','overlap'}
        _test(lines,'chorale',expr,not any(v['kind'] in failures for v in report['violations']))
        scope.append(test)
    if 'track' in data and (not data['chorale'] or data.get('section_cadences')):
        if 'import Syntax.RuleSet' not in lines:
            lines.insert(1,'import Syntax.RuleSet')
        from .generator_timeline import harmonic_voices
        voices = harmonic_voices(data)
        lines.append(f'''
def sounding (t : Duration) (v : Voice) : Option Int := do
  let e ← (timeline v).find? fun e ↦ decide (e.start ≤ t ∧ t < e.stop)
  return (← e.pitch).chromatic

def bassAt (t : Duration) (bass : Int) : Bool :=
  let ks := {voices}.filterMap (sounding t)
  ks.any (fun k ↦ k % 12 == bass && ks.all (fun j ↦ decide (k ≤ j)))

def checkSpan (t u : Duration) (bass : Int) (tones : List Int) : Bool :=
  let ks := {voices}.filterMap (sounding t)
  ks.all (fun k ↦ tones.contains (k % 12)) && bassAt t bass &&
    {voices}.all (fun v ↦ (timeline v).all (fun e ↦
      if t < e.start ∧ e.start < u then bassAt e.start bass else true))
''')
        if data.get('lead_sheet'):
            lines.append(f'''
def leadSheetSpan (t u : Duration) (bass : Int) (tones : List Int) : Bool :=
  bassAt t bass && {voices}.all fun v ↦ (timeline v).all fun e ↦
    if e.start < u ∧ t < e.stop then e.pitch.all (fun p ↦ tones.contains (p.chromatic % 12)) else true
''')
        if data.get('section_cadences'):
            scope.extend(_section_cadences(lines, data, report, _test))
    if 'track' in data and not data['chorale']:
        suspensions = suspension_slots(data)
        if suspensions:
            from .generator_timeline import suspension_at
            lines.append(f'''
def suspendedSpan (t u r : Duration) (bass : Int) (tones : List Int) : Bool :=
  let keys := {voices}.filterMap (sounding t)
  match keys.filter (fun k ↦ !(tones.contains (k % 12))) with
  | [k] => checkSpan t r bass (k % 12 :: tones) && checkSpan r u bass tones
  | _ => false
''')
        for i,row in enumerate(report['harmony']):
            bass = row['analysis']['bass']
            span = f'{_duration(q(row["start"]))} {_duration(q(row["end"]))}'
            expr = f'checkSpan {span} {bass} {_ints(row["chord"])}'
            if data['version'] >= 2:
                predicate = 'leadSheetSpan' if data.get('lead_sheet') else 'checkSpan'
                expr = (f'Harmony.Analysis.valid analysis{i} && '
                        f'{predicate} {span} {bass} (fullChord analysis{i} {len(row["chord"])})')
            supported = not row['outside']
            if i in suspensions:
                voice = score['voices'][data['names'].index(suspensions[i])]
                held, _, release = suspension_at(c._time_voice(voice), q(row['start']), q(row['end']),
                                                 report['harmony'][i-1]['analysis'], row['analysis'])
                supported = (release is not None and row['outside'] == [midi(held)] and
                             all(midi(e) % 12 in row['chord'] for p in harmony_parts(data)
                                 for l, r, e in c._time_voice(score['voices'][data['names'].index(p)])
                                 if l <= release < r and e['pitch']))
                expr = (f'Harmony.Analysis.valid analysis{i} && release{i}.any (fun r ↦ '
                        f'suspendedSpan {span} r {bass} (fullChord analysis{i} {len(row["chord"])}))')
            valid = supported and row['bass'] is not None and all(w['valid'] for w in row['bass_windows'])
            _test(lines,f'span_{i}',expr,valid)
            scope.append(f'lead_sheet:{i}' if data.get('lead_sheet') else f'sonority_and_inversion:{i}')
    if data.get('motives'):
        if 'import Syntax.RuleSet' not in lines:
            lines.insert(1,'import Syntax.RuleSet')
        lines.insert(1,'import Syntax.Phrase.Motive')
        lines.append(_MOTIVE_DEFS)
        for i,item in enumerate(data['motives']):
            _motive(lines,data,score,item,i,_test)
            scope.append(f'motive:{i}')
    if 'orchestra' in data:
        lines.insert(1,'import Syntax.Instruments.Orchestration')
        for i,p in enumerate(data['names']):
            cfg = data['orchestra'][p]
            chair = f'⟨.{cfg["desk"]}, certifiedScore.voices[{i}], .{cfg["technique"]}, 1, fun _ _ ↦ 0⟩'
            notes = {'p:'+e['id'] for e in score['voices'][i] if e['pitch']}
            valid = bool(notes) and not any(v['kind']=='instrument' and v['variables'][0] in notes for v in report['violations'])
            _test(lines,f'chair_{i}',f'Instruments.Chair.valid {chair}',valid)
            scope.append('Instruments.Chair.valid:'+p)
    if data.get('polyphony'):
        lines.insert(1,'import Syntax.Polyphony.Free')
        if 'meters' in data:
            bars = []
            for i, (n, den) in enumerate(data['meters']):
                signature = f'⟨{den.bit_length()-1}, List.replicate {n} 1⟩'
                if i == 0 and data['pickup']:
                    bars.append(f'Musiclib.Meter.pickup {signature} {_duration(q(data["pickup"]))}')
                else:
                    bars.append(f'Musiclib.Meter.full {signature}')
            lines.append(f'def meterPlan : Musiclib.Meter.Plan := ⟨[{", ".join(bars)}]⟩')
        else:
            n,den = data['meter']
            lines.append(f'def meterPlan : Musiclib.Meter.Plan := ⟨List.replicate {data["bars"]} '
                         f'(Musiclib.Meter.full ⟨{den.bit_length()-1}, List.replicate {n} 1⟩)⟩')
        lines.append('def frames := Polyphony.frames meterPlan certifiedScore')
        for i,j in combinations(range(len(data['names'])),2):
            valid = not any(v['kind']==f'poly_{i}_{j}' for v in report['violations'])
            expr = (f'(Polyphony.parallelTimes frames {i} {j}).isEmpty && '
                    f'(Polyphony.inspectPair frames {i} {j}).all (fun d ↦ d.resolution.isSome)')
            _test(lines,f'poly_{i}_{j}',expr,valid)
            scope.append(f'Polyphony.PairValid:{i}:{j}')
    return scope


_DYAD_V1 = '''def ruleVertical (a b : Duration) (ok : Int → Bool) (xs ys : List RuleNote) : List RuleRow :=
  xs.flatMap fun x ↦ ys.filterMap fun y ↦
    let t := max a (max x.start y.start)
    if t < min b (min x.stop y.stop) then
      some (t, [x.idx, y.idx], ok (x.pitch.chromatic - y.pitch.chromatic))
    else none

'''


def _rule_declarations(data, score, results, *, dyad_v1):
    definitions = _RULE_DEFS
    if dyad_v1:
        definitions = definitions[:definitions.index('def ruleTogether')] + _DYAD_V1 + definitions[definitions.index('def ruleMelody'):]
    lines = [definitions]
    indices = {e['id']: j for voice in score['voices'] for j, e in enumerate(voice)}
    for i, result in enumerate(results):
        rule = result['rule']
        scope = ' '.join(map(_duration, bounds(data, rule)))
        voices = [f'(ruleNotes 0 0 certifiedScore.voices[{data["names"].index(p)}].events)'
                  for p in rule['parts']]
        kind = rule['kind']
        if kind == 'leap-recovery':
            expr = f'ruleMelody {scope} none {voices[0]}'
        elif kind == 'sonority':
            values = '(vs.map (fun v ↦ v % 12))' if rule['modulo_octave'] else 'vs'
            test = f'(fun vs ↦ ({rule["allowed"]} : List (List Int)).contains {values})'
            expr = f'ruleVertical {scope} {test} [{", ".join(voices)}]'
        else:
            value = '(v % 12)' if rule['modulo_octave'] else 'v'
            test = f'(fun v ↦ {_ints(rule["allowed"])}.contains {value})'
            if kind == 'vertical' and dyad_v1:
                expr = f'ruleVertical {scope} {test} {voices[0]} {voices[1]}'
            elif kind == 'vertical':
                dyad = f'(fun vs ↦ match vs with | [x,y] => {test} (x-y) | _ => false)'
                expr = f'ruleVertical {scope} {dyad} [{", ".join(voices)}]'
            elif kind == 'melodic':
                expr = f'ruleMelody {scope} (some {test}) {voices[0]}'
            else:
                expr = f'rulePitch {scope} {test} {voices[0]}'
        rows = []
        for item in result['checks']:
            ids = [indices[e] for e in item['events']]
            rows.append(f'({_duration(q(item["start"]))}, {ids}, {str(item["valid"]).lower()})')
        w = q(rule.get('weight', 0))
        cost = q(result['exact_cost'])
        name = f'rule_{i}'
        accepted = rule['severity'] == 'soft' or result['hits'] == 0
        hard = str(rule['severity'] == 'hard').lower()
        lines.extend([f'def {name} := {expr}',
                      f'def {name}_hits := ({name}.filter (fun r ↦ !r.2.2)).length',
                      f'theorem {name}_checked :',
                      f'    {name} = [{", ".join(rows)}] ∧',
                      f'    decide ({hard} = false ∨ {name}_hits = 0) = {str(accepted).lower()} ∧',
                      f'    {name}_hits * {w.numerator} * {cost.denominator} = {cost.numerator} * {w.denominator} :=',
                      '  by decide +kernel'])
    return lines


_MATERIAL_DEFS = '''
abbrev MaterialTest := Duration × (Option Int → TimedEvent → Bool)

def materialMatch : Option Int → List TimedEvent → List MaterialTest → Bool
  | _, [], [] => true
  | prev, e :: es, (d, test) :: ts =>
    decide (e.event.duration = d) && test prev e &&
      materialMatch ((e.pitch.map SpelledPitch.chromatic).or prev) es ts
  | _, _, _ => false

def rhythmMatch (v : Voice) (a b : Duration) (carry exact : Bool)
    (choices : List (List MaterialTest)) : Bool :=
  let es := timeline v
  let xs := es.filter fun e ↦ decide (a ≤ e.start ∧ e.start < b)
  let prev := if carry then
      ((es.filter fun e ↦ decide (e.start < a)).filterMap fun e ↦
        e.pitch.map SpelledPitch.chromatic).getLast?
    else none
  (!exact || (xs.head?.any fun e ↦ decide (e.start = a)) &&
    (xs.getLast?.any fun e ↦ decide (e.stop = b))) && choices.any (materialMatch prev xs)
'''


_EDIT_DEFS = '''
abbrev EditWindow := Duration × Duration × List Nat

def editOpen (ws : List EditWindow) (locked : List Nat) (e : TimedEvent) (field : Nat) : Bool :=
  !locked.contains field && ws.any fun w ↦
    decide (w.1 ≤ e.start ∧ e.stop ≤ w.2.1) && w.2.2.contains field

def editMatch (ws : List EditWindow) (locked beforeIds afterIds : List Nat)
    (before after : Voice) : Bool :=
  let xs := timeline before
  let ys := timeline after
  let old := beforeIds.zip xs
  let curr := afterIds.zip ys
  let writable := editOpen ws locked
  let whole := fun e ↦ [0, 1, 2, 3].all (writable e)
  decide (beforeIds.length = xs.length ∧ afterIds.length = ys.length) &&
    (old.all fun (i, x) ↦
      match curr.find? (fun p ↦ p.1 == i) with
      | none => whole x
      | some (_, y) =>
        let can := fun j ↦ writable x j && writable y j
        (decide (x.start = y.start) || can 0) &&
        (decide (x.event.duration = y.event.duration) || can 1) &&
        (decide (x.pitch = y.pitch) || can 2) &&
        (x.pitch.isSome == y.pitch.isSome || can 3)) &&
    curr.all fun (i, y) ↦ beforeIds.contains i || whole y
'''


def _material_test(item, voice, scales, chords):
    duration = _duration(q(item['duration']))
    tests = []
    if item.get('id') or 'fixed' in item:
        def metadata(e):
            return {k: v for k, v in e.items() if k not in ('pitch', 'duration')}
        indices = [i for i, e in enumerate(voice) if (not item.get('id') or e['id'] == item['id'])
                   and ('fixed' not in item or metadata(e) == metadata(item['fixed']))]
        tests.append(f'({indices} : List Nat).contains e.index')
    if item['rest']:
        tests.append('e.pitch.isNone')
    elif 'pitch' in item:
        p = item['pitch']
        letter = c.safe_lean_identifier(p['letter'])
        tests.append(f'decide (e.pitch = some ⟨.{letter}, {p["alter"]}, {p["octave"]}⟩)')
    elif 'domain' in item:
        tests.append(f'e.pitch.any (fun p ↦ {_ints(item["domain"])}.contains p.chromatic)')
    elif 'relative' in item:
        rel = item['relative']
        direction, offset = rel.get('direction', 1), rel.get('offset', 0)
        if rel['reference'] == 'previous':
            tests.append(f'e.pitch.any (fun p ↦ prev.any fun x ↦ decide (p.chromatic - x = ({direction * rel["value"]})))')
        else:
            choices = scales if rel['reference'] == 'degree' else chords
            tests.append(f'e.pitch.any (fun p ↦ let k := ({direction}) * (p.chromatic - ({offset})); '
                         f'decide (0 ≤ k ∧ k ≤ 127) && (({choices} : List (Duration × List Int)).reverse.find? '
                         f'(fun s ↦ decide (s.1 ≤ e.start))).any (fun s ↦ s.2[{rel["value"] - 1}]? == some (k % 12)))')
    else:
        tests.append('e.pitch.isSome')
    prev = 'prev' if item.get('relative', {}).get('reference') == 'previous' else '_'
    return f'({duration}, fun {prev} e ↦ {_all(tests)})'


_EDIT_FIELDS = ('onset', 'duration', 'pitch', 'rest')


def _edit_check(data, score, part, i):
    old = data['edit']['score']['voices'][i]
    new = score['voices'][i]
    keys = {e['id']: j for j, e in enumerate(old + new)}
    before, after = ([keys[e['id']] for e in line] for line in (old, new))
    fields = data['locks'].get(part, [])
    windows = [w for w in data['edit']['windows'] if w['part'] == part]
    def codes(names):
        return [j for j, field in enumerate(_EDIT_FIELDS) if field in names]
    slots = [f'({_duration(q(w["start"]))}, {_duration(q(w["end"]))}, {codes(w["fields"])})' for w in windows]
    expr = (f'editMatch [{", ".join(slots)}] {codes(fields)} {before} {after} '
            f'parentScore.voices[{i}] certifiedScore.voices[{i}]')
    x, y = ({e['id']: (a, b, e) for a, b, e in c._time_voice(line)} for line in (old, new))
    checks = []
    for eid in keys:
        if eid in x and eid in y:
            a, b, p = x[eid]
            u, v, r = y[eid]
            allowed = edit_fields(data, part, a, b) & edit_fields(data, part, u, v)
            changed = {k for k in ('pitch', 'duration') if p[k] != r[k]}
            if a != u:
                changed.add('onset')
            if (p['pitch'] is None) != (r['pitch'] is None):
                changed.add('rest')
        else:
            a, b, _ = (x if eid in x else y)[eid]
            allowed = edit_fields(data, part, a, b)
            changed = set(_EDIT_FIELDS)
        checks.append(dict(event=eid, allowed=sorted(allowed), fields=sorted(changed - allowed), valid=changed <= allowed))
    return expr, dict(part=part, locks=fields, windows=windows), checks


def _material_proof(lines, data, score, report, rules, test, rows):
    if 'import Syntax.RuleSet' not in lines:
        lines.insert(1, 'import Syntax.RuleSet')
    lines.append(_MATERIAL_DEFS)
    if data['edit']:
        lines.append(f'def parentScore : Score := {c.lean_score_literal(data["edit"]["score"])}')
        lines.append(_EDIT_DEFS)
    chords = [row['chord'] for row in report['harmony']]
    spans = track(data)
    scales = _control_domains([dict(start=s['start'], pcs=scale(s['key'])) for s in spans], 'pcs')
    tones = _control_domains([dict(start=s['start'], pcs=k) for s, k in zip(spans, chords, strict=True)], 'pcs')
    for name, i, part, bar in rules:
        voice = score['voices'][i]
        line = c._time_voice(voice)
        target = f'certifiedScore.voices[{i}]'
        if name.startswith('edit_lock_'):
            expr, params, checks = _edit_check(data, score, part, i)
            valid = all(x['valid'] for x in checks)
            test(lines, name, expr, valid)
            if rows is not None:
                rows.append((name, 'edit_lock', params, checks, 'generator_check.edit_errors'))
            continue
        previous = None
        exact = True
        if bar is None:
            options = [data['lines'][part]]
            segment = line
            kind = 'material'
        else:
            kind = 'rhythm'
            a, b = boundary(data, bar), boundary(data, bar + 1)
            segment = [(u, v, e) for u, v, e in line if a <= u < b]
            options = rhythm_options(data, part, bar)
            if data['version'] >= 2:
                previous = next((midi(e) for u, _, e in reversed(line) if u < a and e['pitch']), None)
            if data['version'] >= 3:
                exact = bool(segment and segment[0][0] == a and segment[-1][1] == b)
        matches = [j for j, items in enumerate(options) if exact and _material(items, segment, chords, data, previous)]
        specs = ['[' + ', '.join(_material_test(item, voice, scales, tones) for item in items) + ']'
                 for items in options]
        if bar is None:
            expr = f'materialMatch none (timeline {target}) {specs[0]}'
        else:
            expr = (f'rhythmMatch {target} {_duration(a)} {_duration(b)} {str(data["version"] >= 2).lower()} '
                    f'{str(data["version"] >= 3).lower()} [{", ".join(specs)}]')
        test(lines, name, expr, bool(matches))
        if rows is not None:
            params = dict(part=part, bar=bar, choices=options)
            checks = [dict(events=[e['id'] for _, _, e in segment], matches=matches, valid=bool(matches))]
            rows.append((name, kind, params, checks, 'generator_check._material'))


_CONTROL_DEFS = '''
def controlNotes (v : Voice) : List (Duration × Int) :=
  (timeline v).filterMap fun e ↦ e.pitch.map fun p ↦ (e.start, p.chromatic)

def controlScale (scales : List (Duration × List Int)) (degree : Option Nat)
    (v : Voice) : List Bool :=
  let notes := controlNotes v
  let xs := if degree.isSome then notes.getLast?.toList else notes
  xs.map fun x ↦
    (scales.reverse.find? fun s ↦ decide (s.1 ≤ x.1)).any fun s ↦
      match degree with
      | none => s.2.contains (x.2 % 12)
      | some i => s.2[i - 1]? == some (x.2 % 12)

def controlDownbeats (beats : List (Duration × List Int)) (v : Voice) : List Bool :=
  beats.map fun b ↦
    ((timeline v).find? fun e ↦ decide (e.start ≤ b.1 ∧ b.1 < e.stop)).any fun e ↦
      e.pitch.any fun p ↦ b.2.contains (p.chromatic % 12)

def controlMotion (v : Voice) : List Nat :=
  let keys := (controlNotes v).map Prod.snd
  keys.zipWith (fun x y ↦ (y - x).natAbs) keys.tail
'''


def _control_domains(rows, key):
    return '[' + ', '.join(f'({_duration(q(r["start"]))}, {r[key]})' for r in rows) + ']'


def _control_checks(data, score, report):
    terms = iter(t for t in report['terms'] if t.get('preference_id') == 'motion' and t['unit'] == 'semitone')
    for name, rule in _controls(data):
        part, kind = rule['part'], rule['kind']
        index = data['names'].index(part)
        voice = f'certifiedScore.voices[{index}]'
        line = c._time_voice(score['voices'][index])
        notes = [(a, e) for a, _, e in line if midi(e) is not None]
        params = dict(part=part)
        instances = []
        if kind == 'motion':
            term = next(terms)
            params.update(weight=rule['weight'], unit=term['unit'])
            for (_, x), (t, y) in zip(notes, notes[1:]):
                instances.append(dict(events=[x['id'], y['id']], start=pair(t), raw_cost=abs(midi(y) - midi(x))))
            yield name, kind, params, instances, f'controlMotion {voice}', term
            continue
        if kind == 'downbeat':
            beats = []
            cursor = 0
            for bar in range(int(bool(data.get('pickup'))), data['bars']):
                t = boundary(data, bar)
                i = slot(data, t)
                chord = report['harmony'][i]['chord']
                beats.append(dict(bar=bar, start=pair(t), slot=i, chord=chord))
                while cursor < len(line) and line[cursor][1] <= t:
                    cursor += 1
                event = line[cursor][2] if cursor < len(line) else None
                k = midi(event) if event else None
                instances.append(dict(beats[-1], event=event['id'] if event else None, key=k,
                                      valid=k is not None and k % 12 in chord))
            params.update(grid='score', downbeats=beats)
            expr = f'controlDownbeats {_control_domains(beats, "chord")} {voice}'
        else:
            scales: list[dict] = []
            for span in track(data):
                if not scales or scales[-1]['key'] != span['key']:
                    scales.append(dict(start=span['start'], key=span['key'], scale=scale(span['key'])))
            params.update(scales=scales)
            degree = 'none'
            if kind == 'final':
                params.update(degree=rule['degree'])
                degree = f'(some {rule["degree"]})'
                notes = notes[-1:]
            for t, event in notes:
                key = local_key(data, t)
                allowed = scale(key)
                if kind == 'final':
                    allowed = [allowed[rule['degree'] - 1]]
                k = midi(event)
                instances.append(dict(event=event['id'], start=pair(t), key=k, local_key=key, allowed=allowed,
                                      valid=k % 12 in allowed))
            expr = f'controlScale {_control_domains(scales, "scale")} {degree} {voice}'
        yield name, kind, params, instances, expr, None


def _control_proof(lines, data, score, report, rows):
    if 'import Syntax.RuleSet' not in lines:
        lines.insert(1, 'import Syntax.RuleSet')
    lines.append(_CONTROL_DEFS)
    for name, kind, params, instances, expr, term in _control_checks(data, score, report):
        declaration = name + '_checked'
        lines.extend([f'def {name} := {expr}', f'theorem {declaration} :'])
        if term is not None:
            distances = [r['raw_cost'] for r in instances]
            weight, cost = q(params['weight']), q(term['exact_cost'])
            lines.extend([f'    {name} = {distances} ∧ {name}.sum = {term["raw_cost"]} ∧',
                          f'    {name}.sum * {weight.numerator} * {cost.denominator} = '
                          f'{cost.numerator} * {weight.denominator} := by decide +kernel'])
            errors = 0
            truth = sum(distances) == term['raw_cost'] and sum(distances) * weight == cost
            severity = 'soft'
        else:
            values = [r['valid'] for r in instances]
            errors = values.count(False) + int(kind == 'final' and not values)
            truth = errors == 0
            verdict = f'{name} == [true]' if kind == 'final' else f'{name}.all id'
            lines.extend([f'    {name} = {str(values).lower()} ∧',
                          f'    ({verdict}) = {str(truth).lower()} := by decide +kernel'])
            severity = 'hard'
        if rows is not None:
            rule = dict(id=name, kind=kind, parameters=params, severity=severity)
            row = dict(rule=rule, instances=instances, count=len(instances), violations=errors,
                       truth=truth if instances or errors else None, declaration=declaration,
                       source='generator_check.verify_plan', generation=severity, evidence='direct', expression=expr,
                       cost=[0, 1] if instances else None)
            if term is not None:
                row.update(raw_cost=term['raw_cost'], cost=term['exact_cost'] if instances else None)
            rows.append(row)


def _bass_proof(lines, data, report, test):
    from .generator_timeline import harmonic_voices
    if 'import Syntax.RuleSet' not in lines:
        lines.insert(1, 'import Syntax.RuleSet')
    spans = track(data)
    roots = [f'({_duration(q(span["start"]))}, {row["chord"][0]})'
             for span,row in zip(spans,report['harmony'],strict=True)]
    bars = [_duration(boundary(data,i)) for i in range(data['bars'])]
    lines.append(f'''
def rootSchedule : List (Duration × Int) := [{', '.join(roots)}]

def rootAt (t : Duration) : Option Int :=
  (rootSchedule.reverse.find? fun r ↦ decide (r.1 ≤ t)).map Prod.snd

def rootSounding (t : Duration) (v : Voice) : Option Int := do
  let e ← (timeline v).find? fun e ↦ decide (e.start ≤ t ∧ t < e.stop)
  return (← e.pitch).chromatic

def lowestIsRoot (r : Duration × Int) : Bool :=
  let ks := {harmonic_voices(data)}.filterMap (rootSounding r.1)
  ks.any fun k ↦ k % 12 == r.2 && ks.all (fun j ↦ decide (k ≤ j))

def playsRoots (v : Voice) : Bool :=
  (timeline v).all (fun e ↦ e.pitch.all fun p ↦ rootAt e.start == some (p.chromatic % 12)) &&
    [{', '.join(bars)}].all (fun t ↦ (rootSounding t v).any fun k ↦ rootAt t == some (k % 12))
''')
    failed = {v['part'] for v in report['violations'] if v['kind']=='root'}
    test(lines, 'bass', 'rootSchedule.all lowestIsRoot',
         not any(v['kind']=='actual_bass' for v in report['violations']))
    for i,part in _root_parts(data):
        valid = part not in failed
        if data['version']==1 and q(report['totals'][i])!=boundary(data,data['bars']):
            valid = False
        test(lines, f'root_{i}', f'playsRoots certifiedScore.voices[{i}]', valid)


def generator_certificate(plan, score, harmony):
    return _certificate(plan, score, harmony, verify_plan(plan, score, harmony), None)


def _certificate(plan, score, harmony, report, facts, *, dyad_v1=False, fingering_v1=False,
                 cadence_v1=False, legacy_relative=False, legacy_path=False, legacy_path_workload=False,
                 legacy_path_summary=False, legacy_bass=False, legacy_controls=False, control_rows=None,
                 legacy_material=None, material_rows=None):
    legacy_path_summary = legacy_path_summary or legacy_path or legacy_path_workload
    if legacy_material is None:
        legacy_material = legacy_controls or legacy_path_summary or legacy_bass or legacy_relative
    def _test(lines, name, expr, result):
        if facts is not None:
            facts[name] = (expr, result)
        lines.extend([f'theorem {name}_checked :', f'    ({expr}) = {str(result).lower()} := by decide +kernel'])

    data = plan.data
    plan_sha256 = c.digest(data)
    if fingering_v1:
        data.pop('fingerings')
        report = {k: v for k, v in report.items() if k != 'fingerings'}
    if cadence_v1:
        data.pop('section_cadences')
    if fingering_v1 or cadence_v1:
        plan = Plan.restore(data)
    lines = ['import Services.Validation.Check', 'open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint',
             'namespace ComposerProof', 'set_option maxRecDepth 16384', 'set_option maxHeartbeats 20000000',
             f'def certifiedScore : Score := {c.lean_score_literal(score)}']
    beats = boundary(data, data['bars'])
    lines.append(f'def expectedBeats : Duration := NNRat.divNat {beats.numerator} {beats.denominator}')
    _test(lines, 'form', 'certifiedScore.voices.all (fun v ↦ decide (Voice.elapsed v.events = expectedBeats))',
          all(q(x) == beats for x in report['totals']))
    ranges = []
    for part, voice in zip(data['names'], score['voices']):
        lo, hi = data['parts'][part]
        values = _ints([midi(e) for e in voice if midi(e) is not None])
        ranges.append(f'({values}.all (fun k ↦ decide ({lo} ≤ k ∧ k ≤ {hi})))')
    _test(lines, 'allocation', _all(ranges), not any(x['kind'] == 'range' for x in report['violations']))
    if parallels := parallel_rules(data):
        weight = c._parallel_weight(parallels[0])
        lines.extend(parallel_proof.declarations(score, report['parallels'], weight))
    if 'formal_rules' in report:
        lines.insert(1, 'import Syntax.Phrase.Melody')
        lines.extend(_rule_declarations(data, score, report['formal_rules'], dyad_v1=dyad_v1))
    controls = [] if legacy_controls else list(_controls(data))
    if controls:
        _control_proof(lines, data, score, report, control_rows)
    materials = [] if legacy_material else list(_material_rules(data))
    if materials:
        _material_proof(lines, data, score, report, materials, _test, material_rows)
    if _root_parts(data) and not legacy_bass:
        _bass_proof(lines, data, report, _test)
    elif _root_parts(data):
        checks = []
        for row in report['harmony']:
            values, low, root = _ints(row['actual']), row['bass'], row['chord'][0]
            checks.append('false' if low is None else
                          f'({values}.contains ({low}) && {values}.all (fun k ↦ decide (({low}) ≤ k)) && '
                          f'decide ((({low}) : Int) % 12 = {root}))')
        _test(lines, 'bass', _all(checks), not any(x['kind'] == 'actual_bass' for x in report['violations']))
    for i, row in enumerate(report['returns'] if data['version'] == 1 else []):
        link = row['link']
        fields = link['fields']
        a = _theme(row['source'], fields, link['transpose'])
        b = _theme(row['target'], fields, 0)
        _test(lines, f'return_{i}', f'decide ({a} = {b})', row['valid'])
    if data['native']:
        cfg = data['native']
        names = list(cfg['degrees'])
        checks = []
        for i, row in enumerate(report['native']):
            degree = row['degree']
            pc = cfg['degrees'].get(degree, -1)
            index = names.index(degree) if degree in names else -1
            onset = q(row['onset']) / q(cfg['cycle'])
            checks.append(f'decide ((({row["key"]}) : Int) % 12 = ({pc}))')
            checks.append(f'decide ({onset.numerator} % {onset.denominator} ≠ 0 ∨ (({index}) : Int) = {names.index(cfg["landing"])})')
            if i:
                checks.append(f'({_ints([names.index(x) for x in row["allowed"]])}.contains ({index}))')
        _test(lines, 'mode', _all(checks or ['false']), bool(checks) and all(x['valid'] for x in report['native']))
    library = []
    if data['version'] >= 2:
        from .generator_timeline import emit
        library.extend(emit(lines, data, score, report, _analysis, _test,
                            include_relative=not legacy_relative, include_path_changes=not legacy_path,
                            include_path_workloads=not legacy_path_workload, include_path_summary=not legacy_path_summary))
    library.extend(_library(lines,data,score,report,_test))
    lines.append('end ComposerProof')
    source = '\n'.join(lines) + '\n'
    if legacy_relative or legacy_path_summary or legacy_bass or legacy_controls or legacy_material:
        expected = [name for name in _expected(data, report.get('fingerings'))
                    if not (legacy_material and name.startswith(('material_', 'rhythm_', 'edit_lock_')))
                    if not (legacy_controls and name.startswith('control_'))
                    if not (legacy_bass and name.startswith('root_'))
                    if not (legacy_path_summary and name in ('path_playability_checked', 'path_boundary_checked', 'path_breath_checked'))
                    if not (legacy_relative and name.startswith('relative_'))
                    and not (legacy_path and name.startswith(('path_switch_', 'path_workload_')))
                    and not (legacy_path_workload and name.startswith('path_workload_'))]
        if sorted(re.findall(r'^theorem (\w+)', source, re.MULTILINE)) != sorted(expected):
            raise ValueError('legacy declaration coverage mismatch')
    else:
        expected = check_coverage(plan, source, fingerings=report.get('fingerings'))
    projected = ['range']
    library.extend(name for name, _ in controls)
    library.extend(name for name, *_ in materials)
    if materials:
        if data['rhythms']:
            projected.append('rhythm_boundaries')
        if data['edit']:
            projected.append('edit_event_identity')
        items = [r for line in data['lines'].values() for r in line]
        items.extend(r for p in data['rhythms'] for b in range(data['bars'])
                     for line in rhythm_options(data, p, b) for r in line)
        if any(r.get('id') or 'fixed' in r for r in items):
            projected.append('material_event_identity_and_metadata')
        if any(r.get('relative', {}).get('reference') in ('degree', 'chord') for r in items):
            projected.append('material_scale_and_chord_domains')
    if any(rule['kind'] in ('scale', 'final') for _, rule in controls):
        projected.append('local_scale_domains')
    if any(rule['kind'] == 'downbeat' for _, rule in controls):
        projected.append('score_boundaries_and_chord_domains')
    if data['version'] == 1 and any(name.startswith('return_') for name in expected):
        projected.append('transformed_events')
    if 'bass_checked' in expected:
        projected.append('actual_bass' if legacy_bass else 'root_schedule')
        if not legacy_bass:
            library.append('actual_bass')
            library.extend('root:'+part for _,part in _root_parts(data))
    path_loads = any(name.startswith('path_workload_') for name in expected)
    path_changes = 'path_playability_checked' in expected or path_loads or any(name.startswith('path_switch_') for name in expected)
    if path_changes or any(name.startswith(('switch_', 'workload_', 'fingering_')) for name in expected):
        projected.append('performance_clock')
    if path_changes:
        projected.append('media_path_section_bounds')
    if any(name.startswith('part_downbeat_') for name in expected):
        projected.append('part_boundaries_and_chord_domains')
    if 'mode_checked' in expected:
        projected.append('native_path_and_cycle')
    direct = ['form_length']
    if any(name.startswith('pair_') for name in expected):
        direct.append('parallel-perfect')
    direct.extend('rule:' + r['id'] for r in formal_rules(data))
    direct.extend(library)
    python_only = ['performance', 'allocation_identity', 'section_connections']
    if data['version'] == 1:
        python_only.insert(0, 'grammar')
        if 'track' in data and not data['chorale']:
            python_only.extend(['functional_progression','resolution'])
        python_only.extend(k for k in ('textures','contours','phrases') if data.get(k))
    elif data['grammars'] or data.get('phrases'):
        python_only.extend(['production_expansion', 'selected_derivation'])
    if data.get('figured'):
        python_only.extend(['figure_resolution','figure_motion','figure_spacing','figure_distribution'])
    if 'layers' in data and not (data['version']>=2 and data.get('window_proof')==1):
        python_only.append('sounding_parts')
    if legacy_material and any(isinstance(domain,dict) for domain in data['rhythms'].values()):
        python_only.append('rhythm_map')
    if materials and data['edit']:
        python_only.extend(['edit_harmony', 'edit_part_assignment', 'edit_event_metadata'])
    if data.get('priorities'):
        python_only.append('lexicographic_objective')
    if data.get('bindings'):
        python_only.append('material_binding')
    if 'ensemble' in data:
        python_only.extend(['player_assignment','playability','written_pitch'])
    if legacy_path_summary and data.get('media', {}).get('check_players'):
        python_only.append('path_playability')
        if path_changes:
            python_only.extend(['path_boundary', 'path_breath'])
            if not path_loads:
                python_only.append('path_workload')
    if data.get('performance', {}).get('sustain'):
        python_only.append('sustain_pedal')
    if 'lyrics' in data:
        python_only.append('lyric_text')
    if fingering_v1:
        python_only.append('string_fingering')
    elif 'fingerings' in data:
        python_only.append('string_fingering_search')
    if cadence_v1:
        python_only.append('section_cadences')
    elif data.get('section_cadences'):
        projected.append('section_bounds_and_chord_domains')
    if legacy_relative and 'string_fingering_lean' not in report['coverage']['unverified']:
        python_only.append('relative_transform')
    elif any(name.startswith('relative_') for name in expected):
        projected.append('relative_scale_and_chord_domains')
    uncovered = ['domain_optimality','listening']
    if (data['version'] == 1 and not data.get('chorale')) or not data.get('cadence'):
        uncovered.insert(0,'full_cadence')
    return dict(source=source, expected=expected, source_sha256=c.digest(source),
                status='source_generated', program=report['status'], score_sha256=c.digest(score),
                plan_sha256=plan_sha256, harmony=harmony, scope=dict(score=direct, projected=projected,
                python_only=python_only, uncovered=uncovered))


def check_axioms(axioms, names):
    if not isinstance(axioms, dict) or set(axioms) != set(names):
        raise ValueError('audit declaration set mismatch')
    for name, used in axioms.items():
        if (not isinstance(used, list)
                or any(type(v) is not str or v not in ('propext','Classical.choice','Quot.sound') for v in used)
                or len(set(used)) != len(used)):
            raise ValueError(f'unexpected axioms in audit for {name}: {used}')


def evidence_coverage(plan, score, harmony, *, audit=None):
    data = plan.data
    report = verify_plan(plan,score,harmony)
    facts: dict[str, tuple[str, bool]] = {}
    control_rows: list[dict] = []
    material_rows: list[tuple] = []
    cert = _certificate(plan,score,harmony,report,facts,control_rows=control_rows,material_rows=material_rows)
    audit_status = 'pending'
    if audit is not None:
        if (not isinstance(audit, dict) or audit.get('status') != 'kernel_and_axioms_checked'
                or any(audit.get(k) != v for k,v in cert.items() if k != 'status')):
            raise ValueError('audit does not match plan, score, harmony or declarations')
        check_axioms(audit.get('axioms'), ('ComposerProof.'+x for x in cert['expected']))
        audit_status = 'external_report_checked'
    rows = []
    missing = []
    def checked(name, kind, parameters, instances, source, errors, *, evidence='direct'):
        expr, truth = facts[name]
        rule = dict(id=name, kind=kind, parameters=parameters, severity='hard')
        rows.append(dict(rule=rule, instances=instances, count=len(instances), truth=truth if instances else None,
                         violations=errors, cost=[0, 1] if instances else None, declaration=name+'_checked',
                         source=source, generation='hard', expression=expr, evidence=evidence))
        if not instances:
            missing.append(dict(rule=name, reason='no_applicable_events'))

    parallels = parallel_rules(data)
    if parallels and len(data['names']) < 2:
        missing.append(dict(rule='parallel-perfect', reason='no_voice_pairs'))
    if parallels or data.get('polyphony'):
        for i,j in combinations(range(len(data['names'])), 2):
            parts = [data['names'][i], data['names'][j]]
            simultaneous = []
            transitions = []
            previous = []
            for window in report['windows']:
                notes = [note for note in window['active'] if note['voice'] in (i,j)]
                if len(notes) == 2:
                    simultaneous.append(dict(start=window['start'], end=window['end'], notes=notes))
                    if len(previous) == 2 and all(a['index'] != b['index'] for a,b in zip(previous, notes)):
                        transitions.append(dict(start=window['start'], before=previous, after=notes))
                previous = notes
            if data.get('polyphony'):
                name = f'poly_{i}_{j}'
                meter = {key: data[key] for key in ('meter', 'meters', 'pickup') if key in data}
                checked(name, 'polyphony', dict(parts=parts, **meter), simultaneous, 'generator_structure.counterpoint',
                        int(not facts[name][1]))
            if parallels:
                name = f'pair_{j}_{i}'
                hits = [hit for hit in report['parallels'] if hit['voices'] == [i,j]]
                rule = dict(parallels[0], parts=parts)
                weight = c._parallel_weight(rule)
                cost = len(hits)*weight if weight is not None else 0
                rows.append(dict(rule=rule, instances=transitions, count=len(transitions), findings=hits,
                                 violations=len(hits), truth=not hits if transitions else None,
                                 cost=[cost.numerator,cost.denominator] if transitions else None,
                                 declaration=name+'_checked', source='composer._parallel_windows',
                                 generation=rule['severity'], evidence='direct'))
                if not transitions:
                    missing.append(dict(rule=rule['id'], parts=parts, reason='no_applicable_events'))
    if 'bass_checked' in cert['expected']:
        schedule = [dict(start=span['start'], root=row['chord'][0])
                    for span,row in zip(track(data), report['harmony'], strict=True)]
        checked('bass', 'actual_bass', dict(parts=harmony_parts(data), schedule=schedule), report['harmony'],
                'generator_check.verify_plan', sum(v['kind']=='actual_bass' for v in report['violations']))
        for i,part in _root_parts(data):
            params = dict(part=part, schedule=schedule, downbeats=[list(boundary(data,j).as_integer_ratio())
                                                                 for j in range(data['bars'])])
            checked(f'root_{i}', 'root', params, score['voices'][i], 'generator_check.verify_plan',
                    int(not facts[f'root_{i}'][1]))
    if data['native']:
        checked('mode', 'native_path_and_cycle', data['native'], report['native'], 'generator_check._native',
                sum(not event['valid'] for event in report['native']), evidence='projection')
    if 'orchestra' in data:
        for i,part in enumerate(data['names']):
            name = f'chair_{i}'
            checked(name, 'chair', dict(data['orchestra'][part], part=part), score['voices'][i],
                    'generator_structure.structural', int(not facts[name][1]))
    for i,item in enumerate(report.get('formal_rules',[])):
        rule = item['rule']
        tests = item['checks']
        if not tests:
            missing.append(dict(rule=rule['id'], reason='no_applicable_events', parts=rule['parts'],
                                section=rule['section']))
        rows.append(dict(rule=rule, instances=tests, count=len(tests), violations=item['hits'],
                         truth=not item['hits'] if tests else None,
                         cost=item['exact_cost'] if tests else None, declaration=f'rule_{i}_checked',
                         source='generator_rules.instances', generation=rule['severity']))
    if 'first_species' in data:
        tests = [x for x in report['part_writing'] if x['kind'].startswith('species_')]
        failures = sum(not x['valid'] for x in tests)
        rows.append(dict(rule=dict(data['first_species'],id='first_species',severity='hard'),
                         instances=tests,count=len(tests),violations=failures,truth=not failures,
                         cost=[0,1],declaration='first_species_checked',
                         source='generator_structure.first_species',generation='hard'))
    if data.get('ensemble') or data.get('layers'):
        from .generator_timeline import _part_checks
        for name,expr,truth in _part_checks(data,score,report):
            kind,index = name.split('_')
            if kind == 'player':
                part = data['names'][int(index)]
                model = data['ensemble'][part]['model']
                rule = dict(id=name,kind='active_and_in_range',part=part,range=model['range'],severity='hard')
                tests = [dict(event=e['id'],key=midi(e)) for e in score['voices'][int(index)]]
            else:
                from .generator_structure import section_span
                entry = data['layers'][int(index)]
                start,stop = section_span(data,entry['section'])
                rule = dict(entry,id=name,kind='sounding_parts',severity='hard')
                tests = [dict(start=w['start'],end=w['end'],count=len(w['active'])) for w in report['windows']
                         if q(w['start'])<stop and start<q(w['end'])]
            declaration = name+'_checked'
            if not tests:
                missing.append(dict(rule=name,reason='no_applicable_events'))
            if declaration not in cert['expected']:
                missing.append(dict(rule=name,reason='missing_declaration'))
                declaration = None
            rows.append(dict(rule=rule,instances=tests,count=len(tests),truth=truth if tests else None,
                             violations=int(not truth),cost=[0,1] if tests else None,declaration=declaration,
                             source='generator_timeline._part_checks',generation='hard',expression=expr))
    if 'media' in data:
        from .generator_timeline import _media_checks
        for name,expr,truth in _media_checks(data,report):
            kind,index = name.split('_')
            group = 'cues' if kind=='frame' else 'edges'
            instance = report['media'][group][int(index)]
            rule = dict(id=name,kind=kind,parameters=data['media'][group][int(index)],severity='hard')
            rows.append(dict(rule=rule,instances=[instance],count=1,truth=truth,violations=int(not truth),
                             cost=[0,1],declaration=name+'_checked',source='generator_timeline._media_checks',
                             generation='hard',expression=expr))
    if data.get('media', {}).get('check_players'):
        checks = report['media']['players']
        from .generator_structure import section_span
        path = data['media']['path']
        boundaries = []
        for index, section in enumerate(path):
            start, stop = section_span(data, section)
            for part, voice in zip(data['names'], score['voices'], strict=True):
                for a, b, event in c._time_voice(voice):
                    if event['pitch'] is not None and a < stop and start < b:
                        boundaries.append(dict(index=index, section=section, part=part, event=event['id'],
                                               valid=start <= a and b <= stop))
        path_players = {data['ensemble'][r['part']]['player'] for r in boundaries}
        breaths = [r for r in checks if r['kind'] == 'path_breath']
        applicable = [r for r in checks if r['kind'] != 'path_workload' or r['player'] in path_players]
        for name, instances in [('path_boundary', boundaries), ('path_breath', breaths),
                                ('path_playability', applicable or boundaries)]:
            if name == 'path_breath' and not any(p['model']['breath_seconds'] for p in data['ensemble'].values()):
                continue
            checked(name, name, path, instances, 'ensemble.path_playability', sum(not r['valid'] for r in instances))

    def relation(name, kind, parameters, instance, source):
        rule = dict(id=name,kind=kind,parameters=parameters,severity='hard')
        if name not in facts:
            missing.append(dict(rule=name, reason='missing_declaration', declaration=name+'_checked'))
            rows.append(dict(rule=rule,instances=[instance],count=1,truth=None,violations=0,cost=None,
                             declaration=None,source=source,generation='hard'))
            return
        expr,truth = facts[name]
        rows.append(dict(rule=rule,instances=[instance],count=1,truth=truth,violations=int(not truth),
                         cost=[0,1],declaration=name+'_checked',source=source,generation='hard',expression=expr))

    from .generator_timeline import _hard, relative_events
    from .generator_structure import section_span
    for i, (part, bar, entry, choices) in enumerate(_hard(data)):
        start, stop = boundary(data,bar), boundary(data,bar+1)
        voice = score['voices'][data['names'].index(part)]
        events = [e for _,_,e in fragment(c._time_voice(voice),start,stop)]
        relation(f'grammar_{i}','grammar',dict(part=part,bar=bar,grammar=entry['grammar']),
                 dict(events=events,alternatives=choices),'generator_check.derivations')
        if not events or not choices:
            missing.append(dict(rule=f'grammar_{i}',reason='no_applicable_events'))
    for kind in ('phrase','contour','texture'):
        for i, entry in enumerate(data.get(kind+'s',[])):
            start, stop = section_span(data,entry['section'])
            voice = score['voices'][data['names'].index(entry['part'])]
            timeline = c._time_voice(voice)
            if kind == 'texture':
                events = [event for onset, end, event in timeline if onset < stop and start < end]
            else:
                events = [event for _, _, event in fragment(timeline, start, stop)]
            instance = dict(start=[start.numerator,start.denominator],end=[stop.numerator,stop.denominator],
                            events=events)
            relation(f'{kind}_{i}',kind,entry,instance,'generator_structure.structural')
            if not events:
                missing.append(dict(rule=f'{kind}_{i}',reason='no_applicable_events'))
            if kind=='texture' and entry['pattern']:
                relation(f'pattern_{i}','pattern',entry,instance,'generator_structure.structural')
    for name, part, j, a, b, cfg in relative_events(data):
        voice = score['voices'][data['names'].index(part)]
        relation(name, 'relative_transform', dict(part=part, index=j, **cfg),
                 dict(event=voice[j]['id'] if j < len(voice) else None,
                      start=[a.numerator, a.denominator], end=[b.numerator, b.denominator]),
                 'generator_check._material')
    for item in report.get('part_downbeats', []):
        relation(item['id'], 'part_downbeat', dict(part=item['part'], bar=item['bar'], slot=item['slot']),
                 item, 'generator_check.verify_plan')
    for i, item in enumerate(report.get('section_cadences', [])):
        relation(f'section_cadence_{i}', 'section_cadence', dict(section=item['section'], form=item['form']),
                 item, 'generator_structure.check_section_cadences')
        rows[-1]['rule']['id'] = 'section_cadence:' + item['section']
    for part, alignment in report.get('lyrics', {}).items():
        index = data['names'].index(part)
        relation(f'lyric_onsets_{index}', 'lyric_onsets', dict(part=part, onsets=[r['onset'] for r in alignment]),
                 dict(events=[r['event'] for r in alignment]), 'generator_structure.structural')
        rule = dict(id='lyrics:' + part, kind='lyric_text', severity='hard',
                    part=part, parameters=data['lyrics'][part])
        errors = sum(not entry['valid'] for entry in alignment)
        rows.append(dict(rule=rule, instances=alignment, count=len(alignment), truth=not errors,
                         violations=errors, cost=[0, 1], declaration=None,
                         source='generator_check.verify_plan', generation='hard'))
        missing.append(dict(rule=rule['id'], reason='missing_declaration'))
    for i, (player, load) in enumerate(report.get('workloads', {}).items()):
        name = f'workload_{i}'
        expr, truth = facts[name]
        rule = dict(id='workload:' + player, kind='workload', severity='hard',
                    player=player, parameters=data['workloads'][player])
        rows.append(dict(rule=rule, instances=[load], count=1, truth=truth, expression=expr,
                         violations=int(not truth), cost=[0, 1], declaration=name+'_checked',
                         source='ensemble.workloads', generation='hard'))
        if data.get('media', {}).get('check_players'):
            checks = report['media']['players']
            boundaries = [r for r in checks if r['kind'] == 'path_boundary' and r['player'] == player]
            instance = dict(player=player, boundary=boundaries) if boundaries else next(
                r for r in checks if r['kind'] == 'path_workload' and r['player'] == player)
            parameters = dict(player=player, path=data['media']['path'], **data['workloads'][player])
            name = f'path_workload_{i}'
            checked(name, 'path_workload', parameters, [instance] if player in path_players else [],
                    'ensemble.path_playability', int(not facts[name][1]) if player in path_players else 0)
    for i, player in enumerate(data.get('fingerings', {})):
        result = report['fingerings'][player]
        rule = dict(id='fingering:' + player, kind='string_fingering', severity='hard',
                    player=player, parameters=data['fingerings'][player])
        name = f'fingering_{i}'
        if result['status'] == 'feasible':
            expr, truth = facts[name]
            declaration = name + '_checked'
        else:
            expr = declaration = None
            truth = False if result['status'] == 'infeasible_in_domain' else None
            missing.append(dict(rule=rule['id'], reason=result['status']))
        rows.append(dict(rule=rule, instances=[result], count=1, truth=truth, expression=expr,
                         violations=int(truth is False), cost=[0, 1], declaration=declaration,
                         source='string_fingering.check_fingerings', generation='hard'))
    if 'instrument_changes' in report:
        from .generator_timeline import _change_pairs
        for name,i,j,ms in _change_pairs(data):
            parts = [data['names'][i],data['names'][j]]
            player = data['ensemble'][parts[0]]['player']
            instance = dict(events=[e for e in report['players'] if e['part'] in parts],
                            changes=[e for e in report['instrument_changes'] if {e['from_part'],e['to_part']}==set(parts)])
            parameters = dict(player=player, parts=parts, change_ms=ms)
            checked(name, 'instrument_change', parameters, [instance] if instance['changes'] else [],
                    'ensemble.instrument_changes', int(not facts[name][1]) if instance['changes'] else 0)
            if data.get('media', {}).get('check_players'):
                changes = [row for row in report['media']['players'] if row['kind'] == 'path_instrument_change'
                           and {row['from_part'], row['to_part']} == set(parts)]
                crossings = [row for row in report['media']['players'] if row['kind'] == 'path_boundary'
                             and row['part'] in parts]
                path_name = 'path_' + name
                path_instance = dict(events=instance['events'], changes=changes, boundary=crossings)
                checked(path_name, 'path_instrument_change', dict(parameters, path=data['media']['path']),
                        [path_instance] if changes or crossings else [], 'ensemble.path_playability',
                        int(not facts[path_name][1]) if changes or crossings else 0)
    for i,item in enumerate(report['returns']):
        relation(f'return_{i}','return',item['link'],item,'generator_check.verify_plan')
    for i,item in enumerate(report.get('densities',[])):
        relation(f'density_{i}','attack_count',data['densities'][i],item,'generator_structure.structural')
    for i,item in enumerate(data.get('motives',[])):
        a,b,t,factor = (q(item[k]) for k in ('start','end','at','stretch'))
        events = {}
        for label,part,start,end in [('source',item['part'],a,b),('target',item['target'],t,t+(b-a)*factor)]:
            line = score['voices'][data['names'].index(part)]
            events[label] = [e for _,_,e in fragment(c._time_voice(line),start,end)]
        if 'anchors' in item:
            source = events['source'][::-1] if item['reverse'] else events['source']
            target = events['target']
            events['anchors'] = [[source[j]['id'] if j < len(source) else None,
                                  target[k]['id'] if k < len(target) else None] for j,k in item['anchors']]
            events['omitted'] = [e['id'] for j,e in enumerate(source) if j not in {a for a,_ in item['anchors']}]
            events['free'] = [e['id'] for k,e in enumerate(target) if k not in {b for _,b in item['anchors']}]
        relation(f'motive_{i}','motive',item,events,'generator_structure.structural')
    if data.get('chorale'):
        from .generator_harmony import harmony_windows
        voices = {p:c._time_voice(line) for p,line in zip(data['names'], score['voices'], strict=True)}
        intervals = []
        for i, start, end in harmony_windows(data, voices):
            ids = [next((e['id'] for a,b,e in line if a <= start and end <= b and e['pitch']), None)
                   for line in voices.values()]
            intervals.append(dict(slot=i, start=[start.numerator, start.denominator],
                                  end=[end.numerator, end.denominator], events=ids,
                                  symbol=harmony[i], key=data['track'][i]['key']))
        relation('chorale', 'strict_satb', dict(parts=data['names'], cadence=data['cadence']),
                 dict(windows=intervals, checks=report['part_writing']), 'generator_harmony.harmony_constraints')
    if 'track' in data and not data['chorale']:
        kind = 'lead_sheet' if data.get('lead_sheet') else 'sonority_and_inversion'
        for i,item in enumerate(report['harmony']):
            relation(f'span_{i}',kind,data['track'][i],item,'generator_harmony.harmony_constraints')
        if 'pedal_bass' in data:
            checks = [r for r in report['part_writing'] if r['kind'].startswith('pedal_')]
            relation('pedal_bass','pedal_bass',dict(part=data['pedal_bass']),
                     dict(events=score['voices'][-1],checks=checks),'generator_harmony.harmony_constraints')
        if data['version'] >= 2 and not data.get('lead_sheet'):
            from .generator_timeline import suspension_at
            suspensions = suspension_slots(data)
            for i in range(1,len(harmony)):
                boundary_data = dict(beat=data['track'][i]['start'],left=harmony[i-1],right=harmony[i])
                if data['functional']:
                    relation(f'function_{i}','function',boundary_data,report['harmony'][i-1:i+1],
                             'generator_harmony.connects')
                for part in harmony_parts(data):
                    j = data['names'].index(part)
                    t = q(boundary_data['beat'])
                    line = c._time_voice(score['voices'][j])
                    notes = [e for a,b,e in line if a<=t<=b]
                    if part == suspensions.get(i):
                        end = data['track'][i]['end']
                        left, right = report['harmony'][i-1:i+1]
                        held, target, _ = suspension_at(line, t, q(end), left['analysis'], right['analysis'])
                        if target:
                            notes.append(target)
                        relation(f'suspension_{i}_{j}', 'suspension',
                                 dict(boundary_data, slot=i, part=part, end=end),
                                 dict(events=notes, held=held, target=target), 'generator_timeline.suspension_at')
                    relation(f'resolution_{i}_{j}','resolution',dict(boundary_data,part=part),
                             dict(events=notes),'generator_harmony.resolution')
                if data['cadence'] and i==len(harmony)-1:
                    relation('cadence','cadence',dict(boundary_data,form=data['cadence']),
                             report['harmony'][i-1:i+1],'generator_harmony.cadence_ok')
    for name, kind, params, instances, source in material_rows:
        checked(name, kind, params, instances, source, sum(not x['valid'] for x in instances))
    if not data['edit']:
        for part, fields in data['locks'].items():
            if fields:
                missing.append(dict(rule='edit_lock', part=part, fields=fields, reason='missing_parent_score'))
    rows.extend(control_rows)
    for row in control_rows:
        if not row['count']:
            missing.append(dict(rule=row['rule']['id'], reason='no_applicable_events'))
    for row in rows:
        declaration = row['declaration']
        row['audit'] = 'missing' if not declaration else audit_status
        if audit is not None and declaration:
            row['axioms'] = audit['axioms']['ComposerProof.'+declaration]
    if not rows:
        missing.append(dict(reason='no_formal_rules'))
    return dict(version=2, plan_sha256=c.digest(data), score_sha256=c.digest(score), rules=rows,
                missing=missing, violations=report['violations'], scope=cert['scope'], declarations=cert['expected'],
                compliance='failed' if report['violations'] else 'incomplete' if missing else 'passed',
                audit=audit_status)


def audit_generator(plan, score, harmony, target, lean_root):
    from .acceptance import audit
    cert = generator_certificate(plan, score, harmony)
    names = cert['expected']
    axioms = audit(cert['source'], Path(target), Path(lean_root), names)
    if set(axioms) != {'ComposerProof.' + x for x in names}:
        raise ValueError('missing axiom report')
    return dict(cert, status='kernel_and_axioms_checked', axioms=axioms)


def replay_evidence(plan, score, frozen):
    evidence = verify_plan(plan, score, frozen['harmony'])
    data = plan.data
    expected = c.canonical(frozen['evidence'])
    path = data.get('media', {}).get('check_players')
    if evidence['status'] != 'passed' or not (path or data.get('fingerings') or data.get('section_cadences')):
        return evidence, c.canonical(evidence) == expected
    from .generator import _rules
    rules = _rules(data)
    recorded = c.canonical(frozen['record'].get('rules'))
    if recorded == c.canonical(rules):
        return evidence, c.canonical(evidence) == expected
    if path:
        from .generator_timeline import _change_pairs
        previous_version = 2 if list(_change_pairs(data)) else 1
        def historical(version):
            return c.canonical([dict(r, version=version, lean=None) if r['id']=='path_playability' else r
                                for r in rules if not (version < 3 and r['id'].startswith('path_workload_'))
                                and not (version < 2 and r['id'].startswith('path_switch_'))])
        versions = {1, previous_version}
        if data.get('workloads'):
            versions.add(3)
        return evidence, any(recorded == historical(v) for v in versions) and c.canonical(evidence) == expected
    unverified = evidence['coverage']['unverified']
    if data.get('section_cadences'):
        checker = 'generator_structure.check_section_cadences'
        index = 1 + int('four_voice_cadence' in unverified)
        marker = 'section_cadences_lean'
    else:
        checker = 'string_fingering'
        index = len(unverified) - int('figured_chorale_lean' in unverified)
        marker = 'string_fingering_lean'
    for row in rules:
        if row['checker'] == checker:
            row['lean'] = None
    if recorded != c.canonical(rules):
        return evidence, False
    unverified.insert(index, marker)
    return evidence, c.canonical(evidence) == expected


def replay_generator(version, parent, *, archived_source: bytes | None = None):
    frozen = version['spec']['generator']
    if frozen['version'] != 1 or frozen['identity'] != c.digest([version['version_id'], {k: v for k, v in frozen.items() if k != 'identity'}]):
        raise ValueError('generator version mismatch')
    plan = Plan.restore(frozen['plan'])
    if 'orchestra' in plan.data or 'ensemble' in plan.data:
        from .generator_structure import instruments
        if version['spec'].get('instruments') != instruments(plan.data):
            raise ValueError('stale generator instruments')
    edit = plan.data['edit']
    if parent is not None and (not edit or edit['parent'] != parent['spec']['generator']['identity'] or
                               edit['score'] != parent['score'] or edit['harmony'] != parent['spec']['generator']['harmony']):
        raise ValueError('stale generator revision')
    if parent is None and edit:
        raise ValueError('missing generator parent')
    score, harmony = version['score'], frozen['harmony']
    evidence, matches = replay_evidence(plan, score, frozen)
    if not matches or evidence['status'] != 'passed':
        raise ValueError('stale generator verification')
    record = frozen['record']
    if record['plan_sha256'] != c.digest(plan.data) or not any(
            row['assignment'] == frozen['assignment'] and row['score_sha256'] == c.digest(score)
            and row['cost'] == evidence['exact_cost'] and row.get('objective') == evidence.get('objective')
            and not row['violations'] for row in record['complete']):
        raise ValueError('inconsistent generator decision')
    if plan.data['version'] >= 2 or any(key in plan.data for key in (
            'track','orchestra','motives','polyphony','phrases','textures','contours')):
        from .generator import check_assignment
        check_assignment(plan, record, frozen['assignment'], frozen['mapping'], score, harmony)
    unverified = evidence['coverage']['unverified']
    cadence_v1 = 'section_cadences_lean' in unverified
    path_version = None
    if plan.data.get('media', {}).get('check_players'):
        path_version = next(r['version'] for r in record['rules']
                            if r['checker'] == 'ensemble.path_playability' and r['id'] == 'path_playability')
    legacy_controls = (archived_source is not None and b'def controlNotes ' not in archived_source
                       and any(_controls(plan.data)))

    legacy_material = archived_source is not None and b'def materialMatch ' not in archived_source

    def reconstruct(**options):
        return _certificate(plan, score, harmony, evidence, None, legacy_controls=legacy_controls,
                            legacy_material=legacy_material, **options)

    proof = reconstruct(cadence_v1=cadence_v1, legacy_path_summary=path_version in (1, 2, 3))
    if archived_source is None or archived_source == proof['source'].encode():
        return proof
    legacy_bass = bool(_root_parts(plan.data)) and b'def rootSchedule ' not in archived_source
    if legacy_bass:
        proof = reconstruct(cadence_v1=cadence_v1,
                             legacy_path_summary=path_version in (1, 2, 3), legacy_bass=True)
        if archived_source == proof['source'].encode():
            return proof
    if path_version is not None:
        if path_version in (1, 2) and plan.data.get('workloads'):
            from .generator_timeline import _PATH_WORKLOAD, _PATH_WORKLOAD_V1
            source = proof['source'].replace(_PATH_WORKLOAD, _PATH_WORKLOAD_V1, 1)
            if archived_source == source.encode():
                return dict(proof, source=source, source_sha256=c.digest(source))
            legacy = reconstruct(legacy_bass=legacy_bass, legacy_path_workload=True)
            if archived_source == legacy['source'].encode():
                return legacy
        if path_version == 1:
            legacy = reconstruct(legacy_bass=legacy_bass, legacy_path=True)
            if archived_source == legacy['source'].encode():
                return legacy
        raise ValueError('generator certificate reconstruction mismatch: path checks')
    relative = any(name.startswith('relative_') for name in proof['expected'])
    if relative:
        legacy = reconstruct(legacy_bass=legacy_bass, cadence_v1=cadence_v1, legacy_relative=True)
        if archived_source == legacy['source'].encode():
            return legacy
    # The first fingering witness predates its registration in the search record.
    if 'string_fingering_lean' in unverified:
        legacy = reconstruct(legacy_bass=legacy_bass, fingering_v1=True, legacy_relative=relative)
        if archived_source == legacy['source'].encode():
            return legacy
    rules = evidence.get('formal_rules', [])
    if frozen['plan']['version'] == 1 and rules and all(row['rule']['kind'] != 'sonority' for row in rules):
        legacy = reconstruct(legacy_bass=legacy_bass, dyad_v1=True)
        if archived_source == legacy['source'].encode():
            return legacy
    names = re.findall(r'^theorem (\w+)', archived_source.decode(), re.MULTILINE)
    if sorted(names) != sorted(proof['expected']):
        raise ValueError('generator certificate reconstruction mismatch: declaration coverage mismatch')
    raise ValueError('generator certificate reconstruction mismatch')
