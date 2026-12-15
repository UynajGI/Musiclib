from itertools import combinations


def declarations(score, findings, weight):
    severity = '.hard' if weight is None else f'.soft {weight.numerator}'
    denominator = 1 if weight is None else weight.denominator
    lines = ['open Musiclib.Syntax.Counterpoint.Species',
             'def parallelsOnly : CounterpointRuleSet :=',
             f'  ⟨[⟨\"parallel-perfect\", {severity}, parallels⟩]⟩',
             f'def costDenominator : Nat := {denominator}']
    for upper,lower in combinations(range(len(score['voices'])),2):
        locations = []
        for hit in findings:
            if hit['voices'] != [upper,lower]:
                continue
            n,d = hit['start']
            top,bottom = hit['events'][-2:]
            locations.append(f'⟨NNRat.divNat {n} {d}, some {bottom}, some {top}⟩')
        expected = ', '.join(locations)
        cost = len(locations)*weight if weight is not None else 0
        accepted = 'false' if weight is None and locations else 'true'
        name = f'pair_{lower}_{upper}'
        lines.extend([f'def {name} := Musiclib.Validation.inspect parallelsOnly',
                      f'  certifiedScore.voices[{lower}] certifiedScore.voices[{upper}]',
                      f'theorem {name}_checked : {name}.accepted = {accepted} ∧',
                      f'    {name}.findings.map Violation.toFinding = [{expected}] ∧',
                      f'    {name}.softPenalty * {cost.denominator} = {cost.numerator} * costDenominator :=',
                      '  by decide +kernel'])
    return lines
