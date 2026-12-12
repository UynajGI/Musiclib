import Syntax.Phrase.Forms
import Syntax.Phrase.Ornament
import Syntax.Phrase.Schema
import Syntax.Form.Sonata

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

def strand (v : Voice) (tags : List Bool) (side : Bool) : Voice :=
  ⟨(v.events.zip tags).filterMap fun x ↦ if x.2 = side then some x.1 else none⟩

def compound (v : Voice) (tags : List Bool) (step : ℕ) : Bool :=
  let a := strand v tags true
  let b := strand v tags false
  let smooth := fun (x : Voice) ↦ material x &&
    (intervals x).all fun i ↦ decide (i.chromatic.natAbs ≤ step)
  decide (tags.length = v.events.length) && smooth a && smooth b &&
    decide (2 ≤ ((tags.zip tags.tail).filter fun t ↦ t.1 != t.2).length) &&
    (pitches a).all (fun p ↦ (pitches b).all fun q ↦ decide (q.chromatic < p.chromatic))

structure Visit where
  first : ℕ
  size : ℕ

def Visit.extract (x : Visit) (v : Voice) := window v x.first x.size

def Visit.start (x : Visit) (v : Voice) := Voice.elapsed (v.events.take x.first)

def across (v : Voice) (xs : List Visit) (gap : Duration) : Bool :=
  xs.all (fun x ↦ decide (x.first + x.size ≤ v.events.length)) &&
  (xs.zip xs.tail).all (fun ab ↦ decide (ab.1.start v + span (ab.1.extract v) + gap ≤
    ab.2.start v)) && developingVariation (xs.map fun x ↦ x.extract v)

theorem gap_bound {v : Voice} {xs : List Visit} {gap : Duration}
    (h : across v xs gap = true) {x y : Visit} (hm : (x,y) ∈ xs.zip xs.tail) :
    x.start v + span (x.extract v) + gap ≤ y.start v :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).2 (x,y) hm)

def hybrid (k : SpelledPitch) (p : ParsedPhrase) : Bool :=
  match p.groups with
  | [g@⟨[a,b]⟩,s] => p.valid && a.body.opens k && !relatedIdeas a b &&
    [some Cadence.half,some Cadence.imperfect].contains (g.body.cadence? k) &&
    continuation a s && s.body.cadence? k == some Cadence.perfect
  | _ => false

def revision (k : SpelledPitch) (edits : List (Insertion × Bool)) (model actual : Passage) :
    Bool :=
  let steps := edits.map fun e ↦ if e.2 then (e.1.short,e.1.long) else (e.1.long,e.1.short)
  edits.all (fun e ↦ e.1.internal k) &&
    (model :: steps.map Prod.snd) == (steps.map Prod.fst ++ [actual])

namespace Schema

def doReMi : List Stage := [⟨[(0,0)],(0,0)⟩,⟨[(1,2)],(6,11)⟩,⟨[(2,4)],(0,0)⟩]
def quiescenza : List Stage := [⟨[(6,10),(5,9),(6,11),(0,0)],(0,0)⟩]

structure Division where
  written : Event
  mark : Option Ornament
  sounds : Voice

def Division.valid (d : Division) : Bool :=
  match d.mark with
  | some o => o.fits d.written d.sounds
  | none => d.sounds.events == [d.written]

theorem Division.duration (d : Division) (h : d.valid = true) :
    span d.sounds = d.written.duration := by
  unfold valid at h
  cases hm : d.mark with
  | some o => exact Ornament.elapsed (kind := o) (by simpa [hm] using h)
  | none =>
    have he : d.sounds.events = [d.written] := by simpa [hm] using h
    simp [span, he, Voice.elapsed]

def decorated (k : SpelledPitch) (units : List (List Stage)) (ds : List Division)
    (s : Score) : Bool :=
  match s.voices with
  | [u,b] => !units.isEmpty && units.all (fun xs ↦ !xs.isEmpty) && sounded u && sounded b &&
    sounded ⟨ds.map Division.written⟩ && ds.all Division.valid &&
    u.events == ds.flatMap (fun d ↦ d.sounds.events) &&
    fit k units.flatten (ds.map Division.written) b.events
  | _ => false

end Schema

namespace Development

private def note (l : Letter) (o : ℤ) (d : Duration) : Event := .note ⟨l,0,o⟩ d

theorem interleaved :
    let v : Voice := ⟨[note .C 5 1,note .C 4 1,note .D 5 1,note .D 4 1]⟩
    compound v [true,false,true,false] 2 = true ∧
    compound v [true,false,false,true] 2 = false := by decide +kernel

theorem delayed :
    let v : Voice := ⟨[note .C 4 1,note .D 4 1,.rest 6,note .C 4 1,note .E 4 1,.rest 6,
      note .G 4 2,note .B 4 1]⟩
    let vs : List Visit := [⟨0,2⟩,⟨3,2⟩,⟨6,2⟩]
    across v vs 6 = true ∧ across v vs 7 = false := by decide +kernel

private def idea (u b : Letter) : Idea := ⟨[⟨⟨[note u 4 1]⟩,⟨[note b 3 1]⟩⟩]⟩
private def two (a b : Idea) : Idea := ⟨a.cells ++ b.cells⟩

theorem hybrid_closure :
    let c := idea .C .C
    let g := idea .D .G
    let a := two c (idea .E .C)
    let b := two (idea .F .F) g
    let k : SpelledPitch := ⟨.C,0,4⟩
    hybrid k ⟨[⟨[a,b]⟩,⟨[g,c]⟩]⟩ = true ∧ hybrid k ⟨[⟨[a,b]⟩,⟨[c,g]⟩]⟩ = false := by
  decide +kernel

theorem embellishment :
    let c := note .C 5 1
    let d := note .D 5 1
    let e := note .E 5 1
    let ds : List Schema.Division := [⟨note .C 5 3,some .upperMordent,⟨[c,d,c]⟩⟩,
      ⟨d,none,⟨[d]⟩⟩,⟨e,none,⟨[e]⟩⟩]
    let s : Score := ⟨[⟨[c,d,c,d,e]⟩,⟨[note .C 3 3,note .B 2 1,note .C 3 1]⟩]⟩
    Schema.decorated ⟨.C,0,4⟩ [Schema.doReMi] ds s = true ∧
    Schema.decorated ⟨.C,0,4⟩ [Schema.quiescenza] ds s = false := by decide +kernel

end Development
end Musiclib.Syntax.Phrase

namespace Musiclib.Syntax.Sonata
open Musiclib.Core Musiclib.Syntax.Fugue

inductive Design where
  | typeOne | typeThree

def rotationPlan (r : SonataRuleSet) (d : Design) (s : Piece)
    (played : List (Key × Subject)) : Bool :=
  decide (s.exposition.Valid r s.home (r.secondary s.home)) &&
  decide (s.recap.Valid r s.home s.home) && r.secondary s.home != s.home &&
  s.recap.primary.motive == s.exposition.primary.motive &&
  s.exposition.secondary.key + (s.returnBy.chromatic : Key) == s.home &&
  s.recap.secondary.motive == remapPitch s.returnBy.applyTo s.exposition.secondary.motive &&
  played == s.developed && match d with
    | .typeOne => s.development.isEmpty
    | .typeThree => s.development.any (fun x ↦ x.1 != s.home)

def secondTurn (s : Piece) : List (Key × Subject) :=
  s.developed ++ [(s.home,s.recap.secondary.motive)]

def typeTwo (r : SonataRuleSet) (s : Piece) (heard : List (Key × Subject)) : Bool :=
  decide (s.exposition.Valid r s.home (r.secondary s.home)) && r.secondary s.home != s.home &&
  s.development.any (fun x ↦ x.1 != s.home) && s.recap.secondary.key == s.home &&
  s.exposition.secondary.key + (s.returnBy.chromatic : Key) == s.home &&
  s.recap.secondary.motive == remapPitch s.returnBy.applyTo s.exposition.secondary.motive &&
  decide (PAC s.home s.recap.closure) && heard == secondTurn s

def rondoEpisodes (s : Piece) : List (Key × Subject) :=
  let a := (s.home,s.exposition.primary.motive)
  let b := (s.exposition.secondary.key,s.exposition.secondary.motive)
  [a,b,a] ++ s.developed ++ [a,(s.home,s.recap.secondary.motive),a]

def typeFour (r : SonataRuleSet) (s : Piece) (heard : List (Key × Subject)) : Bool :=
  rotationPlan r .typeThree s s.developed && heard == rondoEpisodes s

theorem refrain_closes {r : SonataRuleSet} {s : Piece} {xs : List (Key × Subject)}
    (h : typeFour r s xs = true) : xs.getLast? = some (s.home,s.exposition.primary.motive) := by
  have eq : xs = rondoEpisodes s := by simpa using (Bool.and_eq_true_iff.mp h).2
  rw [eq]
  unfold rondoEpisodes
  rw [List.getLast?_append]
  rfl

inductive Forces where
  | solo | tutti
  deriving DecidableEq

def concerto (s : Piece) : List (Forces × Key × Subject) :=
  let a : Forces × Key × Subject := (.tutti,s.home,s.exposition.primary.motive)
  let b := (Forces.solo,s.exposition.secondary.key,s.exposition.secondary.motive)
  let c := (Forces.solo,s.home,s.recap.secondary.motive)
  [a,(.solo,s.home,s.exposition.primary.motive),b,(.tutti,b.2)] ++
    s.developed.map (fun x ↦ (.solo,x)) ++ [a,c,a]

def typeFive (r : SonataRuleSet) (s : Piece) (opening : Rotation)
    (heard : List (Forces × Key × Subject)) : Bool :=
  decide (opening.Valid r s.home s.home) &&
  opening.primary.motive == s.exposition.primary.motive &&
  rotationPlan r .typeThree s s.developed && heard == concerto s

theorem other_designs :
    let s := examplePiece
    typeTwo major s (secondTurn s) = true ∧
    typeTwo major s (s.developed ++ [(s.home,theme),(s.home,s.recap.secondary.motive)]) = false ∧
    typeFour major s (rondoEpisodes s) = true ∧ typeFour major s (secondTurn s) = false ∧
    typeFive major s (rotation 0) (concerto s) = true ∧
    typeFive major s (rotation 7) (concerto s) = false ∧
    typeFive major s (rotation 0) ((concerto s).map fun x ↦ (.solo,x.2)) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

structure Movement where
  key : Key
  closing : Cadence
  themeMusic : Subject
  pulse : Duration

def cycle (first : Movement) (inner : List Movement) (finale : Movement)
    (recall : Interval) : Bool :=
  !inner.isEmpty && inner.any (fun m ↦ m.key != first.key && m.pulse != first.pulse) &&
    finale.key == first.key && finale.themeMusic == remapPitch recall.applyTo first.themeMusic &&
    (first :: finale :: inner).all (fun m ↦ decide (PAC m.key m.closing ∧ 0 < m.pulse) &&
      decide (2 ≤ m.themeMusic.length) && m.themeMusic.all fun p ↦ decide (0 < p.2))

theorem development_present :
    let short := { examplePiece with development := [] }
    rotationPlan major .typeOne short [] = true ∧ rotationPlan major .typeThree short [] = false ∧
    rotationPlan major .typeThree examplePiece examplePiece.developed = true ∧
    rotationPlan major .typeThree examplePiece [] = false := by decide +kernel

theorem cyclic_recall :
    let m : Movement := ⟨0,(rotation 0).closure,theme,1⟩
    let slow : Movement := ⟨7,(rotation 7).closure,retrograde theme,2⟩
    cycle m [slow] m ⟨0,0⟩ = true ∧ cycle m [slow] m ⟨1,2⟩ = false := by decide +kernel

end Musiclib.Syntax.Sonata
