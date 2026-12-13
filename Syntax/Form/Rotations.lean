import Syntax.Phrase.Development
import Syntax.Polyphony.Thematic

namespace Musiclib.Syntax.Sonata
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Polyphony

def degrees (k : Key) (s : Subject) := s.map fun x ↦ (x.1.pitchClass - k, x.2)

theorem degrees_shift (k : Key) (i : Interval) (s : Subject) :
    degrees (k + (i.chromatic : Key)) (transpose i s) = degrees k s := by
  simp only [degrees, transpose, remapPitch, List.map_map, Function.comp_def]
  apply List.map_inj_left.mpr
  intro x _
  rw [Interval.pitchClass_applyTo]
  congr 1
  abel

theorem secondary_iff (k l : Key) {s : Subject} (hs : s ≠ []) (t : Subject) :
    (∃! i : Interval, transpose i s = t ∧ l = k + (i.chromatic : Key)) ↔
      shape s = shape t ∧ degrees k s = degrees l t := by
  constructor
  · rintro ⟨i, ⟨rfl, rfl⟩, _⟩
    exact ⟨(transpose_shape i _).symm, (degrees_shift k i s).symm⟩
  rintro ⟨eq, pos⟩
  obtain _ | ⟨⟨p,d⟩,s⟩ := s
  · exact (hs rfl).elim
  obtain _ | ⟨⟨q,e⟩,t⟩ := t
  · simp [degrees] at pos
  exact (secondary_transposition k l p q d e s t).mpr
    ⟨eq, (congrArg Prod.fst (List.cons.inj pos).1).symm⟩

theorem unique_recap {s : Piece} {R : SonataRuleSet} (h : Valid R s) :
    ∃! i : Interval, transpose i s.exposition.secondary.motive = s.recap.secondary.motive ∧
      s.recap.secondary.key = s.exposition.secondary.key + (i.chromatic : Key) := by
  obtain ⟨he, _, _, _, _, _, hk, hm⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hn, _⟩ := he
  apply (secondary_iff _ _ hn _).mpr
  change s.recap.secondary.motive = transpose s.returnBy s.exposition.secondary.motive at hm
  rw [hm, ← hk, transpose_shape, degrees_shift]
  exact ⟨rfl, rfl⟩

inductive Kind where
  | one | two | three | four | five (opening : Rotation)

def Kind.valid (R : SonataRuleSet) (s : Piece) : Kind → Bool
  | .one => rotationPlan R .typeOne s s.developed
  | .two => typeTwo R s (secondTurn s) &&
      !s.developed.contains (s.home, s.exposition.primary.motive)
  | .three => rotationPlan R .typeThree s s.developed
  | .four => typeFour R s (rondoEpisodes s)
  | .five opening => typeFive R s opening (concerto s)

theorem Kind.exposition {R : SonataRuleSet} {s : Piece} {d : Kind} (h : d.valid R s = true) :
    s.exposition.Valid R s.home (R.secondary s.home) := by
  cases d <;>
    simp only [valid, typeTwo, typeFour, typeFive, rotationPlan, Bool.and_eq_true,
      decide_eq_true_eq] at h <;> tauto

inductive Token where
  | motif (players : Forces) (t : Theme)
  | dominant (key : Key)
  | pause (duration : Duration)
  | cadence (c : Cadence)
  | closing (key : Key)
  deriving DecidableEq

structure Division where
  primary : List Theme
  transition : List Theme

def Division.valid (r : Rotation) (d : Division) : Bool :=
  !d.primary.isEmpty && d.primary.all (· == r.primary) &&
    d.transition.head? == some r.primary && d.transition.all (fun x ↦ !x.motive.isEmpty)

def Rotation.finish (r : Rotation) (f : Forces) : List Token :=
  [.dominant r.transition.dominant, .pause r.transition.pause, .motif f r.secondary,
   .cadence r.closure, .closing r.closing]

def Division.play (d : Division) (r : Rotation) (f : Forces) : List Token :=
  (d.primary ++ d.transition).map (Token.motif f) ++ r.finish f

def Rotation.play (r : Rotation) := Token.motif .tutti r.primary :: r.finish .tutti

def playTheme (x : Key × Subject) : Token := .motif .tutti ⟨x.1,x.2⟩

def Kind.opening : Kind → List Token
  | .five r => r.play
  | _ => []

def Kind.forces : Kind → Forces
  | .five _ => .solo
  | _ => .tutti

def Kind.after (s : Piece) : Kind → List Token
  | .one | .three => s.developed.map playTheme ++ s.recap.play
  | .two => (secondTurn s).map playTheme ++ [.cadence s.recap.closure]
  | .four => ((rondoEpisodes s).drop 2).map playTheme ++ [.cadence s.recap.closure]
  | .five _ => ((concerto s).drop 3).map (fun x ↦ .motif x.1 ⟨x.2.1,x.2.2⟩) ++
      [.cadence s.recap.closure]

def Kind.performance (f : Kind) (s : Piece) (d : Division) :=
  f.opening ++ d.play s.exposition f.forces ++ f.after s

def Kind.reading (f : Kind) (R : SonataRuleSet) (s : Piece) (d : Division)
    (xs : List Token) : Bool :=
  f.valid R s && d.valid s.exposition && f.performance s d == xs

theorem opening_trace {f : Kind} {R : SonataRuleSet} {s : Piece} {d : Division}
    {xs : List Token} (h : f.reading R s d xs = true) :
    readRegions s.home (R.secondary s.home) false .primary (s.exposition.trace false) = true ∧
    0 < s.exposition.transition.pause ∧ R.minPause ≤ s.exposition.transition.pause := by
  have v := Kind.exposition (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  obtain ⟨tr, _, pos, pause, _⟩ := (rotation_valid_iff _ _ _ _ false).mp v
  exact ⟨tr, pos, pause⟩

def early (r : Rotation) : Division := ⟨[r.primary], [r.primary, r.primary]⟩
def late (r : Rotation) : Division := ⟨[r.primary, r.primary], [r.primary]⟩

theorem two_boundaries {R : SonataRuleSet} {s : Piece} {f : Kind} (h : f.valid R s = true) :
    let a := early s.exposition
    let b := late s.exposition
    let xs := f.performance s a
    f.reading R s a xs = true ∧ f.reading R s b xs = true ∧
    a.primary.length ≠ b.primary.length := by
  have nonempty := (Kind.exposition h).2.1
  have eq : f.performance s (late s.exposition) = f.performance s (early s.exposition) := rfl
  dsimp only
  simp only [Kind.reading, h, eq, Bool.and_eq_true, beq_iff_eq]
  simp [Division.valid, early, late, nonempty]

theorem all_five :
    let s := examplePiece
    Kind.one.valid major { s with development := [] } = true ∧
    Kind.two.valid major s = true ∧ Kind.three.valid major s = true ∧
    Kind.four.valid major s = true ∧ (Kind.five (rotation 0)).valid major s = true ∧
    Kind.one.valid major s = false ∧ (Kind.five (rotation 7)).valid major s = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem missing_pause :
    let s := examplePiece
    let r := { s.exposition with transition := { s.exposition.transition with pause := 0 } }
    r.trace false = s.exposition.trace false ∧
    Kind.three.valid major { s with exposition := r } = false := by decide +kernel

end Musiclib.Syntax.Sonata
