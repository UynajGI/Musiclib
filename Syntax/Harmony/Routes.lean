import Syntax.Harmony.Modulation
import Syntax.Grammar

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

structure Idiom where
  practice : Practice
  chained : Bool
  mixture : Bool
  mediants : Bool

def appliedLink (a b : Analysis) : Bool :=
  match a.kind, b.kind with
  | .applied d _, .applied e f =>
    sameSpelling (scalePitch a.key d.val) (dominantChord (scalePitch b.key e.val) f).root
  | _, _ => false

def chromaticMediant (a b : Analysis) : Bool :=
  match a.kind.tertian? a.key, b.kind.tertian? b.key with
  | some x, some y =>
    let u := Interval.between x.root y.root
    let third := (x.third.chromatic - x.root.chromatic) % 12
    x.seventh.isNone && y.seventh.isNone &&
    decide (u.diatonic % 7 = 2 ∨ u.diatonic % 7 = 5) &&
    decide (u.chromatic % 12 ∈ [3,4,8,9]) &&
    decide (third ∈ [3,4] ∧ (y.third.chromatic - y.root.chromatic) % 12 = third) &&
    decide ((x.fifth.chromatic - x.root.chromatic) % 12 = 7 ∧
      (y.fifth.chromatic - y.root.chromatic) % 12 = 7) &&
    x.tones.any (fun p ↦ y.tones.any (sameSpelling p))
  | _, _ => false

def Idiom.permits (r : Idiom) (a : Analysis) : Bool :=
  a.valid && match a.kind with
    | .borrowed _ _ => r.mixture
    | _ => true

def Idiom.link (r : Idiom) (a b : Analysis) : Bool :=
  r.permits a && r.permits b && sameKey a.key b.key &&
  (a.resolvesTo b || (r.chained && appliedLink a b) || (r.mediants && chromaticMediant a b))

def Idiom.progression (r : Idiom) (s : Score) (plan : List (Duration × Analysis)) : Bool :=
  (readScore s plan).any fun xs ↦
    xs.all (fun x ↦ r.permits x.label && realization r.practice x.label x.notes) &&
    adjacent (fun x y ↦ r.link x.label y.label && voiceLeading r.practice x.notes y.notes &&
      tendencies x.label y.label x.notes y.notes) xs

def Idiom.chain (r : Idiom) (as : List Analysis) : Bool :=
  decide (3 ≤ as.length) && adjacent step as && adjacent r.link as &&
    as.getLast?.any Analysis.tonic
where
  step (a b : Analysis) : Bool := appliedLink a b ||
    (match a.kind with | .applied _ _ => b.dominant | _ => a.dominant && b.tonic)

structure District where
  key : Key
  plan : List (Duration × Landmark)
  tree : MusicTree Functional.Triad

def functionalTriad? (a : Analysis) : Option Functional.Triad := do
  let c ← a.kind.tertian? a.key
  return ⟨c.root,c.third,c.fifth⟩

def District.check (d : District) : Bool :=
  d.key.mode == .major && d.plan.tail.all (fun p ↦ p.2.entry == .stay) &&
    d.plan.all (fun p ↦ sameKey p.2.harmony.key d.key) &&
    decide (d.plan.mapM (fun p ↦ functionalTriad? p.2.harmony) = some d.tree.surface) &&
    Functional.recognize d.key.tonic d.tree .tonic

theorem District.derives {d : District} (h : d.check = true) :
    Functional.Derives d.key.tonic .tonic d.tree :=
  (Functional.recognize_iff _ _ _).mp (Bool.and_eq_true_iff.mp h).2

def route (r : Practice) (s : Score) (d : District) (ds : List District)
    (requireReturn : Bool) : Bool :=
  let l : Layout := ⟨d.key,ds.map District.key⟩
  (!requireReturn || l.returns) && (d :: ds).all District.check &&
    tonalLayout r s ((d :: ds).flatMap District.plan) l

theorem route_confirmed {r : Practice} {s : Score} {d : District} {ds : List District}
    (h : route r s d ds true = true) :
    (Layout.mk d.key (ds.map District.key)).returns = true ∧
    ∀ x ∈ d :: ds, Functional.Derives x.key.tonic .tonic x.tree := by
  simp only [route, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact ⟨h.1.1, fun x hx ↦ District.derives (List.all_eq_true.mp h.1.2 x hx)⟩

namespace Examples

def extended : Idiom := ⟨chorale,true,true,true⟩

theorem nested_dominants :
    let a : Analysis := ⟨cMajor,.applied 1 .V7,.root⟩
    let b : Analysis := ⟨cMajor,.applied 4 .V7,.root⟩
    let cs := [a,b,dominantSeventh,tonic]
    extended.chain cs = true ∧ Idiom.chain { extended with chained := false } cs = false ∧
    extended.chain [b,a,dominantSeventh,tonic] = false := by decide +kernel

theorem mediant_policy :
    let e : Analysis := ⟨cMajor,.borrowed 2 .triad,.root⟩
    chromaticMediant tonic e = true ∧ chromaticMediant tonic dominantSeventh = false ∧
    extended.link tonic e = true ∧
    Idiom.link { extended with mixture := false } tonic e = false := by
  decide +kernel

private def reduction (k : Key) (d : Degree) : MusicTree Functional.Triad :=
  let c := diatonic k d .triad
  .event ⟨c.root,c.third,c.fifth⟩

def closingTree (k : Key) : MusicTree Functional.Triad :=
  .join .right (reduction k 4) (reduction k 0)

def opening : District := ⟨cMajor,pivotPlan.take 3,
  .join .right (reduction cMajor 0) (closingTree cMajor)⟩

def destination : District := ⟨gMajor,pivotPlan.drop 3,closingTree gMajor⟩

set_option maxHeartbeats 2500000 in
theorem open_route : route chorale toDominant opening [destination] false = true ∧
    route chorale toDominant opening [destination] true = false ∧
    District.check { destination with tree := closingTree cMajor } = false := by decide +kernel

end Examples
end Musiclib.Syntax.Harmony
