import Syntax.Form.Derivation

namespace Musiclib.Syntax.Phrase.Form
open Musiclib.Core

abbrev Seam := Plan → Plan → ℕ

def attach (k : Seam) (a b : Plan) := Plan.join (k a b) a b

def link (k : Seam) (a b : Plan) : Option Passage → Plan
  | none => attach k a b
  | some p => attach k (attach k a (.leaf .transition p)) b

def sectionPlan (role : Role) (s : Section) := Plan.leaf role s.music

def Ternary.plan (f : Ternary) (k : Seam) : Plan :=
  let ab := link k (sectionPlan .theme f.opening) (sectionPlan .contrast f.middle) f.transition
  link k ab (sectionPlan .reprise f.reprise) f.retransition

theorem Ternary.bridge {f : Ternary} (h : f.valid = true)
    (away : sameKey f.opening.endKey f.middle.startKey = false) :
    ∃ p, f.transition = some p ∧ p.opens f.opening.endKey = true ∧
      p.cadence? f.middle.startKey = some .half := by
  simp only [Ternary.valid, Bool.and_eq_true] at h
  have step := h.1.2
  cases e : f.transition with
  | none => simp [connects, e, away] at step
  | some p => exact ⟨p, rfl, by simpa [connects, e] using step⟩

def connected (ss : List Section) : Bool :=
  (ss.zipWith (fun a b ↦ connects a b none) ss.tail).all id

def distinctThemes : List Section → Bool
  | [] => true
  | a :: ss => ss.all (fun b ↦ !sameMotive a.theme b.theme) && distinctThemes ss

def through (a b : Section) (rest : List Section) : Bool :=
  let ss := a :: b :: rest
  ss.all Section.valid && connected ss && distinctThemes ss

theorem no_return {a b x : Section} {rest : List Section} (h : through a b rest = true)
    (hx : x ∈ b :: rest) : sameMotive a.theme x.theme = false := by
  have d := (Bool.and_eq_true_iff.mp h).2
  rw [distinctThemes] at d
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp d).1 x hx

def leg (a : Section) (x : Section × Section) : Bool :=
  x.1.valid && !sameMotive a.theme x.1.theme && x.2.closed && sameMotive a.theme x.2.theme

def ritornello (a : Section) (inner : List (Section × Section)) (solo last : Section) : Bool :=
  let turns := inner ++ [(solo,last)]
  a.closed && turns.all (leg a) && connected (a :: turns.flatMap (fun x ↦ [x.1,x.2])) &&
    sameKey a.startKey last.endKey

theorem tutti_contour {a solo last s t : Section} {inner : List (Section × Section)}
    (h : ritornello a inner solo last = true) (hx : (s,t) ∈ inner ++ [(solo,last)]) :
    contour a.theme = contour t.theme ∧ sameMotive a.theme s.theme = false := by
  simp only [ritornello, Bool.and_eq_true] at h
  have hl := List.all_eq_true.mp h.1.1.2 (s,t) hx
  simp only [leg, Bool.and_eq_true] at hl
  have eq := hl.2
  simp only [sameMotive, Bool.and_eq_true, beq_iff_eq] at eq
  exact ⟨congrArg (fun xs : List Interval ↦ xs.map fun i ↦ i.chromatic.sign) eq.1.2,
    by simpa using hl.1.1.2⟩

inductive Design where
  | binary (a b : Section) (repeatA repeatB : Bool)
  | ternary (f : Ternary)
  | variations (a : Section) (vs : List Section)
  | rondo (f : Rondo)
  | compound (a b c : Ternary) (outward inward : Option Passage)
  | through (a b : Section) (rest : List Section)
  | ritornello (a : Section) (inner : List (Section × Section)) (solo last : Section)

def Design.valid : Design → Bool
  | .binary a b _ _ => continuousBinary a b && !sameMotive a.theme b.theme
  | .ternary f => f.valid
  | .variations a vs => Form.variations a vs
  | .rondo f => f.valid
  | .compound a b c out back =>
      a.valid && b.valid && c.valid && episode a.opening b.opening &&
      returnOf a.opening c.opening && connects a.reprise b.opening out &&
      connects b.reprise c.opening back
  | .through a b rest => Form.through a b rest
  | .ritornello a inner s t => Form.ritornello a inner s t

def optionalRepeat (yes : Bool) (a : Plan) := if yes then Plan.twice a else a

def turns (k : Seam) (a : Plan) : List (Section × Section) → Plan
  | [] => a
  | (s,t) :: xs => turns k (attach k (attach k a (sectionPlan .solo s)) (sectionPlan .tutti t)) xs

def Design.plan (k : Seam) : Design → Plan
  | .binary a b ra rb =>
    attach k (optionalRepeat ra (sectionPlan .theme a))
      (optionalRepeat rb (sectionPlan .contrast b))
  | .ternary f => f.plan k
  | .variations a vs =>
    vs.foldl (fun x s ↦ attach k x (sectionPlan .variation s)) (sectionPlan .theme a)
  | .rondo f =>
    let abac := link k (f.firstCycle.plan k) (sectionPlan .contrast f.secondEpisode) f.transition
    link k abac (sectionPlan .reprise f.lastRefrain) f.retransition
  | .compound a b c out back => link k (link k (a.plan k) (b.plan k) out) (c.plan k) back
  | .through a b rest =>
    (b :: rest).foldl (fun x s ↦ attach k x (sectionPlan .contrast s)) (sectionPlan .theme a)
  | .ritornello a inner s t => turns k (sectionPlan .tutti a) (inner ++ [(s,t)])

def Plan.roles : Plan → List Role
  | .leaf r _ => [r]
  | .join _ a b => a.roles ++ b.roles
  | .twice p => p.roles ++ p.roles

theorem turns_roles (k : Seam) (a : Plan) (xs : List (Section × Section)) :
    (turns k a xs).roles = a.roles ++ xs.flatMap (fun _ ↦ [Role.solo, Role.tutti]) := by
  induction xs generalizing a with
  | nil => simp [turns]
  | cons x xs ih =>
    obtain ⟨s,t⟩ := x
    rw [turns, ih]
    simp [attach, sectionPlan, Plan.roles]

def Design.check (d : Design) (k : Seam) (book : Book) (xs : List Occurrence) : Bool :=
  d.valid && covers book (d.plan k) xs

theorem Design.check_iff (d : Design) (k : Seam) (book : Book) (xs : List Occurrence) :
    d.check k book xs = true ↔ d.valid = true ∧ Derives book (d.plan k) xs := by
  rw [Design.check, Bool.and_eq_true, coverage_iff]

namespace Example
private def c : SpelledPitch := ⟨.C,0,4⟩
private def g : SpelledPitch := ⟨.G,0,4⟩
private def voice (oct : ℤ) (xs : List Letter) : Voice := ⟨xs.map fun x ↦ .note ⟨x,0,oct⟩ 1⟩
private def bars (u b : List Letter) : Passage := ⟨voice 4 u, voice 3 b⟩
private def home (u : Letter) : Section := ⟨c,c,2,bars [.C,u,.D,.C] [.C,.C,.G,.C]⟩
private def away : Section := ⟨g,g,2,bars [.G,.B,.A,.G] [.G,.G,.D,.G]⟩
private def outward : Section := ⟨c,g,2,bars [.C,.D,.A,.G] [.C,.C,.D,.G]⟩
private def inward : Section := ⟨g,c,2,bars [.B,.G,.D,.C] [.G,.G,.G,.C]⟩
private def simple (u : Letter) : Ternary := ⟨home u, home .G, home u, none, none⟩
private def a := home .E
private def abaca : Rondo := ⟨simple .E,home .D,a,none,none⟩

theorem forms :
    (Design.binary outward inward true true).valid = true ∧
    (Design.binary outward away true true).valid = false ∧
    (Design.ternary (simple .E)).valid = true ∧ (Design.ternary (simple .G)).valid = false ∧
    (Design.variations a [home .D,home .G]).valid = true ∧
    (Design.variations a [home .D,home .D]).valid = false ∧
    (Design.rondo abaca).valid = true ∧
    (Design.rondo { abaca with secondEpisode := home .G }).valid = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem nested :
    (Design.compound (simple .E) (simple .D) (simple .E) none none).valid = true ∧
    (Design.compound (simple .E) (simple .D) (simple .D) none none).valid = false ∧
    (Design.through a outward [inward]).valid = true ∧
    (Design.through a outward [inward,a]).valid = false ∧
    (Design.ritornello a [(outward,away)] inward a).valid = true ∧
    (Design.ritornello a [] outward away).valid = false ∧ returnOf a away = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem torelli_bars :
    let spans := [19,2,15,11,16,14,16]
    spans.sum = 93 ∧ spans.scanl (· + ·) 0 = [0,19,21,36,47,63,77,93] := by decide

end Example
end Musiclib.Syntax.Phrase.Form
