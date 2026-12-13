import Syntax.Polyphony.Ornaments
import Syntax.Phrase.Reduction

namespace Musiclib.Syntax
open Musiclib.Core

namespace Phrase.Ornament

theorem expansion_length {o : Ornament} {written : Event} {played : Voice}
    (h : o.fits written played = true) : 2 ≤ played.events.length := by
  cases written with
  | rest => simp [fits] at h
  | note p d =>
    obtain ⟨_ | ⟨e, _ | ⟨f, es⟩⟩⟩ := played
    · simp [fits, sounded] at h
    · cases e <;> cases o <;> simp [fits, sounded, pitches, pattern] at h
    · simp

inductive Contract : List Event → List Event → Prop
  | atSite (l r : List Event) {o : Ornament} {w : Event} {v : Voice} (h : o.fits w v = true) :
      Contract (l ++ v.events ++ r) (l ++ [w] ++ r)

theorem contract_sound {xs ys : List Event} (h : Contract xs ys) :
    ys.length < xs.length ∧ Voice.elapsed ys = Voice.elapsed xs := by
  cases h with
  | atSite l r ok =>
    refine ⟨?_, (unchanged_boundary ok l r).symm⟩
    have := expansion_length ok
    simp only [List.length_append, List.length_singleton]
    omega

theorem contract_terminating : WellFounded (fun ys xs ↦ Contract xs ys) := by
  apply Subrelation.wf _ (measure (List.length (α := Event))).wf
  intro ys xs h
  exact (contract_sound h).1

theorem turn_and_appoggiatura :
    let p : SpelledPitch := ⟨.E, 0, 4⟩
    let q : SpelledPitch := ⟨.F, 0, 4⟩
    let r : SpelledPitch := ⟨.D, 0, 4⟩
    Contract [.note q 1, .note p 1, .note r 1, .note p 1] [.note p 4] ∧
    Contract [.note q 1, .note p 1] [.note p 2] ∧
    turn.fits (.note p 4) ⟨[.note q 1, .note p 1, .note q 1, .note p 1]⟩ = false := by
  intro p q r
  exact ⟨.atSite [] [] (o := .turn) (w := .note p 4)
      (v := ⟨[.note q 1, .note p 1, .note r 1, .note p 1]⟩) (by decide +kernel),
    .atSite [] [] (o := .appoggiatura) (w := .note p 2)
      (v := ⟨[.note q 1, .note p 1]⟩) (by decide +kernel), by decide +kernel⟩

end Phrase.Ornament

namespace Polyphony.Reduction

def removable : Option Dyad → Dyad → Option Dyad → Bool
  | some l, m, some r => (classify l m r).any fun k ↦
      [Ornament.passing, .neighbor, .appoggiatura, .suspension].contains k
  | _, _, _ => false

theorem flanks {p q : Option Dyad} {x : Dyad} (h : removable p x q = true) :
    (∀ l ∈ p, l.stable = true) ∧ x.stable = false ∧ ∀ r ∈ q, r.stable = true := by
  cases p with
  | none => contradiction
  | some l =>
    cases q with
    | none => contradiction
    | some r =>
      rw [removable] at h
      cases eq : classify l x r with
      | none => simp [eq] at h
      | some k => simpa using endpoints_stable eq

theorem keep_stable {x : Dyad} (h : x.stable = true) (l r : Option Dyad) :
    removable l x r = false := by
  cases eq : removable l x r with
  | false => rfl
  | true => exact (Bool.false_ne_true ((flanks eq).2.1.symm.trans h)).elim

inductive Drop : Option Dyad → List Dyad → List Dyad → Prop
  | first {p : Option Dyad} {x : Dyad} {xs : List Dyad} (h : removable p x xs.head? = true) :
      Drop p (x :: xs) xs
  | later (p : Option Dyad) {x : Dyad} {xs ys} (h : Drop (some x) xs ys) :
      Drop p (x :: xs) (x :: ys)

def scan (p : Option Dyad) : List Dyad → List Dyad
  | [] => []
  | x :: xs => if removable p x xs.head? then scan (some x) xs else x :: scan (some x) xs

variable {p : Option Dyad} {x : Dyad} {xs ys : List Dyad}

theorem Drop.length (h : Drop p xs ys) : xs.length = ys.length + 1 := by
  induction h <;> simp_all

theorem Drop.previous (h : Drop (some x) xs ys) : x.stable = true ∨ xs.head? = ys.head? := by
  cases h with
  | first ok => exact Or.inl ((flanks ok).1 x rfl)
  | later => exact Or.inr rfl

theorem Drop.invariant (h : Drop p xs ys) : scan p xs = scan p ys := by
  induction h with
  | @first p x xs ok =>
    rw [scan, ite_eq_left ok]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := (flanks ok).2.2 y rfl
      simp [scan, keep_stable hy]
  | @later p x xs ys step ih =>
    simp only [scan, ih]
    rcases step.previous with h | h
    · rw [keep_stable h, keep_stable h]
    · rw [h]

abbrev Normal (p : Option Dyad) (xs : List Dyad) := ∀ ys, ¬ Drop p xs ys

theorem fixed (h : Normal p xs) : scan p xs = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hn : removable p x xs.head? ≠ true := fun ok ↦ h _ (.first ok)
    rw [scan, ite_eq_right hn, ih (p := some x) (fun _ step ↦ h _ (.later p step))]

theorem terminating (p : Option Dyad) : WellFounded (fun ys xs ↦ Drop p xs ys) := by
  apply Subrelation.wf _ (measure (List.length (α := Dyad))).wf
  intro ys xs h
  exact Nat.lt_of_succ_le h.length.ge

theorem normal_form (p : Option Dyad) (xs : List Dyad) :
    Relation.ReflTransGen (Drop p) xs (scan p xs) ∧ Normal p (scan p xs) := by
  induction xs using (terminating p).induction with
  | h xs ih =>
    by_cases step : ∃ ys, Drop p xs ys
    · obtain ⟨ys, m⟩ := step
      rw [m.invariant]
      exact ⟨(ih ys m).1.head m, (ih ys m).2⟩
    have done : Normal p xs := fun ys h ↦ step ⟨ys, h⟩
    rw [fixed done]
    exact ⟨.refl, done⟩

theorem unique_normal (path : Relation.ReflTransGen (Drop p) xs ys) (done : Normal p ys) :
    ys = scan p xs := by
  have eq : scan p xs = scan p ys := by
    clear done
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.invariant
  exact (eq.trans (fixed done)).symm

namespace Example

def c : Tone := ⟨1, 1, ⟨.C, 0, 5⟩, 1⟩
def g : Tone := ⟨0, 1, ⟨.G, 0, 4⟩, 2⟩
def prep : Dyad := ⟨1, 0, c, ⟨0, 0, ⟨.C, 0, 4⟩, 0⟩, false⟩
def tied : Dyad := ⟨2, 1, c, g, false⟩
def repeated : Dyad := ⟨2, 1, { c with index := 2, onset := 2 }, g, false⟩
def resolution : Dyad := ⟨3, 0, ⟨1, 2, ⟨.B, 0, 4⟩, 3⟩, g, false⟩

theorem suspension :
    classify prep tied resolution = some .suspension ∧
    classify prep repeated resolution = none ∧
    Drop none [prep, tied, resolution] [prep, resolution] ∧
    scan none [prep, repeated, resolution] = [prep, repeated, resolution] := by
  refine ⟨by decide +kernel, by decide +kernel, .later none (.first ?_), by decide +kernel⟩
  decide +kernel

end Example
end Polyphony.Reduction
end Musiclib.Syntax
