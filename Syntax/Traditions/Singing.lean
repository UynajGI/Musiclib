import Syntax.Traditions.Oral

namespace Musiclib.Syntax.Traditions.Singing
open Oral

namespace Katajjait

abbrev Alternates (f : ℕ → Bool) := ∀ i, f (i + 1) = !(f i)

abbrev Duo (n d : ℕ) (a b : Bool) (f g : ℕ → Bool) :=
  f 0 = a ∧ g 0 = b ∧ Alternates f ∧ Alternates g ∧
  f n = a ∧ g n = b ∧ ∀ i, g (i + d) = f i

theorem determined {f : ℕ → Bool} {a : Bool} (h : Alternates f) (ha : f 0 = a) :
    f = breath a := by
  funext i
  induction i with
  | zero => simpa [breath] using ha
  | succ i ih => rw [h, ih, next]

theorem duo_iff (n d : ℕ) (a b : Bool) :
    (∃ f g, Duo n d a b f g) ↔ n % 2 = 0 ∧ breath b d = a := by
  constructor
  · rintro ⟨f, g, hf, hg, sf, sg, cf, _, lag⟩
    have hd := lag 0
    rw [zero_add, determined sg hg, hf] at hd
    exact ⟨(katajjait n).mp ⟨f, sf, cf.trans hf.symm⟩, hd⟩
  rintro ⟨even, align⟩
  refine ⟨breath a, breath b, rfl, rfl, next a, next b, by simp [breath, even],
    by simp [breath, even], ?_⟩
  intro i
  induction i with
  | zero => rw [zero_add, align]; rfl
  | succ i ih => rw [Nat.succ_add, next, ih, next]

theorem half_beat (n : ℕ) (a b : Bool) :
    (∃ f g, Duo n 1 a b f g) ↔ n % 2 = 0 ∧ b ≠ a := by
  rw [duo_iff]
  cases a <;> cases b <;> simp [breath]

theorem unique {n d : ℕ} {a b : Bool} {f g : ℕ → Bool} (h : Duo n d a b f g) :
    (f, g) = (breath a, breath b) :=
  Prod.ext (determined h.2.2.1 h.1) (determined h.2.2.2.1 h.2.1)

end Katajjait

namespace Waiata

structure Group (α : Type) where
  syllable : α
  onset : ℤ
  tail : List ℤ

variable {α : Type}

def words (xs : List (Group α)) := xs.map Group.syllable

def melody (xs : List (Group α)) := xs.flatMap fun x ↦ x.onset :: x.tail

def lengths (xs : List (Group α)) := xs.map fun x ↦ x.tail.length + 1

theorem capacity (xs : List (Group α)) :
    (words xs).length ≤ (melody xs).length ∧ (melody xs).length = (lengths xs).sum := by
  induction xs with
  | nil => simp [words, melody, lengths]
  | cons x xs ih =>
    simp only [words, lengths, melody, List.length_map, List.flatMap_cons, List.map_cons,
      List.length_cons, List.length_append, List.sum_cons] at ih ⊢
    omega

abbrev Fits (text : List α) (notes : List ℤ) :=
  ∃ xs : List (Group α), words xs = text ∧ melody xs = notes

theorem fits_iff (text : List α) (notes : List ℤ) :
    Fits text notes ↔ text.length ≤ notes.length ∧ (text = [] → notes = []) := by
  constructor
  · rintro ⟨xs, rfl, rfl⟩
    refine ⟨(capacity xs).1, ?_⟩
    cases xs <;> simp [words, melody]
  induction text generalizing notes with
  | nil =>
    rintro ⟨_, h⟩
    exact ⟨[], rfl, (h rfl).symm⟩
  | cons x xs ih =>
    rintro ⟨h, _⟩
    cases notes with
    | nil => simp at h
    | cons y ys =>
      by_cases e : xs = []
      · subst xs
        exact ⟨[⟨x, y, ys⟩], rfl, by simp [melody]⟩
      obtain ⟨zs, hz, hm⟩ := ih ys ⟨by simpa using h, fun he ↦ (e he).elim⟩
      refine ⟨⟨x, y, []⟩ :: zs, ?_, ?_⟩
      · exact congrArg (List.cons x) hz
      · exact congrArg (List.cons y) hm

abbrev Same (s t : ℤ) (xs ys : List (Group α)) :=
  relativeLine s (melody xs) = relativeLine t (melody ys)

theorem same_iff (s t : ℤ) (xs ys : List (Group α)) :
    Same s t xs ys ↔ melody ys = (melody xs).map (· + (t - s)) := waiata _ _ _ _

theorem stanza (s t : ℤ) (xs : List (Group α)) (text : List α) :
    (∃ ys, words ys = text ∧ Same s t xs ys) ↔
      text.length ≤ (melody xs).length ∧ (text = [] → xs = []) := by
  simp only [same_iff]
  change Fits text ((melody xs).map (· + (t - s))) ↔ _
  rw [fits_iff, List.length_map, List.map_eq_nil_iff]
  cases xs <;> simp [melody]

theorem changed_syllables :
    let x : List (Group ℕ) := [⟨0, 5, [6]⟩, ⟨1, 5, []⟩]
    let y : List (Group ℕ) := [⟨0, 8, []⟩, ⟨1, 9, []⟩, ⟨2, 8, []⟩]
    let z : List (Group ℕ) := [⟨0, 8, []⟩, ⟨1, 7, []⟩, ⟨2, 8, []⟩]
    Same 5 8 x y ∧ lengths x ≠ lengths y ∧ words y = words z ∧ ¬ Same 5 8 x z := by
  decide +kernel

end Waiata
end Musiclib.Syntax.Traditions.Singing
