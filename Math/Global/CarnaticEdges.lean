import Math.Global.Carnatic

namespace Musiclib.Global.Carnatic

abbrev Ban := Finset (ℕ × ℕ)

def permitted (ban : Ban) (xs : List ℕ) : Bool :=
  (xs.zip xs.tail).all fun edge ↦ decide (edge ∉ ban)

def Daughter.respects {m : Mother} (d : Daughter m) (up down : Ban) : Prop :=
  (∀ e ∈ d.ascent.zip d.ascent.tail, e ∉ up) ∧ (∀ e ∈ d.descent.zip d.descent.tail, e ∉ down)

def allowedMothers (up down : Ban) (xs ys : List ℕ) :=
  (mothers xs ys).filter fun _ ↦ permitted up xs = true ∧ permitted down ys = true

theorem allowedMothers_iff (m : Mother) (up down : Ban) (xs ys : List ℕ) :
    m ∈ allowedMothers up down xs ys ↔
      ∃ d : Daughter m, d.ascent = xs ∧ d.descent = ys ∧ d.respects up down := by
  simp only [allowedMothers, Finset.mem_filter, mothers_iff, permitted, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d, rfl, rfl⟩, hu, hd⟩
    exact ⟨d, rfl, rfl, hu, hd⟩
  · rintro ⟨d, rfl, rfl, h⟩
    exact ⟨⟨d, rfl, rfl⟩, h⟩

theorem direction_matters (m : Mother) :
    m ∈ allowedMothers {(7,0)} {(0,7)} [0,7] [7,0] ∧
    m ∉ allowedMothers {(0,7)} {(7,0)} [0,7] [7,0] ∧
    m ∈ allowedMothers {(0,0)} {(0,0)} [0] [0] ∧
    m ∉ allowedMothers ∅ ∅ [] [0] := by
  simp [allowedMothers, permitted, mothers, scale]

end Musiclib.Global.Carnatic
