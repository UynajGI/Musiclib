import Syntax.Traditions.Singing

namespace Musiclib.Syntax.Traditions.WaiataEnding
open Singing.Waiata

variable {α : Type}

def retune (d : ℤ) (xs : List (Singing.Waiata.Group α)) :=
  xs.map fun x ↦ { x with onset := x.onset + d, tail := x.tail.map (· + d) }

theorem retune_data (d : ℤ) (xs : List (Singing.Waiata.Group α)) :
    words (retune d xs) = words xs ∧ lengths (retune d xs) = lengths xs ∧
      melody (retune d xs) = (melody xs).map (· + d) := by
  induction xs with
  | nil => simp [retune, words, lengths, melody]
  | cons x xs ih =>
    simp only [retune, words, lengths, melody, List.map_cons, List.flatMap_cons,
      List.map_append, List.length_map] at ih ⊢
    exact ⟨congrArg (List.cons x.syllable) ih.1,
      congrArg (List.cons (x.tail.length + 1)) ih.2.1,
      congrArg (fun ns ↦ (x.onset + d) :: x.tail.map (· + d) ++ ns) ih.2.2⟩

theorem same_suffix (s t : ℤ) (pre xs ys : List (Singing.Waiata.Group α)) :
    Same s t (pre ++ xs) (retune (t - s) pre ++ ys) ↔ Same s t xs ys := by
  have append (a b : List (Singing.Waiata.Group α)) :
      melody (a ++ b) = melody a ++ melody b := List.flatMap_append
  rw [same_iff, same_iff, append, append, (retune_data _ _).2.2, List.map_append]
  exact ⟨List.append_cancel_left, congrArg (_ ++ ·)⟩

abbrev CanEnd (s t : ℤ) (pre xs : List (Singing.Waiata.Group α)) (v : α) :=
  ∃ ys, words ys = words xs ++ [v] ∧ Same s t (pre ++ xs) (retune (t - s) pre ++ ys)

theorem canEnd_iff (s t : ℤ) (pre xs : List (Singing.Waiata.Group α)) (v : α) :
    CanEnd s t pre xs v ↔ (words xs).length < (melody xs).length := by
  simp only [CanEnd, same_suffix]
  rw [stanza]
  simp

theorem last_iff (s t : ℤ) (pre : List (Singing.Waiata.Group α))
    (x : Singing.Waiata.Group α) (v : α) :
    CanEnd s t pre [x] v ↔ x.tail ≠ [] := by
  rw [canEnd_iff]
  simp [words, melody, List.length_pos_iff]

abbrev FinalSize (notes : List ℤ) (x v : α) (k : ℕ) :=
  ∃ a b : Singing.Waiata.Group α, a.syllable = x ∧ b.syllable = v ∧
    melody [a, b] = notes ∧ b.tail.length + 1 = k

theorem finalSize_iff (notes : List ℤ) (x v : α) (k : ℕ) :
    FinalSize notes x v k ↔ 0 < k ∧ k < notes.length := by
  constructor
  · rintro ⟨a, b, _, _, rfl, rfl⟩
    simp [melody]
  rintro ⟨pos, lt⟩
  have cut := List.take_append_drop (notes.length - k) notes
  have left : (notes.take (notes.length - k)).length = notes.length - k := by
    rw [List.length_take, min_eq_left (by omega)]
  have right : (notes.drop (notes.length - k)).length = k := by
    rw [List.length_drop]
    omega
  generalize notes.take (notes.length - k) = a at cut left
  generalize notes.drop (notes.length - k) = b at cut right
  obtain _ | ⟨u, us⟩ := a
  · simp at left
    omega
  obtain _ | ⟨w, ws⟩ := b
  · simp at right
    omega
  exact ⟨⟨x, u, us⟩, ⟨v, w, ws⟩, rfl, rfl, by simpa [melody] using cut, right⟩

theorem example_ending :
    let a : Singing.Waiata.Group String := ⟨"mi", 5, [6]⟩
    let b : Singing.Waiata.Group String := ⟨"ro", 5, []⟩
    CanEnd 5 8 [] [a, b] "i" ∧ ¬ CanEnd 5 8 [a] [b] "i" ∧
      CanEnd 5 8 [⟨"mi", 5, []⟩] [⟨"ro", 6, [5]⟩] "i" ∧
      FinalSize [9, 8] "ro" "i" 1 ∧ ¬ FinalSize [9, 8] "ro" "i" 2 := by
  simp only [canEnd_iff, finalSize_iff]
  decide +kernel

end Musiclib.Syntax.Traditions.WaiataEnding
