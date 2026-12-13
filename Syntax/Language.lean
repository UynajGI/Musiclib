import Syntax.Grammar

namespace Musiclib.Syntax.Functional
open Musiclib.Core

abbrev Analysis := MusicTree Triad

private def leaf : List Triad → List Analysis
  | [x] => [.event x]
  | _ => []

def trees : ℕ → List Triad → List Analysis
  | 0, _ => []
  | n + 1, xs => leaf xs ++ (List.range (xs.length - 1)).flatMap fun i ↦
    (trees n (xs.take (i + 1))).flatMap fun l ↦ (trees n (xs.drop (i + 1))).flatMap fun r ↦
      [.join .left l r, .join .right l r]

private theorem trees_sound {n : ℕ} {xs : List Triad} {t : Analysis} (h : t ∈ trees n xs) :
    t.surface = xs := by
  induction n generalizing xs t with
  | zero => simp [trees] at h
  | succ n ih =>
    simp only [trees, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with he | ⟨i, _, l, hl, r, hr, h⟩
    · unfold leaf at he
      split at he
      · rw [List.mem_singleton] at he
        subst t
        rfl
      · cases he
    · rcases h with rfl | rfl <;> rw [MusicTree.surface, ih hl, ih hr, List.take_append_drop]

private theorem nonempty_surface (t : Analysis) : 0 < t.surface.length :=
  List.length_pos_of_mem t.head_mem_surface

private theorem trees_complete (t : Analysis) {n : ℕ} (h : t.surface.length ≤ n) :
    t ∈ trees n t.surface := by
  induction t generalizing n with
  | event x =>
    cases n with
    | zero => simp [MusicTree.surface] at h
    | succ n => exact List.mem_append_left _ (List.mem_singleton_self _)
  | join s l r il ir =>
    have pl := nonempty_surface l
    have pr := nonempty_surface r
    rw [MusicTree.surface, List.length_append] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [MusicTree.surface, trees, List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨l.surface.length - 1, ?_, ?_⟩)
      · rw [List.mem_range, List.length_append]
        omega
      rw [Nat.sub_add_cancel pl, List.take_left, List.drop_left]
      exact List.mem_flatMap.mpr ⟨l, il (by omega), List.mem_flatMap.mpr
        ⟨r, ir (by omega), by cases s <;> simp⟩⟩

def analyses (k : SpelledPitch) (f : Region) (xs : List Triad) :=
  (trees xs.length xs).filter fun t ↦ recognize k t f

theorem mem_analyses (k : SpelledPitch) (f : Region) (xs : List Triad) (t : Analysis) :
    t ∈ analyses k f xs ↔ t.surface = xs ∧ Derives k f t := by
  rw [analyses, List.mem_filter, recognize_iff]
  exact ⟨fun h ↦ ⟨trees_sound h.1, h.2⟩, by rintro ⟨rfl, h⟩; exact ⟨trees_complete t le_rfl, h⟩⟩

open Examples in
theorem analyses_examples :
    analyses cMajor .tonic [] = [] ∧ analyses cMajor .tonic [chordIV, chordI] = [] ∧
    analyses cMajor .tonic [chordI, chordI] =
      [.join .left (.event chordI) (.event chordI), .join .right (.event chordI) (.event chordI)] ∧
    .join .right (.join .right (.event chordIV) (.event chordV)) (.event chordI) ∈
      analyses cMajor .tonic [chordIV, chordV, chordI] := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  exact (mem_analyses _ _ _ _).mpr ⟨rfl, authenticCadence⟩

end Musiclib.Syntax.Functional
