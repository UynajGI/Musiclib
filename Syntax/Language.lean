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

variable {k : SpelledPitch} {xs ys : List Triad}

abbrev Predominants (k : SpelledPitch) (xs : List Triad) :=
  ∀ c ∈ xs, Realizes k .predominant c

abbrev HasTonic (k : SpelledPitch) (xs : List Triad) := ∃ c ∈ xs, Realizes k .tonic c

inductive Blocks (k : SpelledPitch) : List Triad → Prop where
  | nil : Blocks k []
  | tonic {t tail} : Realizes k .tonic t → Blocks k tail → Blocks k (t :: tail)
  | cadence {pre d tail} : Predominants k pre → Realizes k .dominant d → Blocks k tail →
      Blocks k (pre ++ d :: tail)

abbrev Generated (k : SpelledPitch) (f : Region) (xs : List Triad) :=
  ∃ t : Analysis, t.surface = xs ∧ Derives k f t

theorem Blocks.append (h : Blocks k xs) (h' : Blocks k ys) : Blocks k (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | tonic ht _ ih => exact .tonic ht ih
  | cadence hp hd _ ih => rw [List.append_assoc, List.cons_append]; exact .cadence hp hd ih

private theorem singleton_block {c : Triad} (h : Realizes k .dominant c) : Blocks k [c] :=
  .cadence (pre := []) (by simp [Predominants]) h .nil

private def orderedWord (k : SpelledPitch) (f : Region) (xs : List Triad) : Prop :=
  match f with
  | .predominant => Predominants k xs
  | .dominant => Blocks k xs ∧ ¬ HasTonic k xs
  | .tonic => Blocks k xs

private theorem excludes_tonic {c : Triad}
    (h : Realizes k .predominant c ∨ Realizes k .dominant c) :
    ¬ Realizes k .tonic c := by
  intro ht
  have a := ht.1
  rcases h with h | h <;> have b := h.1 <;> simp [Region.rootOffset] at a b <;> omega

private theorem word_of_tree {f : Region} {t : Analysis} (h : Derives k f t) :
    orderedWord k f t.surface := by
  induction h with
  | @terminal f c hc =>
    cases f with
    | tonic => exact .tonic hc .nil
    | predominant => simpa [orderedWord, Predominants, MusicTree.surface] using hc
    | dominant =>
      refine ⟨singleton_block hc, ?_⟩
      simpa [HasTonic, MusicTree.surface] using excludes_tonic (Or.inr hc)
  | resolve _ ht ih => exact Blocks.append ih.1 (.tonic ht .nil)
  | prepare _ hd ih =>
    refine ⟨Blocks.cadence ih hd .nil, ?_⟩
    rintro ⟨c, hc, ht⟩
    rw [MusicTree.surface, MusicTree.surface, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact excludes_tonic (Or.inl (ih c hc)) ht
    · exact excludes_tonic (Or.inr hd) ht
  | depart _ _ it idom => exact Blocks.append it idom.1
  | @prolong f side l r _ _ il ir =>
    cases f with
    | tonic => exact Blocks.append il ir
    | predominant =>
      intro c hc
      exact (List.mem_append.mp hc).elim (il c) (ir c)
    | dominant =>
      refine ⟨Blocks.append il.1 ir.1, ?_⟩
      rintro ⟨c, hc, ht⟩
      exact (List.mem_append.mp hc).elim (fun e ↦ il.2 ⟨c, e, ht⟩) (fun e ↦ ir.2 ⟨c, e, ht⟩)

private theorem prolong_words {f : Region} (a : Generated k f xs) (b : Generated k f ys) :
    Generated k f (xs ++ ys) := by
  obtain ⟨l, rfl, hl⟩ := a
  obtain ⟨r, rfl, hr⟩ := b
  exact ⟨_, rfl, .prolong .left hl hr⟩

theorem predominant_iff : Generated k .predominant xs ↔ xs ≠ [] ∧ Predominants k xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨List.ne_nil_of_mem t.head_mem_surface, word_of_tree h⟩
  · rintro ⟨ne, h⟩
    induction xs with
    | nil => exact (ne rfl).elim
    | cons c xs ih =>
      have first : Generated k .predominant [c] := ⟨.event c, rfl, .terminal (h c (by simp))⟩
      by_cases e : xs = []
      · rw [e]; exact first
      · exact prolong_words first (ih e (fun d hd ↦ h d (List.mem_cons_of_mem _ hd)))

private theorem dominant_block {d : Triad} (hp : Predominants k xs) (hd : Realizes k .dominant d) :
    Generated k .dominant (xs ++ [d]) := by
  by_cases e : xs = []
  · subst xs; exact ⟨.event d, rfl, .terminal hd⟩
  obtain ⟨s, rfl, hs⟩ := predominant_iff.mpr ⟨e, hp⟩
  exact ⟨_, rfl, .prepare hs hd⟩

theorem dominant_iff : Generated k .dominant xs ↔ xs ≠ [] ∧ Blocks k xs ∧ ¬ HasTonic k xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨List.ne_nil_of_mem t.head_mem_surface, word_of_tree h⟩
  · rintro ⟨ne, h, nt⟩
    induction h with
    | nil => exact (ne rfl).elim
    | tonic ht _ _ => exact (nt ⟨_, List.mem_cons_self, ht⟩).elim
    | @cadence pre d tail hp hd _ ih =>
      by_cases e : tail = []
      · subst tail; exact dominant_block hp hd
      have right := ih e (fun ⟨c, hc, ht⟩ ↦ nt ⟨c,
        List.mem_append_right _ (List.mem_cons_of_mem _ hc), ht⟩)
      simpa only [List.append_assoc, List.singleton_append] using
        prolong_words (dominant_block hp hd) right

private theorem extend_tonic (h : Blocks k ys) (ht : Generated k .tonic xs) :
    Generated k .tonic (xs ++ ys) := by
  induction h generalizing xs with
  | nil => simpa
  | @tonic t tail hk _ ih =>
    have first : Generated k .tonic [t] := ⟨.event t, rfl, .terminal hk⟩
    simpa using ih (prolong_words ht first)
  | @cadence pre d tail hp hd _ ih =>
    have left : Generated k .tonic (xs ++ (pre ++ [d])) := by
      obtain ⟨t, rfl, ht⟩ := ht
      obtain ⟨u, eq, hu⟩ := dominant_block hp hd
      exact ⟨_, by rw [MusicTree.surface, eq], .depart ht hu⟩
    simpa using ih left

private theorem first_tonic (h : Blocks k xs) (hi : HasTonic k xs) :
    ∃ pre t tail, xs = pre ++ t :: tail ∧ (pre = [] ∨ Generated k .dominant pre) ∧
      Realizes k .tonic t ∧ Blocks k tail := by
  induction h with
  | nil => simp [HasTonic] at hi
  | tonic ht hb _ => exact ⟨[], _, _, rfl, Or.inl rfl, ht, hb⟩
  | @cadence pre d tail hp hd _ ih =>
    have ht : HasTonic k tail := by
      obtain ⟨c, hc, ht⟩ := hi
      rw [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact (excludes_tonic (Or.inl (hp c hc)) ht).elim
      · exact (excludes_tonic (Or.inr hd) ht).elim
      · exact ⟨c, hc, ht⟩
    obtain ⟨before, t, rest, rfl, eq, hk, hb⟩ := ih ht
    refine ⟨(pre ++ [d]) ++ before, t, rest, by simp, Or.inr ?_, hk, hb⟩
    rcases eq with rfl | e
    · simpa using dominant_block hp hd
    · exact prolong_words (dominant_block hp hd) e

theorem tonic_iff : Generated k .tonic xs ↔ Blocks k xs ∧ HasTonic k xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨word_of_tree h, t.head, t.head_mem_surface, h.head_realizes⟩
  · rintro ⟨h, hi⟩
    obtain ⟨pre, c, tail, rfl, hp, hc, hb⟩ := first_tonic h hi
    have base : Generated k .tonic (pre ++ [c]) := by
      rcases hp with rfl | ⟨d, rfl, hd⟩
      · exact ⟨.event c, rfl, .terminal hc⟩
      · exact ⟨_, rfl, .resolve hd hc⟩
    simpa using extend_tonic hb base

theorem parses_iff (k : SpelledPitch) (xs : List Triad) :
    (∃ t, t ∈ analyses k .tonic xs) ↔ Blocks k xs ∧ HasTonic k xs := by
  rw [← tonic_iff]
  exact exists_congr (fun t ↦ mem_analyses k .tonic xs t)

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
