import Syntax.Traditions.Oral

namespace Musiclib.Syntax.Traditions.WaiataDavies
open Oral

structure Line where
  lyrics : List Syllable
  ticks : List (List ℕ)
  aligned : ticks.map List.length = lyrics.map (fun x ↦ x.notes.length)
  positive : ∀ n ∈ ticks.flatten, 0 < n

def score (s : ℤ) (p : Line) := (setting s p.lyrics, p.ticks)

theorem score_iff (s t : ℤ) (p q : Line) :
    score s p = score t q ↔
      q.lyrics.flatMap Syllable.notes = (p.lyrics.flatMap Syllable.notes).map (· + (t-s)) ∧
      p.ticks.flatten = q.ticks.flatten ∧
      p.lyrics.map (fun x ↦ x.notes.length) = q.lyrics.map (fun y ↦ y.notes.length) := by
  rw [score, score, Prod.mk.injEq, setting_cuts_iff, waiata]
  constructor
  · rintro ⟨⟨h,c⟩,d⟩
    exact ⟨h,congrArg List.flatten d,c⟩
  rintro ⟨h,d,c⟩
  exact ⟨⟨h,c⟩,recover_groups _ _ d (p.aligned.trans (c.trans q.aligned.symm))⟩

def first : Line :=
  ⟨[⟨"Te",0,[]⟩,⟨"ra",0,[]⟩,⟨"te",0,[1]⟩], [[4],[4],[6,2]], rfl, by decide⟩

def second : Line :=
  ⟨[⟨"pu",0,[]⟩,⟨"ko",0,[]⟩,⟨"hu",0,[1]⟩], [[4],[4],[6,2]], rfl, by decide⟩

theorem opening :
    first.lyrics.map Syllable.text ≠ second.lyrics.map Syllable.text ∧
    score 0 first = score 0 second ∧ setting 0 first.lyrics = [[0],[0],[0,1]] ∧
    first.ticks.flatten = [4,4,6,2] ∧ first.ticks.flatten.sum = 16 ∧
    second.ticks.flatten.sum = 16 := by decide +kernel

def shiftedCut : Line :=
  ⟨[⟨"pu",0,[]⟩,⟨"ko",0,[0]⟩,⟨"hu",1,[]⟩], [[4],[4,6],[2]], rfl, by decide⟩

theorem cut_matters :
    second.lyrics.map Syllable.text = shiftedCut.lyrics.map Syllable.text ∧
    second.lyrics.flatMap Syllable.notes = shiftedCut.lyrics.flatMap Syllable.notes ∧
    second.ticks.flatten = shiftedCut.ticks.flatten ∧
    shiftedCut.ticks.map List.length = [1,2,1] ∧
    setting 0 second.lyrics ≠ setting 0 shiftedCut.lyrics ∧
    score 0 second ≠ score 0 shiftedCut := by decide +kernel

def evenNotes : Line := ⟨second.lyrics, [[4],[4],[4,4]], rfl, by decide⟩

theorem duration_matters :
    setting 0 second.lyrics = setting 0 evenNotes.lyrics ∧
    second.ticks.map List.sum = evenNotes.ticks.map List.sum ∧
    second.ticks.flatten.sum = evenNotes.ticks.flatten.sum ∧
    score 0 second ≠ score 0 evenNotes := by decide +kernel

end Musiclib.Syntax.Traditions.WaiataDavies
