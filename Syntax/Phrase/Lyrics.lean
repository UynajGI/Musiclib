import Mathlib.Data.Fintype.Card
import Syntax.Instruments.Breath

namespace Musiclib.Syntax.Phrase.Lyrics
open Musiclib.Core Musiclib.Syntax.Instruments Musiclib.Syntax.Instruments.Breath.Singing

variable {n m : ℕ}

abbrev Underlay (f : Fin n → Fin m) := Monotone f ∧ Function.Surjective f

def lastExtra (hm : 0 < m) (i : Fin n) : Fin m := ⟨min i.val (m - 1), by omega⟩

def firstExtra (hm : 0 < m) (i : Fin n) : Fin m := ⟨i.val - (n - m), by omega⟩

theorem last_valid (hm : 0 < m) (h : m ≤ n) : Underlay (lastExtra (n := n) hm) := by
  constructor
  · intro i j hij
    exact min_le_min (show i.val ≤ j.val from hij) le_rfl
  · intro j
    refine ⟨⟨j.val, j.isLt.trans_le h⟩, Fin.ext ?_⟩
    exact min_eq_left (by change j.val ≤ m - 1; omega)

theorem first_valid (hm : 0 < m) (h : m ≤ n) : Underlay (firstExtra (n := n) hm) := by
  constructor
  · intro i j hij
    exact Nat.sub_le_sub_right hij _
  · intro j
    refine ⟨⟨j.val + (n - m), by omega⟩, Fin.ext ?_⟩
    exact Nat.add_sub_cancel _ _

theorem exists_iff : (∃ f : Fin n → Fin m, Underlay f) ↔ m ≤ n ∧ (m = 0 → n = 0) := by
  constructor
  · rintro ⟨f, _, onto⟩
    refine ⟨by simpa using Fintype.card_le_of_surjective f onto, ?_⟩
    intro hm
    by_contra hn
    have := (f ⟨0, Nat.pos_of_ne_zero hn⟩).isLt
    omega
  · rintro ⟨h, zero⟩
    by_cases hm : m = 0
    · obtain rfl := zero hm
      subst m
      exact ⟨id, monotone_id, Function.surjective_id⟩
    · exact ⟨_, last_valid (Nat.pos_of_ne_zero hm) h⟩

theorem syllabic {f : Fin n → Fin n} (hf : Underlay f) : f = id := by
  have strict := hf.1.strictMono_of_injective (Finite.injective_iff_surjective.mpr hf.2)
  have bound (i : Fin n) : i ≤ f i := by
    induction i using (measure (fun x : Fin n ↦ x.val)).wf.induction with
    | h i ih =>
      by_contra! h
      exact (ih (f i) h).not_gt (strict h)
  funext i
  change f i = i
  induction i using (measure (fun x : Fin n ↦ x.val)).wf.induction with
  | h i ih =>
    obtain ⟨j, hj⟩ := hf.2 i
    rcases ((bound j).trans hj.le).eq_or_lt with rfl | lt
    · exact hj
    · exact (lt.ne ((ih j lt).symm.trans hj)).elim

theorem unique_iff : (∃! f : Fin n → Fin m, Underlay f) ↔ n = m ∨ (m = 1 ∧ 0 < n) := by
  constructor
  · rintro ⟨f, hf, unique⟩
    obtain ⟨h, zero⟩ := exists_iff.mp ⟨f, hf⟩
    by_cases many : 1 < m ∧ m < n
    · have hm : 0 < m := by omega
      have eq := (unique _ (first_valid hm h)).trans (unique _ (last_valid hm h)).symm
      have atOne := congrArg Fin.val (congrFun eq ⟨1, by omega⟩)
      change 1 - (n - m) = min 1 (m - 1) at atOne
      omega
    · by_cases hm : m = 0
      · exact Or.inl ((zero hm).trans hm.symm)
      · omega
  · rintro (rfl | ⟨rfl, hn⟩)
    · exact ⟨id, ⟨monotone_id, Function.surjective_id⟩, fun _ h ↦ syllabic h⟩
    · exact ⟨_, last_valid (m := 1) (by decide) hn, fun _ _ ↦ Subsingleton.elim _ _⟩

theorem melisma {f : Fin n → Fin m} (hf : Underlay f) (h : m < n) :
    ∃ i j : Fin n, i < j ∧ f i = f j := by
  by_contra! split
  have inj : Function.Injective f := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun lt ↦ split j i lt eq.symm)
      (le_of_not_gt fun lt ↦ split i j lt eq)
  exact h.not_ge (by simpa using Fintype.card_le_of_injective inj)

structure TextUnit where
  syllable : Syllable
  filler : Bool
  direction : Option ℤ

abbrev Stress (text : Fin m → TextUnit) (f : Fin n → Fin m) (weight : Fin n → ℕ) :=
  ∀ i j, (text (f i)).syllable.word = (text (f j)).syllable.word →
    (text (f i)).syllable.stress < (text (f j)).syllable.stress → weight i < weight j

abbrev Tone (text : Fin m → TextUnit) (f : Fin n → Fin m) (tune : Fin n → Note) :=
  ∀ i j, i.val + 1 = j.val → f i = f j → (text (f i)).direction = none ∨
    (text (f i)).direction = some ((tune j).pitch.chromatic - (tune i).pitch.chromatic).sign

abbrev Sustains (note : Note) (beat : Duration) := note.start < beat ∧ beat < note.stop

private def sampleText (i : Fin 2) : TextUnit :=
  if i = 0 then ⟨⟨"甲", 0, 1⟩, false, some 1⟩ else ⟨⟨"呀", 0, 0⟩, true, none⟩

private def sampleTune (i : Fin 3) : Note :=
  if i = 0 then ⟨0, 0, ⟨.G, 0, 4⟩, 0, 2⟩
  else if i = 1 then ⟨0, 1, ⟨.E, 0, 4⟩, 2, 3⟩ else ⟨0, 2, ⟨.D, 0, 4⟩, 3, 4⟩

theorem tone_conflict :
    let f := firstExtra (n := 3) (m := 2) (by decide)
    Underlay f ∧ Stress sampleText f (fun i ↦ if i = 2 then 0 else 1) ∧
    ¬ Tone sampleText f sampleTune ∧ Sustains (sampleTune 0) 1 ∧
    (sampleText (f 2)).filler = true := by
  dsimp only
  refine ⟨first_valid _ (by decide), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Phrase.Lyrics
