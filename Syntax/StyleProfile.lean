import Math.Expectation.Corpus
import Syntax.Phrase.Motive
import Math.Cognition.Ensemble

/-! # 跨作品动机与风格特征

每个样本是一首作品。统计一个动机出现于几首作品，避免单首中的反复改变跨曲频率。
-/

namespace Musiclib.Syntax.StyleProfile
open Musiclib.Core Musiclib.Syntax.Phrase Musiclib.Expectation.Corpus
open Musiclib.Cognition.Ensemble

abbrev Trait := Score → Bool

def quotes (m : Voice) : Trait := fun s ↦
  s.voices.any fun v ↦ !(occurrences m v).isEmpty

theorem quotes_iff (m : Voice) (s : Score) :
    quotes m s = true ↔ ∃ v ∈ s.voices, ∃ i < v.events.length,
      sameMotive m (window v i m.events.length) = true := by
  simp only [quotes, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨v, hv, i, (occurrence_iff m v i).mp hi⟩
  · rintro ⟨v, hv, i, hi, h⟩
    exact ⟨v, hv, List.ne_nil_of_mem ((occurrence_iff m v i).mpr ⟨hi,h⟩)⟩

def count (f : Trait) (xs : List Score) : ℕ := hits (xs.map f) true

def share (f : Trait) (xs : List Score) : Option ℚ :=
  if xs = [] then none else some (frequency (xs.map f) true)

theorem count_append (f : Trait) (xs ys : List Score) :
    count f (xs ++ ys) = count f xs + count f ys := by
  rw [count, List.map_append, hits_append]
  rfl

theorem no_crossing (m : Voice) (xs ys : List Score) :
    count (quotes m) (xs ++ ys) = 0 ↔ count (quotes m) xs = 0 ∧ count (quotes m) ys = 0 := by
  rw [count_append, Nat.add_eq_zero_iff]

theorem support_rate (f : Trait) (xs : List Score) (h : xs ≠ []) :
    share f xs = some ((count f xs : ℚ) / xs.length) := by
  simp [share, frequency, count, h]

def cost (xs : List Score) (f : Trait) (s : Score) :=
  frequency (xs.map f) (!f s)

theorem agreement (xs : List Score) (f : Trait) (a b : Score) (ha : f a = true) (hb : f b = false)
    (h : xs ≠ []) : cost xs f a + cost xs f b = 1 := by
  have eq := sum_frequency (xs.map f) (by simpa using h)
  simpa [cost, ha, hb, Fintype.sum_bool, add_comm] using eq

structure Profile where
  corpus : List Score
  nonempty : corpus ≠ []
  required : List Trait
  traits : List (Trait × Duration)

def Profile.accepts (p : Profile) (s : Score) := p.required.all fun f ↦ f s

def Profile.penalty (p : Profile) (s : Score) : ℚ :=
  (p.traits.map fun fw ↦ (fw.2 : ℚ) * cost p.corpus fw.1 s).sum

noncomputable def Profile.model (p : Profile) {α : Type} (observed : α → Score) : Model α :=
  ⟨fun i ↦ p.accepts (observed i), fun i ↦ (p.penalty (observed i) : ℝ)⟩

theorem Profile.supported {α : Type} [Fintype α] (p : Profile) (observed : α → Score)
    (t : Temperature) (h : ∃ i, (p.model observed).allowed i) (i : α) :
    0 < ((p.model observed).law t h).prob i ↔ ∀ f ∈ p.required, f (observed i) = true := by
  rw [(p.model observed).support]
  exact List.all_eq_true

namespace Example
private def dyad (a b : Letter) : Voice := ⟨[.note ⟨a,0,4⟩ 1, .note ⟨b,0,4⟩ 1]⟩
private def m := dyad .C .D
private def sample : List Score :=
  [⟨[join m m]⟩, ⟨[dyad .G .A]⟩, ⟨[dyad .E .F]⟩]

theorem three_pieces : share (quotes m) sample = some (2/3) ∧ share (quotes m) [] = none := by
  decide +kernel

theorem severed :
    let c : Voice := ⟨[.note ⟨.C,0,4⟩ 1]⟩
    let d : Voice := ⟨[.note ⟨.D,0,4⟩ 1]⟩
    quotes m ⟨[c,d]⟩ = false ∧ quotes m ⟨[join c d]⟩ = true := by decide +kernel

end Example
end Musiclib.Syntax.StyleProfile
