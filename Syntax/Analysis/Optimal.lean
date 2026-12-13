import Syntax.Analysis.Preferences
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

namespace Musiclib.Syntax.Analysis.Optimal
open GTTM

variable {A : Type}

def Feasible (xs : Finset A) (rule : A → Bool) := xs.filter fun a ↦ rule a

theorem feasible_iff (xs : Finset A) (rule : A → Bool) (a : A) :
    a ∈ Feasible xs rule ↔ a ∈ xs ∧ rule a = true := Finset.mem_filter

def Edge (s : Finset A) (r : A → A → Prop) (x y : A) := x ∈ s ∧ y ∈ s ∧ r x y

def Maximal (s : Finset A) (r : A → A → Prop) (x : A) := x ∈ s ∧ ∀ y ∈ s, ¬r x y

theorem maximal_exists {s : Finset A} (hs : s.Nonempty) (r : A → A → Prop)
    (acyclic : ∀ x, ¬ Relation.TransGen (Edge s r) x x) : ∃ x, Maximal s r x := by
  classical
  let lower := fun x ↦ s.filter fun y ↦ Relation.TransGen (Edge s r) y x
  obtain ⟨x, hx, top⟩ := s.exists_max_image (fun a ↦ (lower a).card) hs
  refine ⟨x, hx, ?_⟩
  intro y hy hxy
  have step : Edge s r x y := ⟨hx, hy, hxy⟩
  have sub : lower x ⊂ lower y := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨mem, path⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨mem, path.tail step⟩
    · intro reverse
      have hit : x ∈ lower y := Finset.mem_filter.mpr ⟨hx, .single step⟩
      exact acyclic x (Finset.mem_filter.mp (reverse hit)).2
  exact (Finset.card_lt_card sub).not_ge (top y hy)

def lex (f g : A → ℚ) (x y : A) := f x < f y ∨ (f x = f y ∧ g x < g y)

def best (s : Finset A) (f : A → ℚ) := s.filter fun x ↦ ∀ y ∈ s, f y ≤ f x

theorem best_iff {s : Finset A} {f : A → ℚ} {x : A} :
    x ∈ best s f ↔ x ∈ s ∧ ∀ y ∈ s, f y ≤ f x := Finset.mem_filter

theorem best_nonempty {s : Finset A} (h : s.Nonempty) (f : A → ℚ) : (best s f).Nonempty := by
  obtain ⟨x, hx, ge⟩ := s.exists_max_image f h
  exact ⟨x, best_iff.mpr ⟨hx, ge⟩⟩

theorem lex_iff (s : Finset A) (f g : A → ℚ) (x : A) :
    Maximal s (lex f g) x ↔ x ∈ best (best s f) g := by
  rw [best_iff, best_iff]
  constructor
  · rintro ⟨hx, maximal⟩
    have top (y : A) (hy : y ∈ s) : f y ≤ f x :=
      le_of_not_gt fun h ↦ maximal y hy (.inl h)
    refine ⟨⟨hx, top⟩, ?_⟩
    intro y hy
    obtain ⟨mem, better⟩ := best_iff.mp hy
    exact le_of_not_gt fun h ↦ maximal y mem (.inr ⟨le_antisymm (better x hx) (top y mem), h⟩)
  rintro ⟨⟨hx, top⟩, tie⟩
  refine ⟨hx, ?_⟩
  rintro y hy (better | ⟨eq, better⟩)
  · exact better.not_ge (top y hy)
  exact better.not_ge (tie y (best_iff.mpr ⟨hy, fun a ha ↦ (top a ha).trans_eq eq⟩))

theorem unchanged {s : Finset A} {f : A → ℚ} {x : A} (hx : x ∈ best s f) (g : A → ℚ) :
    best s g = best s f ↔
    (∀ y ∈ best s f, g y = g x) ∧ ∀ y ∈ s, y ∉ best s f → g y < g x := by
  constructor
  · intro eq
    rw [← eq] at hx ⊢
    obtain ⟨mem, top⟩ := best_iff.mp hx
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨hm, ge⟩ := best_iff.mp hy
      exact le_antisymm (top y hm) (ge x mem)
    intro y hy miss
    exact lt_of_not_ge fun ge ↦ miss (best_iff.mpr ⟨hy, fun z hz ↦ (top z hz).trans ge⟩)
  rintro ⟨tie, strict⟩
  have top (z : A) (hz : z ∈ s) : g z ≤ g x := by
    by_cases h : z ∈ best s f
    · exact (tie z h).le
    exact (strict z hz h).le
  ext y
  constructor
  · intro hy
    obtain ⟨mem, ge⟩ := best_iff.mp hy
    by_contra miss
    exact (strict y mem miss).not_ge (ge x (best_iff.mp hx).1)
  intro hy
  exact best_iff.mpr ⟨(best_iff.mp hy).1, fun z hz ↦ (top z hz).trans_eq (tie y hy).symm⟩

def score (f g : A → ℚ) (w : ℚ) (x : A) := f x + w * g x

private theorem between (f g : A → ℚ) {a b w : ℚ} (ha : a ≤ w) (hb : w ≤ b) {x y : A}
    (lo : score f g a x ≤ score f g a y) (hi : score f g b x ≤ score f g b y) :
    score f g w x ≤ score f g w y := by
  unfold score at *
  rcases le_total (g x) (g y) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

theorem interval {s : Finset A} (hs : s.Nonempty) (f g : A → ℚ) {a b w : ℚ}
    (ha : a ≤ w) (hb : w ≤ b) (eq : best s (score f g a) = best s (score f g b)) :
    best s (score f g w) = best s (score f g a) := by
  obtain ⟨x, hx⟩ := best_nonempty hs (score f g a)
  obtain ⟨tie, strict⟩ := (unchanged hx (score f g b)).mp eq.symm
  obtain ⟨tie', strict'⟩ := (unchanged hx (score f g a)).mp rfl
  apply (unchanged hx _).mpr
  constructor
  · intro y hy
    exact le_antisymm (between f g ha hb (tie' y hy).le (tie y hy).le)
      (between f g ha hb (tie' y hy).ge (tie y hy).ge)
  intro y hy miss
  have lo := strict' y hy miss
  have hi := strict y hy miss
  unfold score at lo hi ⊢
  rcases le_total (g y) (g x) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

namespace Example
open GTTM.Example

def prominence (e : Branch) : ℚ := importance firstRoot e.parent
def stability (e : Branch) : ℚ := e.stability

def early : Branch := ⟨opening, dominant⟩
def late : Branch := ⟨closing, dominant⟩

theorem threshold (w : ℚ) :
    (score prominence stability w early = score prominence stability w late ↔ w = 1 / 2) ∧
    (score prominence stability w early < score prominence stability w late ↔ 1 / 2 < w) := by
  have e : prominence early = 3 := by decide +kernel
  have l : prominence late = 2 := by decide +kernel
  have u : stability early = 0 := by decide +kernel
  have v : stability late = 2 := by decide +kernel
  simp only [score, e, l, u, v]
  constructor <;> constructor <;> intro h <;> linarith

theorem tie :
    best attachments.toFinset (score prominence stability (1 / 2)) = attachments.toFinset ∧
    best (best attachments.toFinset prominence) stability = {early} ∧
    best (best attachments.toFinset stability) prominence = {late} ∧
    best (Feasible attachments.toFinset (fun x ↦ x != early)) prominence = {late} := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.Optimal
