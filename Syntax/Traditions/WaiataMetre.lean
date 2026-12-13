import Syntax.Traditions.Singing

namespace Musiclib.Syntax.Traditions.WaiataMetre
open Singing.Waiata

inductive Vowel where
  | short
  | long
  deriving DecidableEq

open Vowel

def weight : Vowel → ℕ
  | short => 1
  | long => 2

def units (xs : List Vowel) := (xs.map weight).sum

abbrev HalfLine (xs : List Vowel) := units xs = 8

theorem counts (xs : List Vowel) :
    units xs = xs.count short + 2 * xs.count long ∧
    xs.length = xs.count short + xs.count long := by
  induction xs with
  | nil => simp [units]
  | cons x xs ih =>
    cases x <;> simp [units, weight] at ih ⊢ <;> omega

theorem profiles (xs : List Vowel) :
    HalfLine xs ↔ (xs.count short, xs.count long) ∈
      ([(8, 0), (6, 1), (4, 2), (2, 3), (0, 4)] : List (ℕ × ℕ)) := by
  simp only [HalfLine, (counts xs).1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · intro h
    omega
  · rintro (h | h | h | h | h) <;> omega

variable {x y : List Vowel}

theorem bounds (hx : HalfLine x) :
    4 ≤ x.length ∧ x.length ≤ 8 ∧ x.count long ≤ 4 ∧ x.length + x.count long = 8 := by
  have h := counts x
  unfold HalfLine at hx
  omega

def patterns : ℕ → List (List Vowel)
  | 0 => [[]]
  | 1 => [[short]]
  | n + 2 => (patterns (n + 1)).map (short :: ·) ++ (patterns n).map (long :: ·)

private theorem zero_units (xs : List Vowel) : units xs = 0 ↔ xs = [] := by
  have h := counts xs
  rw [← List.length_eq_zero_iff]
  omega

private theorem cons_units (v : Vowel) (vs : List Vowel) :
    units (v :: vs) = weight v + units vs := rfl

theorem mem_patterns (xs : List Vowel) (n : ℕ) : xs ∈ patterns n ↔ units xs = n := by
  induction xs generalizing n with
  | nil =>
    match n with
    | 0 | 1 | _ + 2 => simp [patterns, units]
  | cons v vs ih =>
    match n with
    | 0 => simp [patterns, zero_units]
    | 1 =>
      cases v <;> simp [patterns, cons_units, weight, zero_units]
      omega
    | n + 2 => cases v <;> simp [patterns, ih, cons_units, weight] <;> omega

theorem enumeration : (patterns 8).Nodup ∧ (patterns 8).length = 34 ∧
    ([4, 5, 6, 7, 8] : List ℕ).map
      (fun k ↦ ((patterns 8).filter fun vs ↦ vs.length == k).length) =
        [1, 10, 15, 7, 1] := by decide +kernel

private theorem nonempty (hx : HalfLine x) : x ≠ [] := by
  rintro rfl
  exact absurd hx (by decide +kernel)

theorem fits (hx : HalfLine x) (notes : List ℤ) : Fits x notes ↔ x.length ≤ notes.length := by
  rw [fits_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun e ↦ (nonempty hx e).elim⟩⟩

theorem note_count (hx : HalfLine x) (n : ℕ) :
    (∃ notes, Fits x notes ∧ notes.length = n) ↔ 8 ≤ n + x.count long := by
  have h := bounds hx
  constructor
  · rintro ⟨notes, hf, rfl⟩
    have := (fits hx notes).mp hf
    omega
  · intro hn
    refine ⟨List.replicate n 0, (fits hx _).mpr ?_, List.length_replicate⟩
    rw [List.length_replicate]
    omega

theorem unbounded (hx : HalfLine x) (n : ℕ) :
    ∃ a b, Fits x a ∧ Fits x b ∧ n < a.length ∧ a.length < b.length := by
  obtain ⟨a, ha, ea⟩ := (note_count hx (n + 8)).mpr (by omega)
  obtain ⟨b, hb, eb⟩ := (note_count hx (n + 9)).mpr (by omega)
  exact ⟨a, b, ha, hb, by omega, by omega⟩

abbrev Setting := List (Singing.Waiata.Group Vowel)

abbrev Pairing (x y : List Vowel) (s t : ℤ) (notes : List ℤ) (a b : Setting) :=
  words a = x ∧ words b = y ∧ melody a = notes ∧ Same s t a b

theorem common (hx : HalfLine x) (hy : HalfLine y) (s t : ℤ) (notes : List ℤ) :
    (∃ a b, Pairing x y s t notes a b) ↔ max x.length y.length ≤ notes.length := by
  rw [max_le_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hm, hs⟩
    have h := ((stanza s t a y).mp ⟨b, hb, hs⟩).1
    exact ⟨(fits hx _).mp ⟨a, ha, hm⟩, hm ▸ h⟩
  · rintro ⟨h, k⟩
    obtain ⟨a, ha, hm⟩ := (fits hx notes).mpr h
    obtain ⟨b, hb, hs⟩ := (stanza s t a y).mpr ⟨hm.symm ▸ k, fun e ↦ (nonempty hy e).elim⟩
    exact ⟨a, b, ha, hb, hm, hs⟩

private theorem singles (a : Setting)
    (h : (words a).length = (melody a).length) :
    lengths a = List.replicate (words a).length 1 := by
  induction a with
  | nil => rfl
  | cons u us ih =>
    have hle := (capacity us).1
    change (words us).length + 1 = (u.onset :: (u.tail ++ melody us)).length at h
    rw [List.length_cons, List.length_append] at h
    change (u.tail.length + 1) :: lengths us = List.replicate ((words us).length + 1) 1
    rw [List.replicate_succ, ih (by omega), show u.tail.length = 0 by omega]

private theorem split_first (hx : HalfLine x) (hy : HalfLine y) (s t : ℤ) (notes : List ℤ)
    (he : x.length = y.length) (hn : x.length < notes.length) :
    ∃ a b, Pairing x y s t notes a b ∧ lengths a ≠ lengths b := by
  have h₁ := (bounds hx).1
  have h₂ := (bounds hy).1
  obtain _ | ⟨u, us⟩ := x
  · simp at h₁
  obtain _ | ⟨v, vs⟩ := y
  · simp at h₂
  obtain _ | ⟨p, _ | ⟨q, ns⟩⟩ := notes
  · simp at hn
  · simp at hn
  simp only [List.length_cons] at h₁ h₂ he hn
  obtain ⟨a, ha, ma⟩ := (fits_iff us (q :: ns)).mpr
    ⟨by simp only [List.length_cons]; omega, fun e ↦ by simp [e] at h₁⟩
  obtain ⟨b, hb, mb⟩ := (fits_iff vs (ns.map (· + (t - s)))).mpr
    ⟨by rw [List.length_map]; omega, fun e ↦ by simp [e] at h₂⟩
  refine ⟨⟨u, p, []⟩ :: a, ⟨v, p + (t - s), [q + (t - s)]⟩ :: b,
    ⟨congrArg (List.cons u) ha, congrArg (List.cons v) hb, congrArg (List.cons p) ma, ?_⟩, ?_⟩
  · rw [same_iff]
    change _ :: _ :: melody b = (p :: melody a).map _
    rw [ma, mb]
    rfl
  · simp [lengths]

theorem different_cuts (hx : HalfLine x) (hy : HalfLine y) (s t : ℤ) (notes : List ℤ) :
    (∃ a b, Pairing x y s t notes a b ∧ lengths a ≠ lengths b) ↔
    max x.length y.length ≤ notes.length ∧ (x.length ≠ y.length ∨ x.length < notes.length) := by
  constructor
  · rintro ⟨a, b, hp, hd⟩
    have hm := (common hx hy s t notes).mp ⟨a, b, hp⟩
    refine ⟨hm, ?_⟩
    by_cases he : x.length = y.length
    case neg => exact Or.inl he
    right
    apply lt_of_le_of_ne (le_trans (le_max_left _ _) hm)
    intro eq
    obtain ⟨ha, hb, ma, hs⟩ := hp
    have mb := (same_iff _ _ _ _).mp hs
    apply hd
    rw [singles a (by rw [ha, ma, eq]), singles b (by rw [hb, mb, List.length_map, ma, ← he, eq])]
    rw [ha, hb, he]
  · rintro ⟨hm, hd⟩
    by_cases he : x.length = y.length
    · exact split_first hx hy s t notes he (hd.resolve_left (not_not.mpr he))
    obtain ⟨a, b, hp⟩ := (common hx hy s t notes).mpr hm
    refine ⟨a, b, hp, fun e ↦ he ?_⟩
    rw [← hp.1, ← hp.2.1]
    simpa only [words, lengths, List.length_map] using congrArg List.length e

theorem synthetic :
    let x := [long, long, long, long]
    let a : Setting :=
      [⟨long, 5, []⟩, ⟨long, 6, [5]⟩, ⟨long, 4, []⟩, ⟨long, 5, []⟩]
    let b : Setting :=
      [⟨long, 8, [9]⟩, ⟨long, 8, []⟩, ⟨long, 7, []⟩, ⟨long, 8, []⟩]
    HalfLine x ∧ Pairing x x 5 8 [5, 6, 5, 4, 5] a b ∧
      lengths a = [1, 2, 1, 1] ∧ lengths b = [2, 1, 1, 1] := by decide +kernel

end Musiclib.Syntax.Traditions.WaiataMetre
