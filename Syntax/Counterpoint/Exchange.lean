import Syntax.Counterpoint.Fugue
import Syntax.Polyphony.Free

namespace Musiclib.Syntax.Fugue.Exchange
open Musiclib.Core

inductive Move where
  | swapAt (k : ℤ)
  | shift (n : ℤ)

def Move.act : Move → Column → Column
  | .swapAt k, x => ⟨x.high, x.low.raise k, x.weak⟩
  | .shift n, x => ⟨x.low.raise n, x.high.raise n, x.weak⟩

theorem standard (k : Inversion) (x : Column) : (Move.swapAt k.size).act x = swap k x := rfl

theorem complementary (k : ℤ) (x : Column) : span ((Move.swapAt k).act x) = k - span x := by
  simp only [span, Move.act, Motion.raise]
  omega

theorem crosses (k : ℤ) (x : Column) :
    ((Move.swapAt k).act x).high.now < ((Move.swapAt k).act x).low.now ↔ k < span x := by
  simp only [span, Move.act, Motion.raise]
  omega

theorem twice (k l : ℤ) (x : Column) :
    span ((Move.swapAt l).act ((Move.swapAt k).act x)) = span x + l - k := by
  rw [complementary, complementary]
  omega

theorem Move.treated (m : Move) (x : Column) : Treated (m.act x) ↔ Treated x := by
  cases m <;> simp only [Treated, Stationary, Passing, act, Motion.raise, add_left_inj,
    add_sub_add_right_eq_sub]
  exact and_congr_right fun _ ↦ or_comm

theorem Move.direction (m : Move) (x y : Column) :
    sameDirection (m.act x) (m.act y) ↔ sameDirection x y := by
  cases m <;> simp only [sameDirection, act, Motion.raise, add_sub_add_right_eq_sub]
  rw [mul_comm]

def perform : List Move → Column → Column
  | [], x => x
  | m :: ms, x => perform ms (m.act x)

def distance : List Move → ℤ → ℤ
  | [], d => d
  | .swapAt k :: ms, d => distance ms (k - d)
  | .shift _ :: ms, d => distance ms d

theorem span_perform (ms : List Move) (x : Column) :
    span (perform ms x) = distance ms (span x) := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    rw [perform, ih]
    cases m with
    | swapAt k => rw [complementary, distance]
    | shift n => simp [Move.act, span, Motion.raise, distance]

theorem treated_perform (ms : List Move) (x : Column) : Treated (perform ms x) ↔ Treated x := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => rw [perform, ih, Move.treated]

theorem direction_perform (ms : List Move) (x y : Column) :
    sameDirection (perform ms x) (perform ms y) ↔ sameDirection x y := by
  induction ms generalizing x y with
  | nil => rfl
  | cons m ms ih => rw [perform, perform, ih, Move.direction]

theorem parallel_perform (ms : List Move) (x y : Column) :
    parallel (perform ms x) (perform ms y) ↔ sameDirection x y ∧
      distance ms (span x) % 12 ∈ [0, 7] ∧
      distance ms (span x) % 12 = distance ms (span y) % 12 := by
  rw [parallel, direction_perform, span_perform, span_perform]

def adjacent : List Column → List (Column × Column)
  | x :: y :: xs => (x, y) :: adjacent (y :: xs)
  | _ => []

theorem adjacent_map (f : Column → Column) (xs : List Column) :
    adjacent (xs.map f) = (adjacent xs).map (fun z ↦ (f z.1, f z.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (f x, f y) :: adjacent ((y :: ys).map f) =
        (f x, f y) :: (adjacent (y :: ys)).map _
      rw [ih]

abbrev Fits (lo hi : ℤ) (xs : List Column) :=
  (∀ x ∈ xs, lo ≤ x.low.now ∧ x.high.now ≤ hi ∧ 0 ≤ span x ∧
    (span x % 12 ∈ [1, 2, 5, 6, 10, 11] → Treated x)) ∧
  ∀ z ∈ adjacent xs, ¬ parallel z.1 z.2

abbrev Test (lo hi : ℤ) (ms : List Move) (xs : List Column) :=
  (∀ x ∈ xs, lo ≤ (perform ms x).low.now ∧ (perform ms x).high.now ≤ hi ∧
    0 ≤ distance ms (span x) ∧ (distance ms (span x) % 12 ∈ [1, 2, 5, 6, 10, 11] → Treated x)) ∧
  ∀ z ∈ adjacent xs, sameDirection z.1 z.2 → distance ms (span z.1) % 12 ∈ [0, 7] →
    distance ms (span z.1) % 12 ≠ distance ms (span z.2) % 12

private theorem allMapped {A B : Type} (f : A → B) (p : B → Prop) (xs : List A) :
    (∀ y ∈ xs.map f, p y) ↔ ∀ x ∈ xs, p (f x) := by
  refine ⟨fun h x hx ↦ h _ (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  intro h y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact h x hx

theorem fits_iff (lo hi : ℤ) (ms : List Move) (xs : List Column) :
    Fits lo hi (xs.map (perform ms)) ↔ Test lo hi ms xs := by
  simp only [Fits, Test, adjacent_map, allMapped, span_perform, treated_perform,
    direction_perform, not_and, ne_eq]

def AllStages (lo hi : ℤ) : List Move → List Column → Prop
  | [], xs => Fits lo hi xs
  | m :: ms, xs => Fits lo hi xs ∧ AllStages lo hi ms (xs.map m.act)

theorem all_stages_iff (lo hi : ℤ) (ms : List Move) (xs : List Column) :
    AllStages lo hi ms xs ↔ ∀ pre post, pre ++ post = ms → Test lo hi pre xs := by
  have empty : perform [] = id := by funext x; rfl
  have step (a : Move) (pre : List Move) : perform (a :: pre) = perform pre ∘ a.act := by
    funext x
    rfl
  simp only [← fits_iff]
  induction ms generalizing xs with
  | nil =>
    rw [AllStages]
    constructor
    · rintro h (_ | ⟨a, pre⟩) post eq
      · simpa [empty] using h
      · cases eq
    · intro h
      simpa [empty] using h [] [] rfl
  | cons m ms ih =>
    rw [AllStages]
    constructor
    · rintro ⟨first, rest⟩ (_ | ⟨a, pre⟩) post eq
      · simpa [empty] using first
      rw [List.cons_append] at eq
      have tail := (List.cons.inj eq).2
      have head : a = m := (List.cons.inj eq).1
      subst a
      simpa only [List.map_map, step] using (ih (xs.map m.act)).mp rest pre post tail
    intro h
    refine ⟨?_, (ih (xs.map m.act)).mpr fun pre post tail ↦ ?_⟩
    · simpa [empty] using h [] (m :: ms) rfl
    · simpa only [List.map_map, step] using h (m :: pre) post (by simp [tail])

def held (a b : SpelledPitch) : Column :=
  ⟨⟨a.chromatic, a.chromatic, a.chromatic⟩, ⟨b.chromatic, b.chromatic, b.chromatic⟩, false⟩

theorem fits_singleton (lo hi : ℤ) (x : Column) : Fits lo hi [x] ↔
    lo ≤ x.low.now ∧ x.high.now ≤ hi ∧ 0 ≤ span x ∧
    (span x % 12 ∈ [1, 2, 5, 6, 10, 11] → Treated x) := by simp [Fits, adjacent]

theorem fits_consonant {lo hi : ℤ} {x : Column} (low : lo ≤ x.low.now)
    (high : x.high.now ≤ hi) (order : 0 ≤ span x) (h : span x % 12 ∉ [1, 2, 5, 6, 10, 11]) :
    Fits lo hi [x] :=
  (fits_singleton _ _ _).mpr ⟨low, high, order, fun mem ↦ (h mem).elim⟩

theorem three_octaves :
    let a : SpelledPitch := ⟨.C, 0, 4⟩
    let b : SpelledPitch := ⟨.C, 0, 5⟩
    let c : SpelledPitch := ⟨.C, 0, 6⟩
    Fits 60 84 [held a b] ∧ Fits 60 84 [held a c] ∧ Fits 60 84 [held b c] ∧
    (Polyphony.Chord.mk a b c).triad = false := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide +kernel⟩ <;> apply fits_consonant <;> decide +kernel

theorem intermediate_crossing :
    let x := held ⟨.C, 0, 4⟩ ⟨.C, 0, 6⟩
    let ms := [Move.swapAt 12, Move.swapAt 12]
    Fits 60 96 [x] ∧ Fits 60 96 [perform ms x] ∧ ¬ AllStages 60 96 ms [x] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply fits_consonant <;> decide +kernel
  · apply fits_consonant <;> decide +kernel
  intro h
  simp only [AllStages, List.map_cons, List.map_nil, fits_singleton] at h
  have mid : (0 : ℤ) ≤ -12 := h.2.1.2.2.1
  omega

end Musiclib.Syntax.Fugue.Exchange
