import Mathlib.Algebra.Order.Field.Rat
import Syntax.Phrase.Motive
import Syntax.Polyphony.Thematic

namespace Musiclib.Syntax.Phrase
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Polyphony

theorem proportional_iff (p q : SpelledPitch) {d e : Duration} (hd : 0 < d) (he : 0 < e)
    (s t : Subject) :
    (∃! a : Interval × Duration, 0 < a.2 ∧
      transpose a.1 (scaleTime a.2 ((p, d) :: s)) = (q, e) :: t) ↔
    shape (scaleTime (e / d) ((p, d) :: s)) = shape ((q, e) :: t) := by
  have factor (i : Interval) (f : Duration)
      (h : transpose i (scaleTime f ((p, d) :: s)) = (q, e) :: t) : f = e / d :=
    (eq_div_iff hd.ne').mpr (congrArg Prod.snd (List.cons.inj h).1)
  constructor
  · rintro ⟨⟨i, f⟩, ⟨_, h⟩, _⟩
    rw [← factor i f h, ← transpose_shape i, h]
  · intro h
    obtain ⟨i, hi, unique⟩ := (unique_transpose (s := scaleTime (e / d) ((p, d) :: s))
      (by simp [scaleTime]) _).mpr h
    refine ⟨(i, e / d), ⟨div_pos he hd, hi⟩, ?_⟩
    rintro ⟨j, f⟩ ⟨_, hj⟩
    obtain rfl := factor j f hj
    exact Prod.ext (unique j hj) rfl

private theorem next_pitch (i : Interval) (p a b : SpelledPitch) :
    Interval.between p a = Interval.between (i.applyTo p) b ↔ i.applyTo a = b := by
  rw [← transpose_interval i p a]
  exact ⟨fun h ↦ by simpa using congrArg (fun j : Interval ↦ j.applyTo (i.applyTo p)) h,
    fun h ↦ by rw [h]⟩

private theorem adjacent_transfer (i : Interval) (p : SpelledPitch) (xs ys : List SpelledPitch) :
    List.zipWith Interval.between (p :: xs) xs =
      List.zipWith Interval.between (i.applyTo p :: ys) ys ↔ xs.map i.applyTo = ys := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, next_pitch]
      exact and_congr_right fun h ↦ by rw [← h]; exact ih a ys

theorem adjacent_iff_relative (p q : SpelledPitch) (xs ys : List SpelledPitch) :
    List.zipWith Interval.between (p :: xs) xs = List.zipWith Interval.between (q :: ys) ys ↔
      xs.map (Interval.between p) = ys.map (Interval.between q) := by
  suffices aux : ∀ i : Interval,
      List.zipWith Interval.between (p :: xs) xs =
        List.zipWith Interval.between (i.applyTo p :: ys) ys ↔
      xs.map (Interval.between p) = ys.map (Interval.between (i.applyTo p)) by
    simpa only [Interval.applyTo_between] using aux (Interval.between p q)
  intro i
  rw [adjacent_transfer]
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp only [List.map_cons, List.cons.injEq, next_pitch, ih ys]

theorem short_intervals (v : Voice) (h : (pitches v).length ≤ 1) : intervals v = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [intervals, List.length_zipWith, List.length_tail]
  omega

def runs : List Event → List Subject
  | [] => [[]]
  | .rest _ :: es => [] :: runs es
  | .note p d :: es => (runs es).modifyHead ((p, d) :: ·)

theorem runs_rest (s : Subject) (d : Duration) (es : List Event) :
    runs ((realize s).events ++ .rest d :: es) = s :: runs es := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change runs (.note x.1 x.2 :: ((realize s).events ++ .rest d :: es)) = _
    rw [runs, ih]
    rfl

theorem proportion_examples :
    let c : SpelledPitch := ⟨.C, 0, 4⟩
    let d : SpelledPitch := ⟨.D, 0, 4⟩
    let e : SpelledPitch := ⟨.E, 0, 4⟩
    let a := realize [(c, 1), (d, 1)]
    let b := realize [(c, 1), (e, 1)]
    contour a = contour b ∧ intervals a ≠ intervals b ∧
    contour (realize [(c, 1), (c, 1)]) = [0] ∧
    runs [.note c 1, .rest 1, .note d 1] = [[(c, 1)], [(d, 1)]] ∧
    shape (scaleTime 2 [(c, 1), (d, 2)]) = shape [(d, 2), (e, 4)] ∧
    shape (scaleTime 2 [(c, 1), (d, 2)]) ≠ shape [(d, 2), (e, 3)] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Phrase
