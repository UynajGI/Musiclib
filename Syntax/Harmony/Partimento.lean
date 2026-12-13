import Syntax.Harmony.FiguredBass

namespace Musiclib.Syntax.Harmony.Partimento
open Musiclib.Core

inductive Direction where
  | ascending | descending
  deriving DecidableEq, Repr

def octaveFigures (dir : Direction) (d : Degree) : List Figure :=
  match d.val, dir with
  | 0, _ | 4, _ => [third,fifth]
  | 1, _ => [third,fourth,sixth]
  | 2, _ => [third,sixth]
  | 3, .ascending | 6, .ascending => [third,fifth,sixth]
  | 3, .descending => [second,fourth,sixth]
  | 5, .descending => [third,fourth,⟨5,1⟩]
  | _, _ => [third,sixth]

def octaveDegree (dir : Direction) (i : Fin 8) : Degree :=
  let n := if dir = .ascending then i.val else 7 - i.val
  ⟨n % 7, Nat.mod_lt _ (by decide)⟩

theorem only_three_changes : ∀ d : Degree,
    octaveFigures .ascending d ≠ octaveFigures .descending d ↔ d = 3 ∨ d = 5 ∨ d = 6 := by
  decide +kernel

theorem mirror : ∀ i : Fin 8,
    octaveDegree .ascending i = octaveDegree .descending ⟨7 - i.val, by omega⟩ := by decide +kernel

def octavePlan (tonic : SpelledPitch) (dir : Direction) (unit : Duration) :
    List (Duration × BassLine) :=
  (List.finRange 8).map fun i ↦
    let d := octaveDegree dir i
    (unit, ⟨⟨tonic,.major⟩,d,0,octaveFigures dir d⟩)

def walks (dir : Direction) (v w : Voicing) : Bool :=
  let i := Interval.between v.bass w.bass
  let sign : ℤ := if dir = .ascending then 1 else -1
  decide (i.diatonic = sign ∧ (i.chromatic = sign ∨ i.chromatic = 2 * sign))

def octaveScore (r : Practice) (s : Score) (tonic : SpelledPitch) (dir : Direction)
    (unit : Duration) : Bool :=
  (readScore s (octavePlan tonic dir unit)).any fun xs ↦
    figuredReading r xs && adjacent (fun x y ↦ walks dir x.notes y.notes) xs

def descendingSixth (k : Key) : BassLine := ⟨k,5,0,octaveFigures .descending 5⟩

theorem descending_sixth_has_raised_sixth {k : Key} {v : Voicing}
    (h : satisfiesFigures (descendingSixth k) v = true) :
    ∃ p ∈ v.upper, spelling ((descendingSixth k).above ⟨5,1⟩) = spelling p := by
  exact every_figure_sounds h (f := ⟨5,1⟩) (by simp [descendingSixth, octaveFigures])

def rule (k : Key) (d : Degree) (dir : Direction) : BassLine :=
  ⟨k, d, 0, octaveFigures dir d⟩

private theorem same_letters {p q : SpelledPitch} (h : spelling p = spelling q) :
    p.diatonic % 7 = q.diatonic % 7 := by
  have e : p.letter = q.letter := congrArg Prod.fst h
  unfold SpelledPitch.diatonic
  rw [e]
  omega

private theorem included {k : Key} {d : Degree} {v : Voicing} {a b : Direction}
    (ha : satisfiesFigures (rule k d a) v = true) (hb : satisfiesFigures (rule k d b) v = true) :
    ∀ f ∈ octaveFigures a d, f.steps ∈ (0 :: (octaveFigures b d).map Figure.steps) := by
  intro f hf
  obtain ⟨p, hp, he⟩ := every_figure_sounds ha (f := f) hf
  have first := written_distance (rule k d a) f
  have e : (rule k d a).bass = (rule k d b).bass := rfl
  rw [e] at first
  have hd := same_letters he
  simp only [satisfiesFigures, Bool.and_eq_true] at hb
  have allowed := List.all_eq_true.mp hb.2 p hp
  simp only [Bool.or_eq_true, List.any_eq_true, sameSpelling, decide_eq_true_eq] at allowed
  rcases allowed with h | ⟨g, hg, h⟩
  · have := same_letters h
    exact List.mem_cons.mpr (Or.inl (Fin.ext (by change _ = 0; omega)))
  · have := same_letters h
    have second := written_distance (rule k d b) g
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨g, hg, Fin.ext (by omega)⟩))

theorem intersection_iff (k : Key) (d : Degree) (v : Voicing)
    (h : satisfiesFigures (rule k d .ascending) v = true ∨
      satisfiesFigures (rule k d .descending) v = true) :
    (satisfiesFigures (rule k d .ascending) v = true ∧
      satisfiesFigures (rule k d .descending) v = true) ↔ d ≠ 3 ∧ d ≠ 5 ∧ d ≠ 6 := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact absurd (included ha hb fifth (by decide)) (by decide)
    · rintro rfl
      exact absurd (included hb ha fourth (by decide)) (by decide)
    · rintro rfl
      exact absurd (included ha hb fifth (by decide)) (by decide)
  · rintro ⟨h3, h5, h6⟩
    have e : octaveFigures .ascending d = octaveFigures .descending d := by
      by_contra ne
      exact ((only_three_changes d).mp ne).elim h3 (fun t ↦ t.elim h5 h6)
    unfold rule at h ⊢
    rw [e] at h ⊢
    exact (and_self _).mpr ((or_self _).mp h)

theorem table_realizable (k : Key) (d : Degree) (dir : Direction) :
    ∃ v : Voicing, satisfiesFigures (rule k d dir) v = true := by
  let x := rule k d dir
  have len : x.intervals.length = 2 ∨ x.intervals.length = 3 := by
    change (octaveFigures dir d).length = 2 ∨ (octaveFigures dir d).length = 3
    cases dir <;> revert d <;> decide +kernel
  change ∃ v, satisfiesFigures x v = true
  match h : x.intervals with
  | [a, b] =>
    refine ⟨⟨x.above b, x.above a, x.above a, x.bass⟩, ?_⟩
    simp [satisfiesFigures, Voicing.upper, sameSpelling, h]
  | [a, b, c] =>
    refine ⟨⟨x.above c, x.above b, x.above a, x.bass⟩, ?_⟩
    simp [satisfiesFigures, Voicing.upper, sameSpelling, h]
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [h] at len <;> omega

theorem common_iff (k : Key) (d : Degree) :
    (∃ v, satisfiesFigures (rule k d .ascending) v = true ∧
      satisfiesFigures (rule k d .descending) v = true) ↔ d ≠ 3 ∧ d ≠ 5 ∧ d ≠ 6 := by
  constructor
  · rintro ⟨v, h⟩
    exact (intersection_iff k d v (.inl h.1)).mp h
  · intro h
    obtain ⟨v, hv⟩ := table_realizable k d .ascending
    exact ⟨v, (intersection_iff k d v (.inl hv)).mpr h⟩

namespace Examples

private def line (ps : List SpelledPitch) : Voice := ⟨ps.map fun p ↦ .note p 1⟩

def ascending : Score := ⟨[
  line [⟨.E,0,5⟩,⟨.F,0,5⟩,⟨.E,0,5⟩,⟨.D,0,5⟩,⟨.D,0,5⟩,⟨.F,0,5⟩,⟨.F,0,5⟩,⟨.E,0,5⟩],
  line [⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.A,0,4⟩,⟨.G,0,4⟩,⟨.F,0,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩],
  line [⟨.C,0,4⟩,⟨.B,0,3⟩,⟨.C,0,4⟩,⟨.C,0,4⟩,⟨.B,0,3⟩,⟨.C,0,4⟩,⟨.D,0,4⟩,⟨.E,0,4⟩],
  line [⟨.C,0,3⟩,⟨.D,0,3⟩,⟨.E,0,3⟩,⟨.F,0,3⟩,⟨.G,0,3⟩,⟨.A,0,3⟩,⟨.B,0,3⟩,⟨.C,0,4⟩]]⟩

def descending (alter : ℤ) : Score := ⟨[
  line [⟨.C,0,5⟩,⟨.D,0,5⟩,⟨.C,0,5⟩,⟨.B,0,4⟩,⟨.B,0,4⟩,⟨.C,0,5⟩,⟨.B,0,4⟩,⟨.C,0,5⟩],
  line [⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.F,alter,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩,⟨.G,0,4⟩],
  line [⟨.E,0,4⟩,⟨.D,0,4⟩,⟨.D,0,4⟩,⟨.D,0,4⟩,⟨.D,0,4⟩,⟨.E,0,4⟩,⟨.F,0,4⟩,⟨.E,0,4⟩],
  line [⟨.C,0,4⟩,⟨.B,0,3⟩,⟨.A,0,3⟩,⟨.G,0,3⟩,⟨.F,0,3⟩,⟨.E,0,3⟩,⟨.D,0,3⟩,⟨.C,0,3⟩]]⟩

set_option maxHeartbeats 1200000 in
theorem ascending_octave : octaveScore chorale ascending ⟨.C,0,3⟩ .ascending 1 = true := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem descending_octave : octaveScore chorale (descending 1) ⟨.C,0,3⟩ .descending 1 = true := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem rejects_missing_sharp :
    octaveScore chorale (descending 0) ⟨.C,0,3⟩ .descending 1 = false := by
  decide +kernel

end Examples
end Musiclib.Syntax.Harmony.Partimento
