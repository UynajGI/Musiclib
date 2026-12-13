import Syntax.Harmony.FiguredBass
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

namespace Musiclib.Syntax.Harmony.Figured
open Musiclib.Core

theorem altered_interval (x : BassLine) (f : Figure) :
    (x.above f).diatonic - x.bass.diatonic = f.steps.val ∧
    (x.above f).chromatic - x.bass.chromatic =
      (scalePitch x.key (x.degree.val + f.steps.val)).chromatic -
      (scalePitch x.key x.degree.val).chromatic + f.alteration - x.alteration := by
  refine ⟨written_distance x f, ?_⟩
  simp only [BassLine.above, BassLine.bass, offset, Interval.applyTo,
    SpelledPitch.chromatic_ofCoordinates]
  omega

abbrev Covered (x : BassLine) (optionalFigures : List Figure) (b : SpelledPitch)
    (us : List SpelledPitch) :=
  spelling x.bass = spelling b ∧ x.intervals ≠ [] ∧
  (∀ f ∈ x.intervals, f ∈ optionalFigures ∨ ∃ p ∈ us, spelling (x.above f) = spelling p) ∧
  ∀ p ∈ us, spelling p = spelling x.bass ∨ ∃ f ∈ x.intervals, spelling p = spelling (x.above f)

theorem existing_iff (x : BassLine) (v : Voicing) :
    satisfiesFigures x v = true ↔ Covered x [] v.bass v.upper := by
  simp [satisfiesFigures, Covered, sameSpelling, and_assoc]

structure Quota where
  pitch : SpelledPitch
  low : ℕ
  high : ℕ
  deriving DecidableEq

structure Layout (n : ℕ) where
  line : BassLine
  bass : SpelledPitch
  choices : Fin n → Finset SpelledPitch
  optionalFigures : List Figure
  quotas : List Quota

abbrev Upper (n : ℕ) := Fin n → SpelledPitch

variable {m n : ℕ}

def copies (b : SpelledPitch) (u : Upper n) (q : Quota) :=
  ((b :: List.ofFn u).filter (sameSpelling q.pitch)).length

abbrev Realizes (l : Layout n) (u : Upper n) :=
  (∀ i, u i ∈ l.choices i) ∧ Covered l.line l.optionalFigures l.bass (List.ofFn u) ∧
  (∀ i, l.bass.chromatic ≤ (u i).chromatic) ∧
  (∀ i j, i ≤ j → (u i).chromatic ≤ (u j).chromatic) ∧
  ∀ q ∈ l.quotas, q.low ≤ copies l.bass u q ∧ copies l.bass u q ≤ q.high

def check (l : Layout n) (u : Upper n) : Bool :=
  let x := l.line
  let us := List.ofFn u
  sameSpelling x.bass l.bass && !x.intervals.isEmpty &&
  x.intervals.all (fun f ↦ decide (f ∈ l.optionalFigures) || us.any (sameSpelling (x.above f))) &&
  us.all (fun p ↦ sameSpelling p x.bass || x.intervals.any (fun f ↦ sameSpelling p (x.above f))) &&
  decide (∀ i, l.bass.chromatic ≤ (u i).chromatic) &&
  decide (∀ i j, i ≤ j → (u i).chromatic ≤ (u j).chromatic) &&
  l.quotas.all fun q ↦ decide (q.low ≤ copies l.bass u q ∧ copies l.bass u q ≤ q.high)

def columns (l : Layout n) : Finset (Upper n) :=
  (Fintype.piFinset l.choices).filter (fun u ↦ check l u = true)

theorem mem_columns (l : Layout n) (u : Upper n) : u ∈ columns l ↔ Realizes l u := by
  simp [columns, Realizes, Covered, check, Fintype.mem_piFinset, sameSpelling, and_assoc]

def settings (ls : Fin m → Layout n) (cross : (Fin m → Upper n) → Bool) :
    Finset (Fin m → Upper n) :=
  (Fintype.piFinset (fun j ↦ columns (ls j))).filter fun v ↦ cross v = true

theorem mem_settings (ls : Fin m → Layout n) (cross : (Fin m → Upper n) → Bool)
    (v : Fin m → Upper n) : v ∈ settings ls cross ↔ (∀ i, Realizes (ls i) (v i)) ∧ cross v = true :=
  by simp only [settings, Finset.mem_filter, Fintype.mem_piFinset, mem_columns]

def prepared (k : Key) (ls : Fin 3 → Layout n) (v : Fin 3 → Upper n) : Bool :=
  (ls 1).bass == (ls 2).bass && sameSpelling (scalePitch k 4) (ls 1).bass &&
  decide (∃ i, preparedFourth k (v 0 i) (v 1 i) (v 2 i) = true)

theorem prepared_iff (k : Key) (ls : Fin 3 → Layout n) (v : Fin 3 → Upper n) :
    v ∈ settings ls (prepared k ls) ↔ (∀ i, Realizes (ls i) (v i)) ∧
    (ls 1).bass = (ls 2).bass ∧ spelling (scalePitch k 4) = spelling (ls 1).bass ∧
    ∃ i, v 0 i = v 1 i ∧ spelling k.tonic = spelling (v 1 i) ∧
      spelling (offset k.tonic 6 11) = spelling (v 2 i) ∧
      (Motion.mk (v 1 i) (v 2 i)).stepDown = true :=
  by simp [mem_settings, prepared, preparedFourth, sameSpelling, and_assoc]

def sustained (score : Score) (part : Fin n → Fin 4) (start stop : Duration)
    (k : Key) (ls : Fin 3 → Layout n) (v : Fin 3 → Upper n) : Bool :=
  (ls 1).bass == (ls 2).bass && sameSpelling (scalePitch k 4) (ls 1).bass &&
  decide (∃ i, preparedFourth k (v 0 i) (v 1 i) (v 2 i) = true ∧
    heldAcross score (part i) start stop (v 0 i) = true)

theorem sustained_iff (score : Score) (part : Fin n → Fin 4) (start stop : Duration)
    (k : Key) (ls : Fin 3 → Layout n) (v : Fin 3 → Upper n) :
    v ∈ settings ls (sustained score part start stop k ls) ↔
    (∀ i, Realizes (ls i) (v i)) ∧ (ls 1).bass = (ls 2).bass ∧
    spelling (scalePitch k 4) = spelling (ls 1).bass ∧
    ∃ i, preparedFourth k (v 0 i) (v 1 i) (v 2 i) = true ∧
      sound? start stop (Schenker.SATB.line score (part i)) = some (v 0 i) := by
  simp [mem_settings, sustained, sameSpelling, heldAcross, and_assoc]

theorem held_resolution {s : Score} {k : Key} {a b c : Moment BassLine}
    (h : heldFourth s k a b c = true) :
    ∃ i : Fin 4, ∃ p q r, preparedFourth k p q r = true ∧
      ∃ e ∈ Schenker.SATB.line s i, e.start ≤ a.start ∧ b.stop ≤ e.stop ∧ e.pitch = some p := by
  simp only [heldFourth, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at h
  rcases h with ⟨ok, sound⟩ | ⟨ok, sound⟩ | ⟨ok, sound⟩
  · exact ⟨0, _, _, _, ok, held_event sound⟩
  · exact ⟨1, _, _, _, ok, held_event sound⟩
  · exact ⟨2, _, _, _, ok, held_event sound⟩

namespace Example
open Musiclib.Syntax.Harmony.Examples

def singleChoice (root : Degree) (f : Figure) (p : SpelledPitch) : Layout 1 :=
  let x : BassLine := ⟨cMajor, root, 0, [f]⟩
  ⟨x, x.bass, fun _ ↦ {p}, [], []⟩

def request : Fin 3 → Layout 1 :=
  ![singleChoice 0 third ⟨.E, 0, 4⟩, singleChoice 4 fourth ⟨.C, 0, 5⟩,
    singleChoice 4 third ⟨.B, 0, 4⟩]

def candidate : Fin 3 → Upper 1 :=
  ![fun _ ↦ ⟨.E, 0, 4⟩, fun _ ↦ ⟨.C, 0, 5⟩, fun _ ↦ ⟨.B, 0, 4⟩]

theorem impossible_preparation : (∀ i, (columns (request i)).Nonempty) ∧
    settings request (prepared cMajor request) = ∅ := by
  constructor
  · intro i
    refine ⟨candidate i, (mem_columns _ _).mpr ?_⟩
    exact (by decide +kernel : ∀ j, Realizes (request j) (candidate j)) i
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨ok, _, _, i, tied, _⟩ := (prepared_iff _ _ _).mp hv
  have first : v 0 i = ⟨.E, 0, 4⟩ := Finset.mem_singleton.mp ((ok 0).1 i)
  have second : v 1 i = ⟨.C, 0, 5⟩ := Finset.mem_singleton.mp ((ok 1).1 i)
  rw [first, second] at tied
  exact (by decide : (⟨.E, 0, 4⟩ : SpelledPitch) ≠ ⟨.C, 0, 5⟩) tied

theorem one_event :
    let v : Fin 3 → Upper 1 := ![fun _ ↦ ⟨.C, 0, 5⟩, fun _ ↦ ⟨.C, 0, 5⟩, fun _ ↦ ⟨.B, 0, 4⟩]
    let ls := ![singleChoice 0 ⟨0, 0⟩ ⟨.C, 0, 5⟩, request 1, request 2]
    (∀ i, Realizes (ls i) (v i)) ∧ prepared cMajor ls v = true ∧
    sustained fourThree (fun _ ↦ 0) 0 2 cMajor ls v = true ∧
    sustained rearticulated (fun _ ↦ 0) 0 2 cMajor ls v = false := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem omission_and_doubling :
    let u : Upper 2 := ![⟨.E, 0, 4⟩, ⟨.E, 0, 5⟩]
    let x : BassLine := ⟨cMajor, 0, 0, [third, fifth]⟩
    let l : Layout 2 := ⟨x, x.bass, fun i ↦ {u i}, [fifth], [⟨x.above third, 2, 2⟩]⟩
    Realizes l u ∧ ¬ Realizes {l with optionalFigures := []} u ∧
      ¬ Realizes {l with quotas := [⟨x.above third, 1, 1⟩]} u := by
  dsimp only
  simp only [← mem_columns, columns, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Example
end Musiclib.Syntax.Harmony.Figured
