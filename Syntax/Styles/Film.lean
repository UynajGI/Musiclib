import Syntax.Counterpoint.Fugue

namespace Musiclib.Syntax.Styles.Film
open Musiclib.Core Musiclib.Syntax.Fugue

structure Cue where
  referent : String
  frame : ℕ
  theme : Subject

structure Variation where
  invert : Bool
  offset : ℤ
  timeFactor : Duration

def coordinates (note : SpelledPitch × Duration) := (note.1.chromatic, note.2)

def transformed (v : Variation) (note : SpelledPitch × Duration) : ℤ × Duration :=
  (if v.invert then v.offset - note.1.chromatic else v.offset + note.1.chromatic,
   v.timeFactor * note.2)

abbrev Recurrence (v : Variation) (a b : Cue) :=
  a.referent ≠ "" ∧ a.referent = b.referent ∧ a.frame < b.frame ∧ 2 ≤ a.theme.length ∧
  (∀ n ∈ a.theme, 0 < n.2) ∧ 0 < v.timeFactor ∧
  a.theme.map (transformed v) = b.theme.map coordinates

theorem recurrence_size {v : Variation} {a b : Cue} (h : Recurrence v a b) :
    a.theme.length = b.theme.length := by
  simpa using congrArg List.length h.2.2.2.2.2.2

theorem contour {v : Variation} {a b : Cue} (h : Recurrence v a b)
    {p q r s : SpelledPitch × Duration} {xs ys : Subject}
    (ha : a.theme = p :: q :: xs) (hb : b.theme = r :: s :: ys) :
    s.1.chromatic - r.1.chromatic =
      if v.invert then p.1.chromatic - q.1.chromatic else q.1.chromatic - p.1.chromatic := by
  have eq := h.2.2.2.2.2.2
  rw [ha, hb] at eq
  cases hi : v.invert <;>
    simp [coordinates, transformed, hi] at eq ⊢ <;> omega

private def origin : Cue := ⟨"归途", 0, [(⟨.C, 0, 4⟩, 1), (⟨.E, 0, 4⟩, 2), (⟨.G, 0, 4⟩, 1)]⟩
private def mirror : Cue :=
  ⟨"归途", 48, [(⟨.C, 0, 5⟩, 2), (⟨.A, -1, 4⟩, 4), (⟨.F, 0, 4⟩, 2)]⟩

theorem mirrored_return : Recurrence ⟨true, 132, 2⟩ origin mirror ∧
    ¬ Recurrence ⟨false, 12, 2⟩ origin mirror ∧ ¬ Recurrence ⟨true, 132, 1⟩ origin mirror ∧
    ¬ Recurrence ⟨true, 132, 2⟩ origin { mirror with referent := "出发" } := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

structure Tension where
  rise : List ℕ
  peak : ℕ
  fall : List ℕ

abbrev Arc (margin : ℕ) (t : Tension) :=
  0 < margin ∧ t.rise ≠ [] ∧ t.fall ≠ [] ∧ t.rise.Pairwise (· ≤ ·) ∧
  t.fall.Pairwise (· ≥ ·) ∧ ∀ x ∈ t.rise ++ t.fall, x + margin ≤ t.peak

theorem peak_strict {margin : ℕ} {t : Tension} (h : Arc margin t) :
    ∀ x ∈ t.rise ++ t.fall, x < t.peak := by
  intro x hx
  have gap := h.2.2.2.2.2 x hx
  have pos := h.1
  omega

structure Clock where
  fps : ℕ
  bpm : ℕ
  ticksPerBeat : ℕ

def frameAt (c : Clock) (tick : ℕ) :=
  let rate := c.bpm * c.ticksPerBeat
  (tick * 60 * c.fps + rate / 2) / rate

abbrev Sync (c : Clock) (tolerance tick frame : ℕ) :=
  0 < c.fps ∧ 0 < c.bpm ∧ 0 < c.ticksPerBeat ∧
  frameAt c tick ≤ frame + tolerance ∧ frame ≤ frameAt c tick + tolerance

abbrev PeakHit (c : Clock) (margin tolerance : ℕ) (t : Tension) (cue : Cue) :=
  Arc margin t ∧ Sync c tolerance (t.rise.length * c.ticksPerBeat) cue.frame

theorem timing_bound {c : Clock} {tol tick f g : ℕ} (hf : Sync c tol tick f)
    (hg : Sync c tol tick g) : f ≤ g + 2 * tol ∧ g ≤ f + 2 * tol := by
  unfold Sync at *
  constructor <;> omega

theorem exact_frame {c : Clock} {tick f g : ℕ} (hf : Sync c 0 tick f)
    (hg : Sync c 0 tick g) : f = g := by
  have h := timing_bound hf hg
  omega

private def shot : Clock := ⟨24, 120, 480⟩
private def arch : Tension := ⟨[1, 2, 4, 6], 8, [5, 3, 1]⟩

theorem cut_on_peak : PeakHit shot 2 0 arch mirror ∧
    PeakHit shot 2 1 arch { mirror with frame := 49 } ∧
    ¬ PeakHit shot 2 0 arch { mirror with frame := 49 } ∧
    ¬ PeakHit shot 2 0 { arch with rise := [1, 4, 2, 6] } mirror ∧
    ¬ PeakHit shot 3 0 arch mirror := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Styles.Film
