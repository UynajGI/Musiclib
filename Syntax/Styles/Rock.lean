import Syntax.Styles.Pattern

namespace Musiclib.Syntax.Styles.Rock

structure Guitar where
  tuning : Fin 6 → ℕ
  lastFret : ℕ
  reach : ℕ

def standard : Guitar where
  tuning i := match i.val with
    | 0 => 40 | 1 => 45 | 2 => 50 | 3 => 55 | 4 => 59 | _ => 64
  lastFret := 22
  reach := 4

def dropD : Guitar :=
  { standard with tuning := fun i ↦ if i = 0 then 38 else standard.tuning i }

structure Stop where
  course : Fin 6
  fret : ℕ
  deriving DecidableEq

def pitch (g : Guitar) (p : Stop) := g.tuning p.course + p.fret

abbrev Reachable (g : Guitar) (a b : Stop) :=
  a.course ≠ b.course ∧ a.fret ≤ g.lastFret ∧ b.fret ≤ g.lastFret ∧
  (a.fret = 0 ∨ b.fret = 0 ∨ (a.fret ≤ b.fret + g.reach ∧ b.fret ≤ a.fret + g.reach))

structure Grip where
  root : Stop
  fifth : Stop
  octave : Option Stop
  deriving DecidableEq

abbrev Power (g : Guitar) (x : Grip) :=
  Reachable g x.root x.fifth ∧ pitch g x.fifth = pitch g x.root + 7 ∧
  ∀ p ∈ x.octave.toList,
    Reachable g x.root p ∧ Reachable g x.fifth p ∧ pitch g p = pitch g x.root + 12

theorem fifth_shape {g : Guitar} {x : Grip} (h : Power g x)
    (gap : g.tuning x.fifth.course = g.tuning x.root.course + 5) :
    x.fifth.fret = x.root.fret + 2 := by
  have step := h.2.1
  unfold pitch at step
  omega

theorem drop_shape {g : Guitar} {x : Grip} (h : Power g x)
    (gap : g.tuning x.fifth.course = g.tuning x.root.course + 7) :
    x.fifth.fret = x.root.fret := by
  have step := h.2.1
  unfold pitch at step
  omega

private def e5 : Grip := ⟨⟨0, 0⟩, ⟨1, 2⟩, some ⟨2, 2⟩⟩
private def g5 : Grip := ⟨⟨0, 3⟩, ⟨1, 5⟩, none⟩
private def a5 : Grip := ⟨⟨1, 0⟩, ⟨2, 2⟩, none⟩
private def d5 : Grip := ⟨⟨0, 0⟩, ⟨1, 0⟩, some ⟨2, 0⟩⟩

theorem tunings : Power standard e5 ∧ ¬ Power dropD e5 ∧ Power dropD d5 ∧
    ¬ Power standard d5 ∧ ¬ Power standard { e5 with octave := some ⟨2, 3⟩ } ∧
    ¬ Power standard ⟨⟨0, 21⟩, ⟨1, 23⟩, none⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

structure Stroke where
  grip : Grip
  eighths : ℕ
  deriving DecidableEq

def groups (bar : List Stroke) := bar.map Stroke.eighths

abbrev Compound (bar : List Stroke) :=
  bar.length ∈ [2, 3, 4] ∧ ∀ n ∈ groups bar, n = 3

abbrev Asymmetric (bar : List Stroke) :=
  2 ∈ groups bar ∧ 3 ∈ groups bar ∧ ∀ n ∈ groups bar, n = 2 ∨ n = 3

abbrev MeterChange (a b : List Stroke) :=
  Compound a ∧ Asymmetric b ∧ (groups a).sum ≠ (groups b).sum

abbrev Riff (g : Guitar) (copies : ℕ) (unit trace : List Stroke) :=
  Repeats copies unit trace ∧ ∀ s ∈ unit, Power g s.grip ∧ 0 < s.eighths

theorem different_groupings {a b : List Stroke} (h : MeterChange a b) :
    ¬ Asymmetric a ∧ ¬ Compound b := by
  constructor
  · intro ha
    have h₂ : (2 : ℕ) = 3 := h.1.2 2 ha.1
    omega
  · intro hb
    have h₂ : (2 : ℕ) = 3 := hb.2 2 h.2.1.1
    omega

theorem riff_duration {g : Guitar} {copies : ℕ} {unit trace : List Stroke}
    (h : Riff g copies unit trace) : (groups trace).sum = copies * (groups unit).sum := by
  rw [h.1.2.2]
  clear h
  induction copies with
  | zero => simp [groups]
  | succ n ih =>
    unfold groups at *
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append,
      ih, Nat.succ_mul, Nat.add_comm]

private def six : List Stroke := [⟨e5, 3⟩, ⟨g5, 3⟩]
private def seven : List Stroke := [⟨a5, 2⟩, ⟨g5, 2⟩, ⟨e5, 3⟩]
private def phrase := six ++ seven

theorem alternating_riff : MeterChange six seven ∧ ¬ MeterChange six six ∧
    Riff standard 2 phrase (phrase ++ phrase) ∧ ¬ Riff standard 2 phrase (phrase ++ six) ∧
    ¬ Riff dropD 2 phrase (phrase ++ phrase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Styles.Rock
