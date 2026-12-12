import Syntax.Harmony.Score

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

structure Figure where
  steps : Degree
  alteration : ℤ
  deriving DecidableEq, Repr

def Figure.number (f : Figure) : ℕ := f.steps.val + 1

def second : Figure := ⟨1,0⟩
def third : Figure := ⟨2,0⟩
def fourth : Figure := ⟨3,0⟩
def fifth : Figure := ⟨4,0⟩
def sixth : Figure := ⟨5,0⟩
def seventh : Figure := ⟨6,0⟩

def figures : Size → Inversion → Option (List Figure)
  | .triad, .root => some [third,fifth]
  | .triad, .first => some [third,sixth]
  | .triad, .second => some [fourth,sixth]
  | .triad, .third => none
  | .seventh, .root => some [third,fifth,seventh]
  | .seventh, .first => some [third,fifth,sixth]
  | .seventh, .second => some [third,fourth,sixth]
  | .seventh, .third => some [second,fourth,sixth]

theorem figures_unique {s t : Size} {i j : Inversion} (h : figures s i = figures t j) :
    s = t ∧ i = j := by
  revert h
  cases s <;> cases t <;> cases i <;> cases j <;> decide

structure BassLine where
  key : Key
  degree : Degree
  alteration : ℤ
  intervals : List Figure
  deriving DecidableEq, Repr

def BassLine.bass (x : BassLine) : SpelledPitch :=
  offset (scalePitch x.key x.degree.val) 0 x.alteration

def BassLine.above (x : BassLine) (f : Figure) : SpelledPitch :=
  offset (scalePitch x.key (x.degree.val + f.steps.val)) 0 f.alteration

theorem written_distance (x : BassLine) (f : Figure) :
    (x.above f).diatonic - x.bass.diatonic = f.steps.val := by
  simp only [BassLine.above, BassLine.bass, offset, scalePitch, Interval.applyTo,
    SpelledPitch.diatonic_ofCoordinates, scaleInterval]
  omega

def Voicing.upper (v : Voicing) := [v.soprano,v.alto,v.tenor]

def satisfiesFigures (x : BassLine) (v : Voicing) : Bool :=
  sameSpelling x.bass v.bass && !x.intervals.isEmpty &&
  x.intervals.all (fun f ↦ v.upper.any (sameSpelling (x.above f))) &&
  v.upper.all (fun p ↦ sameSpelling p x.bass ||
    x.intervals.any (fun f ↦ sameSpelling p (x.above f)))

theorem every_figure_sounds {x : BassLine} {v : Voicing} (h : satisfiesFigures x v = true)
    {f : Figure} (hf : f ∈ x.intervals) : ∃ p ∈ v.upper, spelling (x.above f) = spelling p := by
  simp only [satisfiesFigures, Bool.and_eq_true] at h
  simpa [sameSpelling] using List.all_eq_true.mp h.1.2 f hf

def figuredReading (r : Practice) (xs : List (Moment BassLine)) : Bool :=
  xs.all (fun x ↦ registers r x.notes && ordered x.notes && spaced r x.notes &&
    satisfiesFigures x.label x.notes) &&
  adjacent (fun x y ↦ voiceLeading r x.notes y.notes) xs

def figuredScore (r : Practice) (s : Score) (plan : List (Duration × BassLine)) : Bool :=
  (readScore s plan).any (figuredReading r)

def preparedFourth (k : Key) (p q t : SpelledPitch) : Bool :=
  p == q && sameSpelling k.tonic q && sameSpelling (offset k.tonic 6 11) t &&
    (Motion.mk q t).stepDown

def suspension (k : Key) (p q t : Voicing) : Bool :=
  q.bass == t.bass && sameSpelling (scalePitch k 4) q.bass &&
  (preparedFourth k p.soprano q.soprano t.soprano ||
   preparedFourth k p.alto q.alto t.alto || preparedFourth k p.tenor q.tenor t.tenor)

def suspensionPlan (k : Key) (unit : Duration) : List (Duration × BassLine) :=
  let leading : Figure := ⟨2, if k.mode = .minor then 1 else 0⟩
  [(unit,⟨k,0,0,[third,fifth]⟩),(unit,⟨k,4,0,[fourth,fifth]⟩),
   (unit,⟨k,4,0,[leading,fifth]⟩),(unit,⟨k,0,0,[third,fifth]⟩)]

def heldAcross (s : Score) (i : Fin 4) (t u : Duration) (p : SpelledPitch) : Bool :=
  decide (sound? t u (Schenker.SATB.line s i) = some p)

theorem held_event {s : Score} {i : Fin 4} {t u : Duration} {p : SpelledPitch}
    (h : heldAcross s i t u p = true) :
    ∃ e ∈ Schenker.SATB.line s i, e.start ≤ t ∧ u ≤ e.stop ∧ e.pitch = some p :=
  sound_origin (of_decide_eq_true h)

def heldFourth (s : Score) (k : Key) (p q t : Moment BassLine) : Bool :=
  let part := fun (i : Fin 4) (f : Voicing → SpelledPitch) ↦
    preparedFourth k (f p.notes) (f q.notes) (f t.notes) &&
    heldAcross s i p.start q.stop (f p.notes)
  part 0 Voicing.soprano || part 1 Voicing.alto || part 2 Voicing.tenor

def cadenceReading (r : Practice) (k : Key) (xs : List (Moment BassLine)) : Bool :=
  figuredReading r xs && match xs with
  | [p,q,t,u] => suspension k p.notes q.notes t.notes &&
    tendencies ⟨k,.primary .V,.root⟩ ⟨k,.natural 0 .triad,.root⟩ t.notes u.notes
  | _ => false

def rearticulatedCadence (r : Practice) (s : Score) (k : Key) (unit : Duration) : Bool :=
  (readScore s (suspensionPlan k unit)).any (cadenceReading r k)

def suspensionCadence (r : Practice) (s : Score) (k : Key) (unit : Duration) : Bool :=
  (readScore s (suspensionPlan k unit)).any fun xs ↦
    cadenceReading r k xs && match xs with
    | [p,q,t,_] => heldFourth s k p q t
    | _ => false

theorem strict_implies_pitch {r : Practice} {s : Score} {k : Key} {unit : Duration}
    (h : suspensionCadence r s k unit = true) : rearticulatedCadence r s k unit = true := by
  unfold suspensionCadence at h
  unfold rearticulatedCadence
  cases he : readScore s (suspensionPlan k unit) <;> rw [he] at h
  · contradiction
  · exact (Bool.and_eq_true_iff.mp h).1

namespace Examples

def fourThree : Score := ⟨[
  ⟨[.note ⟨.C,0,5⟩ 2, .note ⟨.B,0,4⟩ 1, .note ⟨.C,0,5⟩ 1]⟩,
  ⟨[.note ⟨.G,0,4⟩ 4]⟩,
  ⟨[.note ⟨.E,0,4⟩ 1, .note ⟨.D,0,4⟩ 2, .note ⟨.E,0,4⟩ 1]⟩,
  ⟨[.note ⟨.C,0,3⟩ 1, .note ⟨.G,0,2⟩ 2, .note ⟨.C,0,3⟩ 1]⟩]⟩

theorem accepts_four_three : suspensionCadence chorale fourThree cMajor 1 = true := by
  decide +kernel

def rearticulated : Score := ⟨⟨[.note ⟨.C,0,5⟩ 1, .note ⟨.C,0,5⟩ 1,
    .note ⟨.B,0,4⟩ 1, .note ⟨.C,0,5⟩ 1]⟩ :: fourThree.voices.tail⟩

set_option maxHeartbeats 900000 in
theorem rejects_reattack :
    figuredScore chorale rearticulated (suspensionPlan cMajor 1) = true ∧
    suspensionCadence chorale rearticulated cMajor 1 = false := by decide +kernel

theorem weaker_fourth : rearticulatedCadence chorale fourThree cMajor 1 = true ∧
    rearticulatedCadence chorale rearticulated cMajor 1 = true ∧
    suspensionCadence chorale rearticulated cMajor 1 = false :=
  ⟨strict_implies_pitch accepts_four_three,by decide +kernel,rejects_reattack.2⟩

theorem rejects_reversed_figures : figuredScore chorale fourThree
    [(1,⟨cMajor,0,0,[third,fifth]⟩),(1,⟨cMajor,4,0,[third,fifth]⟩),
     (1,⟨cMajor,4,0,[fourth,fifth]⟩),(1,⟨cMajor,0,0,[third,fifth]⟩)] = false := by
  decide +kernel

theorem minor_third_raised : (BassLine.above ⟨cMinor,4,0,[⟨2,1⟩]⟩ ⟨2,1⟩) = ⟨.B,0,4⟩ := by
  decide +kernel

end Examples
end Musiclib.Syntax.Harmony
