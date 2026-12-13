import Syntax.Harmony.Score
import Syntax.Form.Sonata

namespace Musiclib.Syntax.Harmony.Cadences
open Musiclib.Core

abbrev Point := Moment Analysis

def outer (v w : Voicing) : Sonata.Cadence :=
  ⟨v.bass.pitchClass, w.bass.pitchClass, v.soprano.pitchClass, w.soprano.pitchClass⟩

def full (r : Practice) (f : Cadence) (x y : Point) : Bool :=
  harmonicReading r [x, y] && endsWithCadence f [x, y]

theorem full_iff (r : Practice) (f : Cadence) (x y : Point) :
    full r f x y = true ↔ realization r x.label x.notes = true ∧
      realization r y.label y.notes = true ∧ connects x.label y.label = true ∧
      voiceLeading r x.notes y.notes = true ∧
      (∀ m ∈ movements x.notes y.notes, leadingResolution x.label y.label m = true ∧
        seventhResolution x.label y.label m = true ∧ alteredResolution x.label m = true) ∧
      cadence f x.label y.label y.notes.soprano = true := by
  simp [full, harmonicReading, endsWithCadence, adjacent, partWriting, tendencies, and_assoc]

variable {r : Practice} {f : Cadence} {x y : Point}

theorem bass {a : Analysis} {v : Voicing} {p : SpelledPitch}
    (h : realization r a v = true) (hp : a.kind.bass? a.key a.inversion = some p) :
    v.bass.pitchClass = p.pitchClass := by
  simp only [realization, Bool.and_eq_true, hp] at h
  exact sameSpelling_pitchClass h.1.1.1.2

theorem outer_iff {k : Key} (h : full r .perfectAuthentic x y = true)
    (left : x.label.kind.bass? x.label.key x.label.inversion = some (offset k.tonic 4 7))
    (right : y.label.kind.bass? y.label.key y.label.inversion = some k.tonic)
    (key : y.label.key = k) :
    Sonata.PAC k.tonic.pitchClass (outer x.notes y.notes) ↔
      x.notes.soprano.pitchClass = k.tonic.pitchClass + 11 ∨
      x.notes.soprano.pitchClass = k.tonic.pitchClass + 2 := by
  obtain ⟨hx, hy, _, _, _, hc⟩ := (full_iff ..).mp h
  have h₁ := bass hx left
  have h₂ := bass hy right
  have h₃ : sameSpelling y.notes.soprano k.tonic = true := by
    rw [← key]
    simp only [cadence, Bool.and_eq_true] at hc
    exact hc.2.2.2
  have h₄ : x.notes.bass.pitchClass = k.tonic.pitchClass + 7 := by
    simpa [offset] using h₁
  simp [Sonata.PAC, outer, h₄, h₂, sameSpelling_pitchClass h₃]

def ending (r : Practice) (f : Cadence) (xs : List Point) : Bool :=
  match xs.reverse with
  | y :: x :: _ => full r f x y
  | _ => false

theorem ending_append (r : Practice) (f : Cadence) (xs : List Point) (x y : Point) :
    ending r f (xs ++ [x, y]) = full r f x y := by simp [ending]

structure Boundary where
  stop : ℕ
  next : ℕ

def closes (r : Practice) (f : Cadence) (s : List Point) (b : Boundary) : Bool :=
  decide (b.stop ≤ s.length ∧ (b.next = b.stop ∨ b.next + 1 = b.stop)) &&
    ending r f (s.take b.stop)

def overlap (r : Practice) (f : Cadence) (s : List Point) (b : Boundary) : Bool :=
  closes r f s b && decide (b.next + 1 = b.stop)

def evaded (r : Practice) (s : List Point) (b : Boundary) : Bool :=
  decide (b.next = b.stop ∧ b.next < s.length) &&
    ending r .perfectAuthentic (s.take (b.next + 1))

theorem closes_iff (r : Practice) (f : Cadence) (xs ys : List Point) (x y : Point)
    (b : Boundary) (hb : b.stop = xs.length + 2) :
    closes r f ((xs ++ [x, y]) ++ ys) b = true ↔
      (b.next = b.stop ∨ b.next + 1 = b.stop) ∧ full r f x y = true := by
  have he : b.stop = (xs ++ [x, y]).length := by simp [hb]
  rw [closes, he, List.take_left, ending_append, Bool.and_eq_true, decide_eq_true_eq]
  simp only [List.length_append, Nat.le_add_right, true_and]

theorem shared_event (xs ys : List Point) (x y : Point) :
    let s := (xs ++ [x, y]) ++ ys
    let b : Boundary := ⟨xs.length + 2, xs.length + 1⟩
    (overlap r f s b = true ↔ full r f x y = true) ∧
      (s.take b.stop).getLast? = some y ∧ (s.drop b.next).head? = some y := by
  dsimp only
  have split : (xs ++ [x, y]) ++ ys = (xs ++ [x]) ++ y :: ys := by simp
  have len : xs.length + 1 = (xs ++ [x]).length := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [overlap, Bool.and_eq_true, closes_iff r f xs ys x y _ rfl]
    simp
  · rw [show xs.length + 2 = (xs ++ [x, y]).length by simp, List.take_left]
    simp
  · rw [split, len, List.drop_left]
    rfl

theorem next_phrase (r : Practice) (xs ys : List Point) (x y : Point) :
    evaded r ((xs ++ [x, y]) ++ ys) ⟨xs.length + 1, xs.length + 1⟩ = true ↔
      full r .perfectAuthentic x y = true := by
  rw [evaded, Bool.and_eq_true, decide_eq_true_eq]
  have bound : xs.length + 1 < ((xs ++ [x, y]) ++ ys).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have len : xs.length + 1 + 1 = (xs ++ [x, y]).length := by simp
  dsimp only
  rw [and_iff_right (And.intro (rfl : xs.length + 1 = xs.length + 1) bound), len,
    List.take_left, ending_append]

namespace Example
open Harmony.Examples

def dominantPoint : Point := ⟨0, 1, dominantSeventh,
  ⟨⟨.B,0,4⟩, ⟨.F,0,4⟩, ⟨.D,0,4⟩, ⟨.G,0,2⟩⟩⟩
def arrival : Point := ⟨1, 2, tonic, ⟨⟨.C,0,5⟩, ⟨.E,0,4⟩, ⟨.C,0,4⟩, ⟨.C,0,3⟩⟩⟩
def upward : Point := { arrival with notes :=
  ⟨⟨.C,0,5⟩, ⟨.G,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,3⟩⟩ }

theorem limits :
    let f := Cadence.perfectAuthentic
    let s := [dominantPoint, arrival]
    Sonata.PAC 0 (outer dominantPoint.notes upward.notes) ∧
    full chorale f dominantPoint upward = false ∧ full chorale f dominantPoint arrival = true ∧
    closes chorale f s ⟨1,1⟩ = false ∧ evaded chorale s ⟨1,1⟩ = true ∧
    closes chorale f s ⟨2,2⟩ = true ∧ overlap chorale f s ⟨2,1⟩ = true := by
  decide +kernel

theorem soprano_from_five :
    let v : Voicing := ⟨⟨.G,0,4⟩, ⟨.F,0,4⟩, ⟨.B,0,3⟩, ⟨.G,0,3⟩⟩
    full chorale .perfectAuthentic { dominantPoint with notes := v } arrival = true ∧
    ¬ Sonata.PAC 0 (outer v arrival.notes) := by decide +kernel

def atBoundary (s : Score) (a b : Analysis) (f : Cadence) : Bool :=
  (readScore s [(1,a), (1,b)]).any fun xs ↦
    overlap chorale f xs ⟨2,1⟩ && !closes chorale f xs ⟨1,1⟩

set_option maxHeartbeats 1200000 in
theorem other_endings :
    atBoundary plagal ⟨cMajor,.borrowed 3 .triad,.root⟩ tonic .plagal = true ∧
    atBoundary neapolitan ⟨cMinor,.neapolitan,.first⟩ ⟨cMinor,.primary .V,.root⟩ .half = true ∧
    atBoundary deceptive dominantSeventh ⟨cMajor,.natural 5 .triad,.root⟩ .deceptive = true ∧
    atBoundary deceptive dominantSeventh ⟨cMajor,.natural 5 .triad,.root⟩
      .perfectAuthentic = false := by decide +kernel

end Example
end Musiclib.Syntax.Harmony.Cadences
