import Core.Time
import Math.Rhythm.Basic

namespace Musiclib.Syntax.Traditions.Pulse

open Musiclib.Core Musiclib.Math.Rhythm

abbrev Pattern (n : ℕ) := Finset (ZMod n)

def even (n k : ℕ) : Pattern n :=
  (Finset.range k).image (fun i ↦ (↑(i * n / k) : ZMod n))

theorem even_eq_rhythm (n k : ℕ) : even n k = Euclidean.rhythm n k := by
  apply Finset.image_congr
  intro i hi
  exact congrArg (fun x : ℕ ↦ (x : ZMod n))
    (Euclidean.onset_eq n k i (Finset.mem_range.mp hi).le).symm

def rotate {n : ℕ} (d : ZMod n) (p : Pattern n) : Pattern n := p.image (· + d)

theorem rotate_add {n : ℕ} (a b : ZMod n) (p : Pattern n) :
    rotate b (rotate a p) = rotate (a + b) p := by
  unfold rotate
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact add_assoc x a b

def attacks : Duration → List Event → List Duration
  | _, [] => []
  | t, .note _ d :: es => t :: attacks (t + d) es
  | t, .rest d :: es => attacks (t + d) es

theorem attacks_append (t : Duration) (xs ys : List Event) :
    attacks t (xs ++ ys) = attacks t xs ++ attacks (t + Voice.elapsed xs) ys := by
  induction xs generalizing t with
  | nil => simp [attacks, Voice.elapsed]
  | cons e es ih => cases e <;> simp [attacks, Voice.elapsed, Event.duration, ih, add_assoc]

def slots {n : ℕ} (p : Pattern n) : List ℕ :=
  (List.range n).filter (fun i ↦ decide ((i : ZMod n) ∈ p))

def spans (unit : Duration) (n : ℕ) (v : Voice) : Bool :=
  decide (0 < unit ∧ Voice.elapsed v.events = (n : Duration) * unit) &&
    v.events.all (fun e ↦ decide (0 < e.duration))

def fits {n : ℕ} (unit : Duration) (p : Pattern n) (v : Voice) : Bool :=
  spans unit n v && decide (attacks 0 v.events = (slots p).map fun i ↦ (i : Duration) * unit)

theorem fits_iff {n : ℕ} (unit : Duration) (p : Pattern n) (v : Voice) :
    fits unit p v = true ↔ 0 < unit ∧ Voice.elapsed v.events = (n : Duration) * unit ∧
      (∀ e ∈ v.events, 0 < e.duration) ∧
      attacks 0 v.events = (slots p).map (fun i ↦ (i : Duration) * unit) := by
  simp [fits, spans, List.all_eq_true, and_assoc]

theorem synchronized {n : ℕ} {unit : Duration} {a b : Pattern n} {u v : Voice}
    (hu : fits unit a u = true) (hv : fits unit b v = true) :
    Voice.elapsed u.events = Voice.elapsed v.events :=
  ((fits_iff ..).mp hu).2.1.trans ((fits_iff ..).mp hv).2.1.symm

end Musiclib.Syntax.Traditions.Pulse
