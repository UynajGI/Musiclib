import Syntax.Instruments.Ensemble
import Math.Performance.VectorField

noncomputable section
namespace Musiclib.Syntax.Instruments.Expression
open Musiclib.Core Musiclib.Performance

structure Gesture where
  delay : ℝ
  accent : ℝ
  logGate : ℝ
  slope : ℝ

structure Limits where
  early : ℝ
  late : ℝ
  quiet : ℝ
  loud : ℝ
  minSound : ℝ

def shift (d : ℝ) (x : EventSpace) : EventSpace := (x.1, x.2.1 + d, x.2.2.1, x.2.2.2)

def shape (warp : ℝ → ℝ) (g : Gesture) (x : EventSpace) : EventSpace :=
  crescendo g.slope (articulate g.logGate
    (dynamics (· + g.accent) (shift g.delay (timing warp x))))

def play (warp : ℝ → ℝ) (plan : EventSpace → Gesture) (gain : ℝ) (s : Score) :=
  perform (fun x ↦ shape warp (plan x) x) gain s

def Admissible (p : Limits) (warp : ℝ → ℝ) (g : Gesture) (x : EventSpace) : Prop :=
  -p.early ≤ g.delay ∧ g.delay ≤ p.late ∧ p.quiet ≤ (shape warp g x).2.2.2 ∧
  (shape warp g x).2.2.2 ≤ p.loud ∧ p.minSound ≤ (shape warp g x).2.2.1

theorem positive {warp : ℝ → ℝ} (hw : StrictMono warp) (g : Gesture) {x : EventSpace}
    (hx : 0 < x.2.2.1) : 0 < (shape warp g x).2.2.1 :=
  mul_pos (duration_positive hw hx) (Real.exp_pos g.logGate)

theorem level (warp : ℝ → ℝ) (g : Gesture) (x : EventSpace) :
    (shape warp g x).2.2.2 = x.2.2.2 + g.accent + g.slope * (warp x.2.1 + g.delay) := rfl

theorem order {p : Limits} {warp : ℝ → ℝ} {x y : EventSpace} {g h : Gesture}
    (hx : Admissible p warp g x) (hy : Admissible p warp h y)
    (sep : warp x.2.1 + p.late + p.early < warp y.2.1) :
    (shape warp g x).2.1 < (shape warp h y).2.1 := by
  change warp x.2.1 + g.delay < warp y.2.1 + h.delay
  linarith only [hx.2.1, hy.1, sep]

def Room (inhale : Duration) (a b : EventSpace) : Prop :=
  a.2.1 + a.2.2.1 + ((inhale : ℚ) : ℝ) ≤ b.2.1

def Phrased (inhale : Duration) (boundary : EventSpace → Prop)
    (parts : List (List EventSpace)) : Prop :=
  ∀ v ∈ parts, ∀ pair ∈ v.zip v.tail, boundary pair.1 → Room inhale pair.1 pair.2

theorem room_iff (inhale : Duration) (warp : ℝ → ℝ) (g h : Gesture) (x y : EventSpace) :
    Room inhale (shape warp g x) (shape warp h y) ↔
    warp x.2.1 + g.delay + (warp (x.2.1 + x.2.2.1) - warp x.2.1) * Real.exp g.logGate +
      ((inhale : ℚ) : ℝ) ≤ warp y.2.1 + h.delay := Iff.rfl

theorem room_of_shorter {inhale : Duration} {a b c : EventSpace} (h : Room inhale a b)
    (same : c.2.1 = a.2.1) (shorter : c.2.2.1 ≤ a.2.2.1) : Room inhale c b := by
  unfold Room at h ⊢
  linarith only [h, same, shorter]

namespace Example

def phrase : Score := ⟨[⟨[.note ⟨.C, 0, 4⟩ 1, .rest 1, .note ⟨.D, 0, 4⟩ 1]⟩]⟩

def gesture (gate : ℝ) (x : EventSpace) : Gesture := ⟨x.2.1 / 8, 1, gate, 2⟩

theorem events (gate : ℝ) : play id (gesture gate) 0 phrase =
    [[(60, 0, Real.exp gate, 1), (62, 9 / 4, Real.exp gate, 11 / 2)]] := by
  norm_num [play, perform, performEvents, phrase, shape, shift, timing, gesture, articulate,
    crescendo, dynamics, SpelledPitch.chromatic, Letter.semitones]

theorem breath : Phrased 1 (fun _ ↦ True) (play id (gesture 0) 0 phrase) ∧
    ¬ Phrased 1 (fun _ ↦ True) (play id (gesture (Real.log 2)) 0 phrase) := by
  rw [events, events, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num [Phrased, Room]
  intros
  subst_vars
  norm_num

end Example
end Musiclib.Syntax.Instruments.Expression
