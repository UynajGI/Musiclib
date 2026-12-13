import Math.Meter.Grid
import Mathlib.Algebra.Order.Field.Rat

namespace Musiclib.Meter.BeatGroups
open Musiclib.Core

mutual
  def leaves : BeatTree → List Duration
    | .beat d => [d]
    | .group ts => flatten ts

  def flatten : List BeatTree → List Duration
    | [] => []
    | t :: ts => leaves t ++ flatten ts
end

def layer : BeatTree → List Duration
  | .beat d => [d]
  | .group ts => ts.map BeatTree.duration

def repeated (d : Duration) (n : ℕ) := BeatTree.group (List.replicate n (.beat d))

theorem repeated_leaves (d : Duration) (n : ℕ) :
    leaves (repeated d n) = List.replicate n d := by
  unfold repeated
  rw [leaves]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,flatten,leaves,ih]

theorem uniform (s : Signature) : leaves s.tree = List.replicate s.numerator s.unit := by
  have aux (ns : List ℕ) : flatten (ns.map (repeated s.unit)) = List.replicate ns.sum s.unit := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.map_cons,flatten,repeated_leaves,ih,List.sum_cons,List.replicate_add]
  exact aux s.groups

theorem same_grid {a b : Signature} (hd : a.denominatorPower = b.denominatorPower)
    (hn : a.numerator = b.numerator) (start : Duration) :
    (leaves a.tree).scanl (· + ·) start = (leaves b.tree).scanl (· + ·) start ∧
    a.tree.duration = b.tree.duration := by
  refine ⟨?_,Signature.regroup hd hn⟩
  have hu : a.unit = b.unit := by simp [Signature.unit,Signature.denominator,hd]
  rw [uniform,uniform,hn,hu]

def tuplet (d : Duration) (n : ℕ) := repeated (d / n) n

theorem fills (d : Duration) {n : ℕ} (hn : 0 < n) : (tuplet d n).duration = d := by
  change BeatTree.forestDuration (List.replicate n (.beat (d / n))) = d
  rw [Signature.repeated,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]

theorem replace (xs ys : List BeatTree) (d : Duration) {n : ℕ} (hn : 0 < n) :
    (BeatTree.group (xs ++ tuplet d n :: ys)).duration =
      (BeatTree.group (xs ++ .beat d :: ys)).duration := by
  rw [BeatTree.duration_group_append,BeatTree.duration_group_append]
  change _ + ((tuplet d n).duration + _) = _ + (d + _)
  rw [fills d hn]

def partialBar (m : Signature) (ts : List BeatTree) := pickup m (.group ts : BeatTree).duration

def beginning (ts : List BeatTree) : TimePoint := -((BeatTree.group ts).duration : ℚ)

theorem anacrusis (m : Signature) (ts : List BeatTree) (hu : 0 < (BeatTree.group ts).duration)
    (hm : m.Valid) (ht : (BeatTree.group ts).duration ≤ m.duration) :
    (partialBar m ts).Valid ∧ (partialBar m ts).phase + (partialBar m ts).length = m.duration ∧
    beginning ts + ((partialBar m ts).length : ℚ) = 0 := by
  have h := pickup_end m _ ht
  exact ⟨⟨hm,hu,h.le⟩,h,neg_add_cancel _⟩

theorem boundary (a b : Bar) (hb : 0 < b.length) :
    (Plan.mk [a,b]).locate a.length = some (1,b.phase) := by
  simp [Plan.locate,Plan.start,List.zipIdx,List.findSome?,hb]

def threeSimple : Signature := ⟨3,[2,2,2]⟩
def additive : Signature := ⟨3,[2,2,3]⟩

theorem six_eighths : triple.Simple ∧ sixEight.Compound ∧
    threeSimple.tree.duration = triple.tree.duration ∧
    leaves threeSimple.tree = leaves sixEight.tree ∧ layer threeSimple.tree ≠ layer sixEight.tree ∧
    (triple.pulses.map Pulse.time) = (sixEight.pulses.map Pulse.time) ∧
    (Plan.mk [full triple]).strength 1 = 2 ∧ (Plan.mk [full sixEight]).strength 1 = 1 := by
  decide +kernel

theorem uneven : additive.Valid ∧ layer additive.tree = [1,1,3/2] ∧
    additive.tree.duration = 7/2 ∧ (tuplet 1 5).duration = 1 := by decide +kernel

end Musiclib.Meter.BeatGroups
