import Syntax.EastAsia.Editions
import Syntax.EastAsia.Shamisen

namespace Musiclib.Syntax.EastAsia
open Musiclib.Core

namespace Gagaku

theorem repeat_transfer {ι : Type} (order : List ι) (score : ι → List Passage) (m n : Choshi) :
    (order.flatMap score).map (transfer m n) =
      order.flatMap (fun i ↦ (score i).map (transfer m n)) := by
  induction order with
  | nil => rfl
  | cons i is ih => simp only [List.flatMap_cons, List.map_append, ih]

theorem per_visit {ι : Type} (order : List ι) (score : ι → List PitchClass12)
    (a b : ι → PitchClass12) :
    order.map (fun i ↦ (score i).map (fun x ↦ x + a i)) =
      order.map (fun i ↦ (score i).map (fun x ↦ x + b i)) ↔
      ∀ i ∈ order, score i ≠ [] → a i = b i := by
  induction order with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.cons.injEq, ih, List.forall_mem_cons]
    refine and_congr ?_ Iff.rfl
    cases score i with
    | nil => simp
    | cons x xs =>
      constructor
      · intro h _; exact add_left_cancel (List.cons.inj h).1
      · intro h; rw [h (by simp)]

theorem silent_visit : ([] : List PitchClass12).map (· + 1) = [].map (· + 2) ∧
    ([0] : List PitchClass12).map (· + 1) ≠ [0].map (· + 2) := by decide +kernel

end Gagaku

namespace Shakuhachi

def track {ι : Type} (p : SpelledPitch) (h : ι → OpenHoles) (o : ι → Bool) (d : ι → ℤ) :=
  fun i ↦ center p ⟨h i,o i,.neutral⟩ + d i

theorem different {ι : Type} (p q : SpelledPitch) (h : ι → OpenHoles) (o u : ι → Bool)
    (d e : ι → ℤ) : track p h o d ≠ track q h u e ↔
      ∃ i, 100 * (p.chromatic + if o i then 12 else 0) + d i ≠
        100 * (q.chromatic + if u i then 12 else 0) + e i := by
  rw [Ne, funext_iff, not_forall]
  apply exists_congr
  intro i
  simp only [track, center]
  omega

theorem compensation (p : SpelledPitch) (h : OpenHoles) :
    center p ⟨h,true,.neutral⟩ - 1200 = center p ⟨h,false,.neutral⟩ := by
  simp [center]; omega

end Shakuhachi

namespace Shamisen

def stoppedCents (t : Tuning) (c : Course) (stop bend : ℤ) :=
  100 * (openPitch t c + stop) + bend

theorem retuned (p stop x y : ℤ) :
    stoppedCents (hon p) .ni stop x = stoppedCents (niAgari p) .ni stop y ↔ x = y + 200 := by
  simp only [stoppedCents, hon, niAgari, openPitch]; omega

theorem nucleus_iff (p q : ℤ) (xs : List ℤ) :
    (inMiyako p xs = true ∧ inMiyako q xs = false) ↔
      (∀ x ∈ xs, (x - p) % 12 ∈ miyakobushi 0) ∧
      ∃ x ∈ xs, (x - q) % 12 ∉ miyakobushi 0 := by
  simp only [inMiyako, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hne, hp⟩, hq⟩
    have bad : ¬ ∀ x ∈ xs, (x - q) % 12 ∈ miyakobushi 0 := fun h ↦ hq ⟨hne,h⟩
    exact ⟨hp, by simpa only [not_forall, exists_prop] using bad⟩
  · rintro ⟨hp, x, hx, bad⟩
    exact ⟨⟨List.ne_nil_of_mem hx, hp⟩, fun h ↦ bad (h.2 x hx)⟩

theorem nucleus : inMiyako 0 [0,1,5] = true ∧ inMiyako 7 [0,1,5] = false ∧
    inMiyako 0 [0] = true ∧ inMiyako 7 [0] = true := by decide +kernel

end Shamisen

namespace Gugak

def attacks (t : ℚ) : List ℚ → List ℚ
  | [] => []
  | d :: ds => t :: attacks (t + d) ds

theorem merge_grid (t a b : ℚ) (ds : List ℚ) :
    attacks t (a :: b :: ds) = t :: (t+a) :: attacks (t+(a+b)) ds ∧
    attacks t ((a+b) :: ds) = t :: attacks (t+(a+b)) ds := by
  simp [attacks, add_assoc]

theorem internal_attack (t a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    t < t+a ∧ t+a < t+(a+b) ∧ t+a ∉ attacks t [a+b] := by
  simp only [attacks, List.mem_singleton]
  exact ⟨by linarith, by linarith, by linarith⟩

def readPair (t d : ℚ) (x y : Char) := [(x,t),(y,t+d)]

theorem order_iff (t d : ℚ) (x y : Char) :
    List.Perm [x,y] [y,x] ∧ (readPair t d x y = readPair t d y x ↔ x = y) := by
  refine ⟨List.Perm.swap _ _ _, ?_⟩
  constructor
  · intro h
    exact congrArg Prod.fst (List.cons.inj h).1
  · rintro rfl; rfl

theorem layout_erased : List.Perm ['黃','太'] ['太','黃'] ∧
    [('黃',(0 : ℚ)),('太',1/2)] ≠ [('太',0),('黃',1/2)] := by
  exact ⟨List.Perm.swap _ _ _, by decide⟩

end Gugak

namespace Sanjo

structure Realization where
  modeShift : ℤ
  cycles : ℕ
  line : List (ℤ × ℚ)

def render (r : Realization) :=
  (List.replicate r.cycles (r.line.map fun x ↦ (x.1 + r.modeShift,x.2))).flatten

def playback (r : Part → Realization) (xs : List Part) :=
  (xs.flatMap expand).flatMap fun p ↦ render (r p)

theorem performance_iff (r s : Part → Realization) (xs ys : List Part)
    (hx : recognized xs = true) (hy : recognized ys = true) :
    playback r xs = playback s ys ↔ ∀ i : ℕ,
      (eight.flatMap fun p ↦ render (r p))[i]? = (eight.flatMap fun p ↦ render (s p))[i]? := by
  unfold playback
  rw [same_outline xs hx, same_outline ys hy]
  exact ⟨fun h i ↦ by rw [h], fun h ↦ List.ext_getElem? h⟩

theorem lost_boundary (r : Part → Realization) : playback r seven = playback r eight ∧
    seven[3]? = eight[3]? ∧ seven[4]? ≠ eight[4]? ∧ seven[5]? = eight[6]? := by
  exact ⟨rfl, by decide⟩

end Sanjo
end Musiclib.Syntax.EastAsia
