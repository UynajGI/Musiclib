import Math.Cognition.TPS
import Math.Cognition.Ensemble

namespace Musiclib.Expectation.Probes
open Musiclib.Core Musiclib.Cognition

abbrev Profile := List ℕ

def major : Profile := [5,1,2,1,3,2,1,4,1,2,1,2]
def minor : Profile := [5,1,2,3,1,2,1,4,2,1,2,1]

set_option maxHeartbeats 1500000 in
theorem major_tps : (List.finRange 12).map (fun i ↦ TPS.strength ⟨0,0⟩ (i.val : PitchClass12)) =
    major := by decide +kernel

structure Parameters where
  intercept : ℕ
  slope : ℕ
  deriving DecidableEq

def Parameters.rating (p : Parameters) (level : ℕ) := p.intercept + p.slope * level

def loss (levels observed : Profile) (p : Parameters) :=
  ((levels.zip observed).map fun x ↦ ((p.rating x.1 : ℤ) - x.2).natAbs ^ 2).sum

def fit (levels observed : Profile) (candidates : List Parameters) : List Parameters :=
  candidates.filter fun p ↦ candidates.all fun q ↦ decide (loss levels observed p ≤
    loss levels observed q)

theorem optimum {levels observed : Profile} {candidates : List Parameters} {p : Parameters}
    (h : p ∈ fit levels observed candidates) :
    p ∈ candidates ∧ ∀ q ∈ candidates, loss levels observed p ≤ loss levels observed q := by
  obtain ⟨hp,hmin⟩ := List.mem_filter.mp h
  exact ⟨hp,fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hmin q hq)⟩

def grid : List Parameters := [⟨100,100⟩,⟨140,100⟩,⟨140,80⟩,⟨180,80⟩,⟨200,60⟩]

def meanPredictor (train : Profile) : Parameters := ⟨(train.sum + 6) / 12,0⟩

def audit (train test : Profile) (p : Parameters) (training heldOut baseline : ℕ) : Bool :=
  decide (train.length = 12 ∧ test.length = 12 ∧ p ∈ fit major train grid ∧
    loss major train p = training ∧ loss minor test p = heldOut ∧
    loss minor test (meanPredictor train) = baseline ∧ heldOut < baseline)

theorem held_out {train test : Profile} {p : Parameters} {a b c : ℕ}
    (h : audit train test p a b c = true) :
    (∀ q ∈ grid, loss major train p ≤ loss major train q) ∧
      loss minor test p < loss minor test (meanPredictor train) := by
  unfold audit at h
  obtain ⟨_,_,found,_,hb,hc,better⟩ := of_decide_eq_true h
  refine ⟨(optimum found).2,?_⟩
  rw [hb,hc]
  exact better

noncomputable def model (p : Parameters) (levels : Fin 12 → ℕ) : Ensemble.Model (Fin 12) :=
  ⟨fun _ ↦ True,fun i ↦ -(p.rating (levels i) : ℝ)⟩

theorem modal (p : Parameters) (levels : Fin 12 → ℕ) (t : Ensemble.Temperature) (i : Fin 12) :
    (∀ j, ((model p levels).law t ⟨i,trivial⟩).prob j ≤
      ((model p levels).law t ⟨i,trivial⟩).prob i) ↔
    ∀ j, p.rating (levels j) ≤ p.rating (levels i) := by
  rw [(model p levels).modal_iff t ⟨i,trivial⟩ i trivial]
  simp [model]

theorem exact_profile :
    let p : Parameters := ⟨140,100⟩
    let train := major.map p.rating
    let test := minor.map p.rating
    fit major train grid = [p] ∧ loss minor test p = 0 ∧
      audit train test p 0 0 (loss minor test (meanPredictor train)) = true ∧
      audit train test p 0 1 (loss minor test (meanPredictor train)) = false ∧
      audit train test.tail p 0 0 (loss minor test.tail (meanPredictor train)) = false := by
  decide +kernel

namespace KK

def majorScores : Profile := [635,223,348,233,438,409,252,519,239,366,229,288]
def minorScores : Profile := [633,268,352,538,260,353,254,475,398,269,334,317]

set_option maxHeartbeats 1500000 in
theorem observed : fit major majorScores grid = [⟨140,100⟩] ∧
    meanPredictor majorScores = ⟨348,0⟩ ∧
    audit majorScores minorScores ⟨140,100⟩ 9279 25741 166373 = true ∧
    audit majorScores minorScores ⟨140,100⟩ 9279 25742 166373 = false ∧
    audit majorScores minorScores ⟨140,80⟩ 9279 25741 166373 = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem comparison : loss minor minorScores ⟨140,100⟩ <
    loss minor minorScores (meanPredictor majorScores) :=
  (held_out observed.2.2.1).2

end KK
end Musiclib.Expectation.Probes
