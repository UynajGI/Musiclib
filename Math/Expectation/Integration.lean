import Math.Expectation.Xenakis
import Math.Cognition.TPS
import Math.Cognition.Ensemble

namespace Musiclib.Expectation
open Musiclib.Core Musiclib.Cognition

namespace Fit

structure Trial where
  prior : TPS.State
  pitch : PitchClass12
  options : List TPS.State
  target : TPS.State

def cost (w : ℕ) (sample : Trial) (candidate : TPS.State) : ℕ :=
  TPS.delta sample.prior candidate + if sample.pitch ∈ TPS.layer candidate 2 then 0 else w

def errorCount (xs : List Trial) (w : ℕ) : ℕ :=
  (xs.filter fun x ↦ !x.options.contains x.target || x.options.any fun y ↦
    decide (cost w x y < cost w x x.target)).length

def best (xs : List Trial) (grid : List ℕ) : List ℕ :=
  grid.filter fun w ↦ grid.all fun u ↦ decide (errorCount xs w ≤ errorCount xs u)

theorem optimal {xs : List Trial} {grid : List ℕ} {w : ℕ} (h : w ∈ best xs grid)
    {u : ℕ} (hu : u ∈ grid) : errorCount xs w ≤ errorCount xs u :=
  of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp h).2 u hu)

noncomputable def model (x : Trial) (w : ℕ) : Ensemble.Model (Fin x.options.length) :=
  ⟨fun _ ↦ True, fun i ↦ cost w x (x.options.get i)⟩

theorem modal {x : Trial} (w : ℕ) (i : Fin x.options.length) (t : Ensemble.Temperature) :
    (∀ j, ((model x w).law t ⟨i,trivial⟩).prob j ≤ ((model x w).law t ⟨i,trivial⟩).prob i) ↔
    ∀ j, cost w x (x.options.get i) ≤ cost w x (x.options.get j) := by
  rw [(model x w).modal_iff t ⟨i,trivial⟩ i trivial]
  simp [model]

end Fit

namespace Views
open InfoTheory
noncomputable section
variable {α : Type} [Fintype α]

structure Weight where
  value : ℝ
  positive : 0 < value
  bounded : value < 1

def blend (w : Weight) (p q : Distribution α) : Distribution α where
  prob x := w.value * p.prob x + (1 - w.value) * q.prob x
  nonneg x := add_nonneg (mul_nonneg w.positive.le (p.nonneg x))
    (mul_nonneg (sub_nonneg.mpr w.bounded.le) (q.nonneg x))
  total := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,q.total]; ring

structure View (α : Type) [Fintype α] where
  model : ContextModel α
  history : List α → List α

def View.next (v : View α) (past : List α) := predict v.model (v.history past)

def skip (stride : ℕ) (past : List α) : List α :=
  ((past.reverse.zipIdx.filter fun x ↦ x.2 % (stride + 1) == 0).map Prod.fst).reverse

variable [Nonempty α]

def forecast (prior mix : Weight) (localView longView : View α) (past : List α) :=
  blend prior (uniform α) (blend mix (localView.next past) (longView.next past))

theorem full_support (prior mix : Weight) (a b : View α) (past : List α) :
    (∑ x, (forecast prior mix a b past).prob x) = 1 ∧
    ∀ x, 0 < (forecast prior mix a b past).prob x := by
  refine ⟨(forecast prior mix a b past).total,fun x ↦ ?_⟩
  have hu : 0 < (uniform α).prob x :=
    inv_pos.mpr (show (0:ℝ) < Fintype.card α by exact_mod_cast Fintype.card_pos)
  exact add_pos_of_pos_of_nonneg (mul_pos prior.positive hu)
    (mul_nonneg (sub_nonneg.mpr prior.bounded.le)
      ((blend mix (a.next past) (b.next past)).nonneg x))

def information (prior mix : Weight) (a b : View α) (past : List α) (x : α) :=
  (surprisal (forecast prior mix a b past) x,
    entropy (forecast prior mix a b (past ++ [x])) - entropy (forecast prior mix a b past))

theorem finite_surprise (prior mix : Weight) (a b : View α) (past : List α) (x : α) :
    (information prior mix a b past x).1 ≠ ⊤ := by
  have h := (full_support prior mix a b past).2 x
  simp [information,surprisal,h.ne']

theorem long_memory : skip 1 [1,2,3,4,5] = [1,3,5] ∧ skip 1 [1,2,3,4,5] ≠ [3,4,5] := by
  decide +kernel

end
end Views

namespace Xenakis
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

structure Joint (u v : Clock P) : Prop where
  within : ∀ a t, IndepFun (u.arrivals a t) (v.arrivals a t) P
  across : ∀ {n : ℕ} (a t : Fin n → ℝ≥0),
    (∀ i j, i ≠ j → a i + t i ≤ a j ∨ a j + t j ≤ a i) →
    iIndepFun (fun i ω ↦ (u.arrivals (a i) (t i) ω,v.arrivals (a i) (t i) ω)) P

noncomputable def superpose (u v : Clock P) (h : Joint u v) : Clock P where
  rate := u.rate + v.rate
  arrivals a t := u.arrivals a t + v.arrivals a t
  additive a s t ω := by simp only [Pi.add_apply,u.additive,v.additive]; omega
  stationary a t := u.merge v a t (h.within a t)
  independent := by
    intro n a t disjoint
    exact (h.across a t disjoint).comp (fun _ p ↦ p.1 + p.2)
      (fun _ ↦ measurable_of_countable _)

theorem silent_product (u v : Clock P) (h : Joint u v) (a t : ℝ≥0) :
    P.real {ω | (superpose u v h).arrivals a t ω = 0} =
      P.real {ω | u.arrivals a t ω = 0} * P.real {ω | v.arrivals a t ω = 0} := by
  rw [Clock.silence,Clock.silence,Clock.silence]
  simp only [superpose, NNReal.coe_add, add_mul, neg_add, Real.exp_add]

def occupancy {τ : Type} (gs : Cloud τ) (t : TimePoint) : ℕ :=
  (gs.filter fun g ↦ decide (g.onset ≤ t ∧ t < g.onset + (g.duration : ℚ))).length

def pairs {τ : Type} (gs : Cloud τ) (t : TimePoint) : ℕ :=
  let n := occupancy gs t
  n * (n - 1) / 2

theorem texture : occupancy duet 1 = 3 ∧ pairs duet 1 = 3 ∧ count duet 1 2 = 2 ∧
    occupancy duet 2 = 1 ∧ pairs duet 2 = 0 := by decide +kernel

end Xenakis
end Musiclib.Expectation
