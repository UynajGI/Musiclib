import Math.Performance.Trajectories
import Math.Performance.Transform
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Musiclib.Performance.Trajectories
open Musiclib.Core Set
open scoped ContDiff

def liftGain (γ : Curve) (u : ℝ → ℝ) : Curve := fun t ↦
  ((γ t).1, (γ t).2.1, (γ t).2.2.1, (γ t).2.2.2 + u t)

theorem lift_eq (γ : Curve) (u : ℝ → ℝ) (t : ℝ) :
    liftGain γ u t = γ t ↔ u t = 0 := by
  constructor
  · intro h
    have e := congrArg (fun x : EventSpace ↦ x.2.2.2) h
    change (γ t).2.2.2 + u t = (γ t).2.2.2 at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · intro h
    simp [liftGain, h]

theorem lift_add (γ : Curve) (u : ℝ → ℝ) :
    liftGain γ u = γ + (fun t ↦ (0, 0, 0, u t) : Curve) := by
  funext t
  ext <;> simp [liftGain]

theorem ambiguous_iff (γ : Curve) (hc : Continuous γ) (s : Set ℝ) :
    (∃ η : Curve, Continuous η ∧ EqOn η γ s ∧ η ≠ γ ∧
      ∀ t, (η t).2.2.1 = (γ t).2.2.1) ↔ ¬ Dense s := by
  constructor
  · rintro ⟨η, he, eq, ne, _⟩ hd
    exact ne (funext fun t ↦ eq.closure he hc (hd t))
  intro h
  obtain ⟨u, hu, hz, a, ha⟩ : ∃ u : ℝ → ℝ, Continuous u ∧
      (∀ t ∈ s, u t = 0) ∧ ∃ a, u a ≠ 0 := by
    by_cases hs : s.Nonempty
    · change ¬ ∀ t : ℝ, t ∈ closure s at h
      obtain ⟨a, ha⟩ := not_forall.mp h
      exact ⟨fun t ↦ Metric.infDist t s, Metric.continuous_infDist_pt s,
        fun _ ht ↦ Metric.infDist_zero_of_mem ht, a,
        fun he ↦ ha ((Metric.mem_closure_iff_infDist_zero hs).mpr he)⟩
    exact ⟨fun _ ↦ 1, continuous_const, fun t ht ↦ False.elim (hs ⟨t, ht⟩), 0, one_ne_zero⟩
  refine ⟨liftGain γ u, ?_, fun {t} ht ↦ (lift_eq _ _ _).mpr (hz t ht), ?_, fun _ ↦ rfl⟩
  · rw [lift_add]
    exact hc.add (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk hu)))
  · exact fun e ↦ ha ((lift_eq _ _ _).mp (congrFun e a))

def pulse (s : Finset ℝ) (t : ℝ) := ∏ a ∈ s, (t - a) ^ 2

theorem pulse_smooth (s : Finset ℝ) : ContDiff ℝ ∞ (pulse s) := by
  apply contDiff_prod (t := s) (f := fun a t : ℝ ↦ (t - a) ^ 2)
  intro i _
  fun_prop

theorem pulse_zero (s : Finset ℝ) (t : ℝ) : pulse s t = 0 ↔ t ∈ s := by
  simp [pulse, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem smooth_alternative (s : Finset ℝ) (γ : Curve) (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (liftGain γ (pulse s)) ∧
    (∀ t, liftGain γ (pulse s) t = γ t ↔ t ∈ s) ∧
    (∀ t, (liftGain γ (pulse s) t).2.2.1 = (γ t).2.2.1) ∧
    ∀ t, (γ t).2.2.2 ≤ (liftGain γ (pulse s) t).2.2.2 := by
  refine ⟨?_, fun t ↦ (lift_eq _ _ _).trans (pulse_zero s t), fun _ ↦ rfl, ?_⟩
  · rw [lift_add]
    exact h.add (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      (pulse_smooth s))))
  · intro t
    change (γ t).2.2.2 ≤ (γ t).2.2.2 + ∏ a ∈ s, (t - a) ^ 2
    exact le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

theorem events_map (f : EventSpace → EventSpace) (g : ℝ) (a : Duration) (es : List Event) :
    performEvents f g a es = (performEvents id g a es).map f := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => cases e <;> simp [performEvents, ih]

def sample (F : EventSpace → Curve) (x : EventSpace) := F x x.2.1

theorem score_map (F : EventSpace → Curve) (g : ℝ) (s : Score) :
    perform (sample F) g s = (perform id g s).map (List.map (sample F)) := by
  unfold perform
  rw [List.map_map, List.map_inj_left]
  exact fun v _ ↦ events_map _ _ _ v.events

theorem score_iff (F G : EventSpace → Curve) (g : ℝ) (s : Score) :
    perform (sample F) g s = perform (sample G) g s ↔
      ∀ x ∈ (perform id g s).flatten, F x x.2.1 = G x x.2.1 := by
  rw [score_map, score_map, List.map_inj_left]
  constructor
  · intro h x hx
    obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
    exact List.map_inj_left.mp (h xs hxs) x hx
  · intro h xs hxs
    exact List.map_inj_left.mpr fun x hx ↦ h x (List.mem_flatten.mpr ⟨xs, hxs, hx⟩)

def onsets (g : ℝ) (s : Score) := ((perform id g s).flatten.map fun x ↦ x.2.1).toFinset

theorem same_score (F : EventSpace → Curve) (g : ℝ) (s : Score) :
    perform (sample fun x ↦ liftGain (F x) (pulse (onsets g s))) g s =
      perform (sample F) g s := by
  rw [score_iff]
  intro x hx
  rw [lift_eq, pulse_zero, onsets, List.mem_toFinset]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem crescendo_shift (a b : ℝ) :
    Function.Commute (crescendoFlow a) (timing (· + b)) ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have e := (Transform.crescendo_order (· + b) a (60, 0, 1, 0)).mp (h _)
    simpa using e
  · intro h x
    apply (Transform.crescendo_order _ _ _).mpr
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])

theorem two_notes :
    let s : Score := ⟨[⟨[.note ⟨.C, 0, 4⟩ 1, .rest 1, .note ⟨.E, 0, 4⟩ 1]⟩]⟩
    let F : EventSpace → Curve := fun x t ↦ crescendoFlow t x
    perform (sample F) 0 s = [[(60, 0, 1, 0), (64, 2, 1, 4)]] ∧
    pulse (onsets 0 s) 1 = 1 := by
  norm_num [sample, perform, performEvents, crescendoFlow, crescendo, SpelledPitch.chromatic,
    Letter.semitones, pulse, onsets]

end Musiclib.Performance.Trajectories
