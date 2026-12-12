import Math.Cognition.InfoTheory

/-! # 有限约束下的音乐分布与自由能 -/

noncomputable section
namespace Musiclib.Cognition.Ensemble
open Musiclib.Cognition.InfoTheory Real
open scoped Classical

structure Model (α : Type*) where
  allowed : α → Prop
  energy : α → ℝ

abbrev Temperature := {t : ℝ // 0 < t}

namespace Model
variable {α : Type*} (m : Model α) (t : Temperature)

def weight (x : α) : ℝ := if m.allowed x then exp (-m.energy x / t.val) else 0

theorem weight_nonneg (x : α) : 0 ≤ m.weight t x := by
  unfold weight
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem weight_pos (x : α) : 0 < m.weight t x ↔ m.allowed x := by
  by_cases hx : m.allowed x <;> simp [weight, hx, exp_pos]

variable [Fintype α]

def partition := ∑ x, m.weight t x

theorem partition_pos : 0 < m.partition t ↔ ∃ x, m.allowed x := by
  constructor
  · intro h
    by_contra! hn
    simp [partition, weight, hn] at h
  · rintro ⟨x, hx⟩
    exact lt_of_lt_of_le ((m.weight_pos t x).mpr hx)
      (Finset.single_le_sum (fun y _ ↦ m.weight_nonneg t y) (Finset.mem_univ x))

variable (h : ∃ x, m.allowed x)

def law (h : ∃ x, m.allowed x) : Distribution α where
  prob x := m.weight t x / m.partition t
  nonneg x := div_nonneg (m.weight_nonneg t x) ((m.partition_pos t).mpr h).le
  total := by
    rw [← Finset.sum_div]
    exact div_self ((m.partition_pos t).mpr h).ne'

include h in
theorem support (x : α) : 0 < (m.law t h).prob x ↔ m.allowed x := by
  change 0 < m.weight t x / m.partition t ↔ _
  rw [lt_div_iff₀ ((m.partition_pos t).mpr h), zero_mul, m.weight_pos]

include h in
theorem preference {x y : α} (hx : m.allowed x) (hy : m.allowed y) :
    (m.law t h).prob y ≤ (m.law t h).prob x ↔ m.energy x ≤ m.energy y := by
  change m.weight t y / m.partition t ≤ m.weight t x / m.partition t ↔ _
  rw [div_le_div_iff_of_pos_right ((m.partition_pos t).mpr h)]
  simp only [weight, ite_eq_left hx, ite_eq_left hy, Real.exp_le_exp,
    div_le_div_iff_of_pos_right t.property, neg_le_neg_iff]

include h in
theorem modal_iff (x : α) (hx : m.allowed x) :
    (∀ y, (m.law t h).prob y ≤ (m.law t h).prob x) ↔
    ∀ y, m.allowed y → m.energy x ≤ m.energy y := by
  constructor
  · exact fun hall y hy ↦ (m.preference t h hx hy).mp (hall y)
  · intro best y
    by_cases hy : m.allowed y
    · exact (m.preference t h hx hy).mpr (best y hy)
    · exact (not_lt.mp (mt (m.support t h y).mp hy)).trans ((m.law t h).nonneg x)

include h in
theorem log_odds {x y : α} (hx : m.allowed x) (hy : m.allowed y) :
    log ((m.law t h).prob x / (m.law t h).prob y) = (m.energy y - m.energy x) / t.val := by
  rw [Real.log_div ((m.support t h x).mpr hx).ne' ((m.support t h y).mpr hy).ne']
  have z := ((m.partition_pos t).mpr h).ne'
  change log (m.weight t x / m.partition t) - log (m.weight t y / m.partition t) = _
  rw [log_div ((m.weight_pos t x).mpr hx).ne' z, log_div ((m.weight_pos t y).mpr hy).ne' z]
  simp only [weight, ite_eq_left hx, ite_eq_left hy, log_exp, sub_div, neg_div]
  ring

include h in
theorem cooling {s : Temperature} (hst : s.val ≤ t.val) {x y : α}
    (hx : m.allowed x) (hy : m.allowed y) (hxy : m.energy x ≤ m.energy y) :
    log ((m.law t h).prob x / (m.law t h).prob y) ≤
      log ((m.law s h).prob x / (m.law s h).prob y) := by
  rw [m.log_odds t h hx hy, m.log_odds s h hx hy]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) s.property hst

def freeEnergy (q : Distribution α) :=
  (∑ x, q.prob x * m.energy x) - t.val * log 2 * entropy q

include h in
private theorem cross_cost (q : Distribution α) (hq : ∀ x, 0 < q.prob x → m.allowed x) :
    t.val * log 2 * crossFinite q (m.law t h) =
      (∑ x, q.prob x * m.energy x) + t.val * log (m.partition t) := by
  have z := ((m.partition_pos t).mpr h).ne'
  have ht := t.property.ne'
  have hl := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have point (x : α) : -(t.val * (q.prob x * log ((m.law t h).prob x))) =
      q.prob x * m.energy x + q.prob x * (t.val * log (m.partition t)) := by
    rcases (q.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    have ha := hq x hx
    change -(t.val * (q.prob x * log (m.weight t x / m.partition t))) = _
    rw [log_div ((m.weight_pos t x).mpr ha).ne' z, weight, ite_eq_left ha, log_exp]
    field_simp
    ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ ↦ point x)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    q.total, one_mul] at H
  rw [← H, crossFinite, mul_assoc, mul_div_cancel₀ _ hl, mul_neg]

include h in
theorem free_energy_minimum (q : Distribution α) (hq : ∀ x, 0 < q.prob x → m.allowed x) :
    m.freeEnergy t (m.law t h) = -t.val * log (m.partition t) ∧
    m.freeEnergy t (m.law t h) ≤ m.freeEnergy t q := by
  have same := m.cross_cost t h (m.law t h) (fun x ↦ (m.support t h x).mp)
  have bound := mul_le_mul_of_nonneg_left
    (cross_lower q (m.law t h) (fun x hx ↦ (m.support t h x).mpr (hq x hx)))
    (mul_pos t.property (log_pos (by norm_num : (1 : ℝ) < 2))).le
  rw [m.cross_cost t h q hq] at bound
  change t.val * log 2 * entropy (m.law t h) = _ at same
  unfold freeEnergy
  rw [same]
  constructor <;> linarith

end Model
end Musiclib.Cognition.Ensemble
