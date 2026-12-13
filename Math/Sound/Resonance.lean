import Math.Sound.VirtualPitch
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Musiclib.Sound
open Musiclib.Core Musiclib.Acoustics

private theorem integer_combination (N : Finset ℕ) (f g : ℝ)
    (h : ∀ n ∈ N, ∃ m : ℤ, (n : ℝ) * f = m * g) :
    ∃ m : ℤ, ((N.gcd id : ℕ) : ℝ) * f = m * g := by
  induction N using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a N ha ih =>
    obtain ⟨i, hi⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := ih (fun n hn ↦ h n (Finset.mem_insert_of_mem hn))
    let b := N.gcd id
    have e : (Nat.gcd a b : ℝ) = (a : ℝ) * Nat.gcdA a b + (b : ℝ) * Nat.gcdB a b := by
      exact_mod_cast Nat.gcd_eq_gcd_ab a b
    refine ⟨i * Nat.gcdA a b + j * Nat.gcdB a b, ?_⟩
    rw [Finset.gcd_insert]
    change (Nat.gcd a b : ℝ) * f = _
    rw [e]
    push_cast
    change (b : ℝ) * f = (j : ℝ) * g at hj
    linear_combination (Nat.gcdA a b : ℝ) * hi + (Nat.gcdB a b : ℝ) * hj

def commonFrequency (N : Finset ℕ) (f : Frequency) (pos : 0 < N.gcd id) : Frequency :=
  ⟨N.gcd id * f.val, mul_pos (by exact_mod_cast pos) f.property⟩

theorem gcd_fundamental (S : Spectrum) (N : Finset ℕ) (f : Frequency)
    (support : ∀ x : ℝ, (∃ p ∈ S.partials, p.1.val = x) ↔ ∃ n ∈ N, (n : ℝ) * f.val = x)
    (pos : 0 < N.gcd id) : IsFundamental S (commonFrequency N f pos) := by
  constructor
  · intro p hp
    obtain ⟨n, hn, he⟩ := (support _).mp ⟨p, hp, rfl⟩
    have hd : N.gcd id ∣ n := Finset.gcd_dvd hn
    obtain ⟨m, hm⟩ := hd
    refine ⟨m, ?_⟩
    change p.1.val = (m : ℝ) * (((N.gcd id : ℕ) : ℝ) * f.val)
    rw [← he, hm, Nat.cast_mul]
    ring
  · intro g h
    have ints (n : ℕ) (hn : n ∈ N) : ∃ m : ℤ, (n : ℝ) * f.val = m * g.val := by
      obtain ⟨p, hp, he⟩ := (support _).mpr ⟨n, hn, rfl⟩
      obtain ⟨m, hm⟩ := h p hp
      exact ⟨m, by simpa only [Int.cast_natCast] using he.symm.trans hm⟩
    obtain ⟨m, hm⟩ := integer_combination N f.val g.val ints
    have hg : 0 < (m : ℝ) * g.val := by rw [← hm]; exact (commonFrequency N f pos).property
    have mp : 0 < (m : ℝ) := pos_of_mul_pos_left hg g.property.le
    have one : 1 ≤ (m : ℝ) := by
      have : 0 < m := by exact_mod_cast mp
      exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    change g.val ≤ ((N.gcd id : ℕ) : ℝ) * f.val
    rw [hm]
    exact le_mul_of_one_le_left g.property.le one

theorem order_examples : ({2, 3} : Finset ℕ).gcd id = 1 ∧
    ({2, 4} : Finset ℕ).gcd id = 2 ∧ ({6, 10, 15} : Finset ℕ).gcd id = 1 ∧
    Nat.gcd 6 10 = 2 ∧ Nat.gcd 6 15 = 3 ∧ Nat.gcd 10 15 = 5 := by decide +kernel

def compatibleFundamentals (S : Spectrum) (ε : ℝ) : Set Frequency :=
  {g | ∀ p ∈ S.partials, ∃ n : ℕ, 0 < n ∧ |p.1.val - n * g.val| ≤ ε}

theorem exact_compatibility (S : Spectrum) (g : Frequency) :
    g ∈ compatibleFundamentals S 0 ↔ HarmonicFit S g := by
  constructor
  · intro h p hp
    obtain ⟨n, _, hn⟩ := h p hp
    exact ⟨n, sub_eq_zero.mp (abs_nonpos_iff.mp hn)⟩
  · intro h p hp
    obtain ⟨n, hn⟩ := h p hp
    refine ⟨n, Nat.pos_of_ne_zero ?_, by rw [hn, sub_self, abs_zero]⟩
    rintro rfl
    simp [p.1.property.ne'] at hn

section Orders

variable (N : Finset ℕ) (hne : N.Nonempty) (hpos : ∀ n ∈ N, 0 < n)
  (f : Frequency) (a : ℕ → Amplitude)

include hne hpos in
theorem order_gcd_pos : 0 < N.gcd id := by
  obtain ⟨n, hn⟩ := hne
  have hd : N.gcd id ∣ n := Finset.gcd_dvd hn
  apply Nat.pos_of_ne_zero
  intro h
  rw [h, zero_dvd_iff] at hd
  exact (hpos n hn).ne' hd

def orderSpectrum (N : Finset ℕ) (hne : N.Nonempty) (hpos : ∀ n ∈ N, 0 < n)
    (f : Frequency) (a : ℕ → Amplitude) : Spectrum := by
  classical
  let part : N → Partial := fun n ↦
    (⟨n.val * f.val, mul_pos (by exact_mod_cast hpos n.val n.property) f.property⟩, a n.val)
  refine ⟨N.attach.image part, ?_⟩
  obtain ⟨n, hn⟩ := hne
  exact ⟨_, Finset.mem_image_of_mem part (Finset.mem_attach N ⟨n, hn⟩)⟩

theorem order_support (x : ℝ) :
    (∃ p ∈ (orderSpectrum N hne hpos f a).partials, p.1.val = x) ↔
      ∃ n ∈ N, (n : ℝ) * f.val = x := by
  classical
  simp only [orderSpectrum, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, eq⟩
    exact ⟨i.val, i.property, eq⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩

theorem order_fundamental : IsFundamental (orderSpectrum N hne hpos f a)
    (commonFrequency N f (order_gcd_pos N hne hpos)) :=
  gcd_fundamental _ N f (order_support N hne hpos f a) (order_gcd_pos N hne hpos)

theorem missing_iff : MissingFundamental (orderSpectrum N hne hpos f a)
    (commonFrequency N f (order_gcd_pos N hne hpos)) ↔ N.gcd id ∉ N := by
  constructor
  · intro h hn
    obtain ⟨p, hp, eq⟩ := (order_support N hne hpos f a _).mpr ⟨N.gcd id, hn, rfl⟩
    exact h.2 p hp (Subtype.ext eq)
  · intro h
    refine ⟨order_fundamental N hne hpos f a, ?_⟩
    intro p hp eq
    obtain ⟨n, hn, he⟩ := (order_support N hne hpos f a _).mp ⟨p, hp, rfl⟩
    rw [eq] at he
    change (n : ℝ) * f.val = (N.gcd id : ℕ) * f.val at he
    have he' : (n : ℝ) = (N.gcd id : ℕ) := mul_right_cancel₀ f.property.ne' he
    exact h ((show n = N.gcd id by exact_mod_cast he') ▸ hn)

end Orders

theorem tolerance_interval (x ε : ℝ) (g : Frequency) {n : ℕ} (hn : 0 < n) :
    |x - n * g.val| ≤ ε ↔ g.val ∈ Set.Icc ((x - ε) / n) ((x + ε) / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_le, Set.mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn', mul_comm g.val]
  constructor <;> rintro ⟨l, u⟩ <;> constructor <;> linarith

theorem bounded_compatibility (S : Spectrum) (ε : ℝ) (g lo : Frequency) (h : lo.val ≤ g.val) :
    g ∈ compatibleFundamentals S ε ↔ ∀ p ∈ S.partials,
    ∃ n ∈ Finset.Icc 1 ⌊(p.1.val + ε) / lo.val⌋₊,
      g.val ∈ Set.Icc ((p.1.val - ε) / (n : ℝ)) ((p.1.val + ε) / (n : ℝ)) := by
  constructor
  · intro ok p hp
    obtain ⟨n, hn, err⟩ := ok p hp
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn, Nat.le_floor ?_⟩, (tolerance_interval _ _ _ hn).mp err⟩
    rw [le_div_iff₀ lo.property]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
      (by linarith [(abs_le.mp err).1])
  · intro ok p hp
    obtain ⟨n, hn, band⟩ := ok p hp
    have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
    exact ⟨n, hn', (tolerance_interval _ _ _ hn').mpr band⟩

theorem small_compatible (S : Spectrum) {ε : ℝ} (g : Frequency) (small : g.val ≤ ε) :
    g ∈ compatibleFundamentals S ε := by
  intro p _
  have hp := div_pos p.1.property g.property
  refine ⟨⌈p.1.val / g.val⌉₊, Nat.ceil_pos.mpr hp, abs_le.mpr ?_⟩
  have upper := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hp.le) g.property
  rw [add_mul, div_mul_cancel₀ _ g.property.ne', one_mul] at upper
  have lower := (div_le_iff₀ g.property).mp (Nat.le_ceil (p.1.val / g.val))
  constructor <;> linarith [g.property]

theorem mistuned_100Hz :
    (⟨101, by norm_num⟩ : Frequency) ∈
      compatibleFundamentals (overtonePair ⟨100, by norm_num⟩ 1 0) 3 ∧
    (⟨101, by norm_num⟩ : Frequency) ∉
      compatibleFundamentals (overtonePair ⟨100, by norm_num⟩ 1 0) 0 := by
  constructor
  · intro p hp
    simp only [overtonePair, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2, by decide, by norm_num [harmonic]⟩
    · exact ⟨3, by decide, by norm_num [harmonic]⟩
  · intro h
    have le := missing_100Hz.1.2 _ ((exact_compatibility _ _).mp h)
    norm_num at le

end Musiclib.Sound
