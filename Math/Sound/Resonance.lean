import Math.Sound.VirtualPitch
import Mathlib.Algebra.GCDMonoid.Finset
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

end Musiclib.Sound
