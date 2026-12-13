import Math.Tuning.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq

/-! # 一组 22 śruti 纯律格点和 tāla 的分段节拍

下表采用一种有理数配置。Tihai 的 L 包括末次落点，G 是两次之间的空拍数，
从 Sam 起数第一拍为 1，故下一个循环的 Sam 是 N+1。
-/

namespace Musiclib.Global.Indian
open Musiclib.Math.Tuning

def ratio : Fin 22 → ℚ := ![1,256/243,16/15,10/9,9/8,32/27,6/5,5/4,81/64,4/3,27/20,
  45/32,64/45,3/2,128/81,8/5,5/3,27/16,16/9,9/5,15/8,243/128]

theorem shruti_grid : (∀ i, 0 < ratio i ∧ ratio i < 2) ∧
    (∀ i j, i < j → ratio i < ratio j) ∧ ratio 1 / ratio 0 ≠ ratio 2 / ratio 1 := by
  decide +kernel

def shruti (i : Fin 22) : Ratio := ⟨ratio i, (shruti_grid.1 i).1⟩

inductive Accent where | sam | tali | khali | plain
  deriving DecidableEq, Repr

structure Tala where
  groups : List (Accent × ℕ)
  valid : groups.head?.map Prod.fst = some .sam ∧
    (∀ g ∈ groups, 0 < g.2 ∧ g.1 ≠ .plain) ∧ (∀ g ∈ groups.tail, g.1 ≠ .sam)

def Tala.beats (t : Tala) : List Accent :=
  t.groups.flatMap fun g ↦ g.1 :: List.replicate (g.2-1) .plain

def Tala.period (t : Tala) := t.beats.length

def Tala.atBeat (t : Tala) (i : ℕ) := t.beats[i % t.period]?

theorem Tala.cyclic (t : Tala) (i : ℕ) : t.atBeat (i+t.period) = t.atBeat i := by
  simp [atBeat]

def teentaal : Tala := ⟨[(.sam,4),(.tali,4),(.khali,4),(.tali,4)], by decide⟩
def jhaptal : Tala := ⟨[(.sam,2),(.tali,3),(.khali,2),(.tali,3)], by decide⟩

theorem cycle_examples : teentaal.period = 16 ∧ jhaptal.period = 10 ∧
    teentaal.atBeat 8 = some .khali ∧ jhaptal.atBeat 5 = some .khali ∧
    teentaal.atBeat 16 = some .sam ∧ jhaptal.atBeat 10 = some .sam := by decide +kernel

abbrev NextSam (N L G : ℕ) := 0 < L ∧ 3*L + 2*G = N+1
abbrev OnSam (N L G : ℕ) := 0 < L ∧ 3*L + 2*G ≡ 1 [MOD N]

theorem tihai_mod {N L G : ℕ} (h : NextSam N L G) : OnSam N L G := by
  refine ⟨h.1,?_⟩
  rw [h.2, Nat.ModEq, Nat.add_mod_left]

theorem next_sam_exists (N : ℕ) (h : 4 ≤ N) : ∃ L G, NextSam N L G := by
  by_cases he : N % 2 = 0
  · exact ⟨1,(N-2)/2,by unfold NextSam; omega⟩
  · exact ⟨2,(N-5)/2,by unfold NextSam; omega⟩

theorem fixed_gap (N G : ℕ) : (∃ L, NextSam N L G) ↔
    2*G+3 ≤ N+1 ∧ (N+1-2*G) % 3 = 0 := by
  constructor
  · rintro ⟨L,hL,e⟩; omega
  · intro h; exact ⟨(N+1-2*G)/3,by unfold NextSam; omega⟩

theorem repeated_return (N r G : ℕ) (hN : 0 < N) :
    (∃ L : ℕ, 0 < L ∧ r * L + (r - 1) * G ≡ 1 [MOD N]) ↔
    (Nat.gcd r N : ℤ) ∣ 1 - ((r - 1 : ℕ) : ℤ) * G := by
  constructor
  · rintro ⟨L, _, h⟩
    have hd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
    push_cast at hd
    have dr : (Nat.gcd r N : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_left r N
    have dN : (Nat.gcd r N : ℤ) ∣ N := by exact_mod_cast Nat.gcd_dvd_right r N
    convert dvd_add (dN.trans hd) (dvd_mul_of_dvd_left dr (L : ℤ)) using 1
    ring
  · rintro ⟨k, hk⟩
    rw [Nat.gcd_eq_gcd_ab] at hk
    let x := Nat.gcdA r N * k
    have h : r * x + ((r - 1 : ℕ) : ℤ) * G ≡ 1 [ZMOD (N : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨Nat.gcdB r N * k, ?_⟩
      unfold x
      calc
        _ = 1 - ((r - 1 : ℕ) : ℤ) * G - r * (Nat.gcdA r N * k) := by ring
        _ = _ := by rw [hk]; ring
    have pos : 0 < (N : ℤ) := by exact_mod_cast hN
    have nn := Int.emod_nonneg x pos.ne'
    refine ⟨(x % N).toNat + N, by omega, Int.natCast_modEq_iff.mp ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg nn]
    have rem := Int.add_modEq_right.trans (Int.mod_modEq x N)
    exact ((rem.mul_left (r : ℤ)).add_right _).trans h

theorem fixed_gap_mod (N G : ℕ) (hN : 0 < N) : (∃ L, OnSam N L G) ↔
    (Nat.gcd 3 N : ℤ) ∣ 1 - 2*(G : ℤ) := by
  simpa [OnSam] using repeated_return N 3 G hN

theorem not_every_gap : (¬ ∃ L, NextSam 16 L 0) ∧ (¬ ∃ L, OnSam 12 L 0) ∧
    OnSam 16 11 0 ∧ ¬ NextSam 16 11 0 := by
  refine ⟨by rw [fixed_gap]; decide,?_,by decide,by decide⟩
  rintro ⟨L,_,h⟩
  unfold Nat.ModEq at h
  omega

theorem tihai_examples : NextSam teentaal.period 5 1 ∧ NextSam jhaptal.period 3 1 := by
  decide +kernel

end Musiclib.Global.Indian
