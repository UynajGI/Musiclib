import Math.SetTheory.Basic

/-! # 有限移位调式的完整轨道表

第 i 位记录第 i 音级。左循环移位给出升高 t 个半音。
`representative` 每个轨道列出一个掩码。`historical` 按梅西安编号列出七种音阶。
-/

namespace Musiclib.Transformational.Messiaen
open Musiclib.Core Musiclib.Math.SetTheory

abbrev Mode := BitVec 12

def notes (s : Mode) : PcSet := Finset.univ.filter fun i ↦ s.getLsbD i.val

def shift (t : PitchClass12) (s : Mode) := s.rotateLeft t.val

theorem mem_shift (t i : PitchClass12) (s : Mode) :
    i ∈ notes (shift t s) ↔ i - t ∈ notes s := by
  have H : ∀ a b : PitchClass12, (a-b).val =
      if a.val < b.val then 12 - b.val + a.val else a.val - b.val := by decide +kernel
  have hi : i.val < 12 := ZMod.val_lt _
  have ht : t.val < 12 := ZMod.val_lt _
  by_cases h : i.val < t.val <;>
    simp [notes, shift, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt ht, H, hi, h]

private theorem notes_inj : Function.Injective notes := by
  intro s u h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have H : (i : PitchClass12) ∈ notes s ↔ (i : PitchClass12) ∈ notes u := by rw [h]
  simpa [notes, ZMod.val_natCast_of_lt hi] using H

private theorem shift_add (t u : PitchClass12) (s : Mode) :
    shift (t+u) s = shift t (shift u s) := by
  apply notes_inj
  ext i
  simp only [mem_shift, sub_add_eq_sub_sub]

private theorem shift_zero (s : Mode) : shift 0 s = s := by
  apply notes_inj
  ext i
  simp [mem_shift]

abbrev Limited (s : Mode) := ∃ t : PitchClass12, t ≠ 0 ∧ shift t s = s
abbrev SameOrbit (s u : Mode) := ∃ t : PitchClass12, shift t s = u

def representative : Fin 17 → Mode := ![0,65,195,273,325,455,585,715,819,845,975,1365,
  1495,1755,1911,2015,4095]

/-- 七种历史调式，各用其轨道中的一个移调表示。-/
def historical : Fin 7 → Mode := ![1365,1755,1911,975,455,1495,2015]

/-- 任一非平凡周期子群包含 4 或 6。-/
theorem subgroup_cases {s : Mode} (h : Limited s) : shift 4 s = s ∨ shift 6 s = s := by
  obtain ⟨t,ht,e⟩ := h
  have H (n : ℕ) : shift (n • t) s = s := by
    induction n with
    | zero => rw [zero_smul, shift_zero]
    | succ n ih => rw [succ_nsmul, shift_add, e, ih]
  obtain ⟨n,hn⟩ := (show ∀ x : PitchClass12, x ≠ 0 → ∃ i : Fin 12,
    i.val • x = 4 ∨ i.val • x = 6 by decide +kernel) t ht
  rcases hn with h₄|h₆
  · exact Or.inl (h₄ ▸ H n.val)
  · exact Or.inr (h₆ ▸ H n.val)

private theorem block (s : Mode) (d i : ℕ) (hd : d < 12) (hi : i < 12) (hle : d ≤ i)
    (h : s.rotateLeft d = s) : s.getLsbD i = s.getLsbD (i-d) := by
  simpa only [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hd, ite_eq_right (not_lt.mpr hle),
    decide_eq_true hi, Bool.true_and]
    using congrArg (fun v : Mode ↦ v.getLsbD i) h.symm

set_option maxHeartbeats 4000000 in
private theorem exhaustive (s : Mode) (h : Limited s) : ∃ i, SameOrbit (representative i) s := by
  rcases subgroup_cases h with e|e
  · have he : s = s.setWidth 4 ++ s.setWidth 4 ++ s.setWidth 4 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have H (j : ℕ) (hj : j < 12) (hle : 4 ≤ j) := block s 4 j (by decide) hj hle e
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
      split
      · simp [*]
      · rw [H i hi (by omega)]
        split
        · simp [*]
        · rw [H (i-4) (by omega) (by omega)]
          simp [show i-4-4 < 4 by omega]
    rw [he]
    exact (show ∀ n : Fin 16, ∃ i, SameOrbit (representative i)
      ((⟨n⟩ : BitVec 4) ++ (⟨n⟩ : BitVec 4) ++ (⟨n⟩ : BitVec 4)) by decide +kernel)
      (s.setWidth 4).toFin
  · have he : s = s.setWidth 6 ++ s.setWidth 6 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
      split
      · simp [*]
      · rw [block s 6 i (by decide) hi (by omega) e]
        simp [show i-6 < 6 by omega]
    rw [he]
    exact (show ∀ n : Fin 64, ∃ i, SameOrbit (representative i)
      ((⟨n⟩ : BitVec 6) ++ (⟨n⟩ : BitVec 6)) by decide +kernel) (s.setWidth 6).toFin

set_option maxHeartbeats 4000000 in
private theorem unique : ∀ i j : Fin 17, SameOrbit (representative i) (representative j) → i = j :=
  by decide +kernel

/-- 非平凡稳定子的 17 个移调轨道，包括空集和全集。-/
theorem messiaen_modes_classification (s : Mode) :
    Limited s ↔ ∃! i, SameOrbit (representative i) s := by
  constructor
  · intro h
    obtain ⟨i,t,ht⟩ := exhaustive s h
    refine ⟨i, ⟨t,ht⟩, ?_⟩
    rintro j ⟨u,hu⟩
    apply unique j i
    exact ⟨-t + u, by rw [shift_add, hu, ← ht, ← shift_add, neg_add_cancel, shift_zero]⟩
  · rintro ⟨i,⟨t,rfl⟩,_⟩
    exact (show ∀ i t, Limited (shift t (representative i)) by decide +kernel) i t

theorem nontrivial_count :
    (Finset.univ.filter fun i ↦ representative i ≠ 0 ∧ representative i ≠ 4095).card = 15 := by
  decide +kernel

theorem historical_distinct : (∀ i, Limited (historical i)) ∧
    (∀ i j, SameOrbit (historical i) (historical j) → i = j) := by decide +kernel

theorem omitted_mode : notes 195 = {0,1,6,7} ∧ Limited 195 ∧
    ∀ i, ¬ SameOrbit (historical i) 195 := by decide +kernel

/-- 回文节奏由中心向两端成对添加等长时值。-/
inductive Palindrome {α : Type} : List α → Prop where
  | nil : Palindrome []
  | single (a) : Palindrome [a]
  | surround (a) {xs} : Palindrome xs → Palindrome (a :: (xs ++ [a]))

theorem nonretrogradable {α : Type} {xs : List α} (h : Palindrome xs) : xs.reverse = xs := by
  induction h <;> simp_all

end Musiclib.Transformational.Messiaen
