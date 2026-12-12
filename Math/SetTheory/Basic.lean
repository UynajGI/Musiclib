import Core.Pitch
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Fintype.Powerset

/-! # The transposition/inversion action on twelve-tone pitch-class sets -/

namespace Musiclib.Math.SetTheory

open Musiclib.Core
open scoped Pointwise

abbrev TI := DihedralGroup 12
abbrev PcSet := Finset PitchClass12

/-- Transpose by `k` semitones. -/
def T (k : PitchClass12) : TI := .r k

/-- Invert about the axis specified by `x ↦ k - x`. -/
def I (k : PitchClass12) : TI := .sr (-k)

private def actPitch : TI → PitchClass12 → PitchClass12
  | .r k, x => x + k
  | .sr k, x => -x - k

instance : MulAction TI PitchClass12 where
  smul := actPitch
  one_smul x := by change x + 0 = x; simp
  mul_smul := by
    intro a b x
    change actPitch (a * b) x = actPitch a (actPitch b x)
    cases a <;> cases b <;> simp [actPitch] <;> abel

@[simp] theorem T_smul (k x : PitchClass12) : T k • x = x + k := rfl

@[simp] theorem I_smul (k x : PitchClass12) : I k • x = k - x := by
  change -x - -k = k - x
  abel

theorem card_TI : Fintype.card TI = 24 := DihedralGroup.card

theorem card_pitchClassSets : Fintype.card PcSet = 4096 := by
  simp [PcSet, PitchClass12, PitchClass, Fintype.card_finset, ZMod.card]

/-- Two sets represent the same Forte class if a transposition or inversion relates them. -/
abbrev ForteClass := MulAction.orbitRel.Quotient TI PcSet

/-- The number of directed pairs of set members a distance `k` apart, modulo twelve. -/
def directedCount (s : PcSet) (k : PitchClass12) : ℕ :=
  (s ∩ T k • s).card

/-- Reversing each pair exchanges its two endpoints. -/
theorem directedCount_neg (s : PcSet) (k : PitchClass12) :
    directedCount s (-k) = directedCount s k := by
  unfold directedCount
  rw [← Finset.card_smul_finset (T k) (s ∩ T (-k) • s), Finset.smul_finset_inter, ← mul_smul]
  simp [T, Finset.inter_comm]

private theorem move_count (g : TI) (s : PcSet) (k d : PitchClass12)
    (h : T k * g = g * T d) : directedCount (g • s) k = directedCount s d := by
  unfold directedCount
  rw [← mul_smul, h, mul_smul, ← Finset.smul_finset_inter, Finset.card_smul_finset]

theorem directedCount_smul (g : TI) (s : PcSet) (k : PitchClass12) :
    directedCount (g • s) k = directedCount s k := by
  cases g with
  | r a => apply move_count; simp [T, add_comm]
  | sr a =>
    rw [← directedCount_neg s k]
    apply move_count
    simp [T, sub_eq_add_neg]

/-- Entries count unordered pairs at interval classes 1–6. A tritone occurs in both directions. -/
def intervalVector (s : PcSet) (i : Fin 6) : ℕ :=
  let count := directedCount s ((i.val + 1 : ℕ) : PitchClass12)
  if i = 5 then count / 2 else count

/-- The undirected interval class, including zero for unison. -/
def ic (x y : PitchClass12) : Fin 7 :=
  ⟨min (y - x).val (x - y).val, by revert x y; decide +kernel⟩

theorem ic_comm (x y : PitchClass12) : ic x y = ic y x := Fin.ext (min_comm ..)

@[simp] theorem ic_eq_zero : ∀ x y : PitchClass12, ic x y = 0 ↔ x = y := by decide +kernel

private theorem oriented_ic : ∀ (i : Fin 6) (x y : PitchClass12),
    (ic x y = i.succ ∧ (y - x).val ≤ 6) ↔ x + ((i.val + 1 : ℕ) : PitchClass12) = y := by
  decide +kernel

/-- Endpoints whose partner in the same set lies at most a tritone below them. -/
def intervalEndpoints (s : PcSet) (k : Fin 7) : PcSet :=
  s.filter fun y => ∃ x ∈ s, ic x y = k ∧ (y - x).val ≤ 6

theorem intervalEndpoints_eq (s : PcSet) (i : Fin 6) :
    intervalEndpoints s i.succ = s ∩ T ((i.val + 1 : ℕ) : PitchClass12) • s := by
  ext y
  simp only [intervalEndpoints, Finset.mem_filter, Finset.mem_inter, Finset.mem_smul_finset,
    oriented_ic, T_smul]

/-- A tritone contributes both endpoints. Each shorter class selects a unique orientation. -/
theorem intervalVector_ic (s : PcSet) (i : Fin 6) :
    intervalVector s i = (intervalEndpoints s i.succ).card / (if i = 5 then 2 else 1) := by
  rw [intervalEndpoints_eq]
  by_cases h : i = 5 <;> simp [intervalVector, directedCount, h]

/-- Each T/I transform preserves all six unordered interval counts. -/
theorem IntervalVectorInvariant (g : TI) (s : PcSet) : intervalVector (g • s) = intervalVector s := by
  funext i
  simp [intervalVector, directedCount_smul]

private theorem directedCount_compl_of_six (s : PcSet) (h : s.card = 6) (k : PitchClass12) :
    directedCount sᶜ k = directedCount s k := by
  have hc : T k • sᶜ = (T k • s)ᶜ := by
    change T k • (Finset.univ \ s) = Finset.univ \ (T k • s)
    rw [Finset.smul_finset_sdiff, Finset.smul_finset_univ]
  unfold directedCount
  rw [hc]
  have hd : sᶜ ∩ (T k • s)ᶜ = (s ∪ T k • s)ᶜ := by ext x; simp
  rw [hd, Finset.card_compl]
  have hu := Finset.card_union_add_card_inter s (T k • s)
  rw [Finset.card_smul_finset, h] at hu
  change 12 - (s ∪ T k • s).card = (s ∩ T k • s).card
  omega

/-- Every six-element set has the same interval vector as its complement. -/
theorem HexachordComplementTheorem (s : PcSet) (h : s.card = 6) :
    intervalVector s = intervalVector sᶜ := by
  funext i
  simp [intervalVector, directedCount_compl_of_six s h]

/-- The all-interval tetrachords 4-Z15 and 4-Z29 witness Z-relation. -/
theorem ZRelationExists : ∃ a b : PcSet, intervalVector a = intervalVector b ∧ ∀ g : TI, g • a ≠ b := by
  refine ⟨{0, 1, 4, 6}, {0, 1, 3, 7}, ?_, ?_⟩
  · funext i; revert i; decide +kernel
  · decide +kernel

theorem directed_tetrachords :
    let a : PcSet := {0,1,4,6}
    let b : PcSet := {0,1,3,7}
    (∀ k : PitchClass12, directedCount a k = (if k = 0 then 4 else if k = 6 then 2 else 1) ∧
      directedCount a k = directedCount b k) ∧ ∀ g : TI, g • a ≠ b := by
  constructor <;> decide +kernel

end Musiclib.Math.SetTheory
