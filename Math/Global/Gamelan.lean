import Math.Acoustics.Sethares
import Core.Pitch
import Mathlib.Data.Fin.VecNotation

/-! # 非均分音阶、非谐波音色与逐拍互锁

音分表为示例配置，实际乐队可替换音高和拉伸系数。互锁证明对任意循环长度和目标曲调成立。
-/

namespace Musiclib.Global.Gamelan
open Musiclib.Acoustics Musiclib.Core

structure Tuning (n : ℕ) where
  cents : Fin n → ℕ
  ordered : ∀ i j, i < j → cents i < cents j
  within : ∀ i, cents i < 1200

/-- Ellis (1885)，DaMuSc M0404，累计相邻音分。-/
def slendro : Tuning 5 := ⟨![0,228,484,728,960],by decide +kernel,by decide⟩
/-- Ellis (1885)，DaMuSc M0408，累计相邻音分。-/
def pelog : Tuning 7 := ⟨![0,137,446,575,687,820,1098],by decide +kernel,by decide⟩

def gaps {n : ℕ} (s : Tuning n) :=
  let xs := List.ofFn s.cents
  List.zipWith (fun x y ↦ y - x) xs (xs.tail ++ [1200])

theorem measured_steps : gaps slendro = [228,256,244,232,240] ∧
    gaps pelog = [137,309,129,112,133,278,102] := by decide +kernel

theorem unequal_steps : slendro.cents 1 * 2 ≠ slendro.cents 2 ∧
    pelog.cents 1 * 2 ≠ pelog.cents 2 := by decide

noncomputable def tone {n k : ℕ} (s : Tuning n) (i : Fin n) (f : Frequency) (γ : ℝ)
    (amp : Fin (k+1) → Amplitude) : Spectrum :=
  stretchedSpectrum ⟨f.val * 2 ^ ((s.cents i : ℝ) / 1200),
    mul_pos f.2 (Real.rpow_pos_of_pos (by norm_num) _)⟩ γ amp

noncomputable def sonority {n k : ℕ} (s : Tuning n) (i j : Fin n) (f : Frequency) (γ : ℝ)
    (amp : Fin (k+1) → Amplitude) (B : Band) : ℝ :=
  total B (tone s i f γ amp) (tone s j f γ amp)

variable {n : ℕ} [NeZero n] {α : Type}

abbrev Part (n : ℕ) [NeZero n] (α : Type) := ZMod n → Option α

def polos (mask : ZMod n → Bool) (melody : Part n α) : Part n α :=
  fun i ↦ if mask i then melody i else none

def sangsih (mask : ZMod n → Bool) (melody : Part n α) : Part n α :=
  fun i ↦ if mask i then none else melody i

def Complementary (p q target : Part n α) := ∀ i,
  (p i = none ∨ q i = none) ∧ (p i <|> q i) = target i

theorem kotekan (mask : ZMod n → Bool) (melody : Part n α) :
    Complementary (polos mask melody) (sangsih mask melody) melody := by
  intro i
  cases h : mask i <;> cases e : melody i <;> simp [polos,sangsih,h,e]

theorem pulse_iff {p q target : Part n α} (h : Complementary p q target) (i : ZMod n) (a : α) :
    target i = some a ↔ (p i = some a ∧ q i = none) ∨ (p i = none ∧ q i = some a) := by
  obtain ⟨e,r⟩ := h i
  rw [← r]
  rcases e with hp|hq
  · simp [hp]
  · cases hpi : p i <;> simp [hq]

def Splits (p q target : Part n α) (mask : ZMod n → Bool) :=
  polos mask target = p ∧ sangsih mask target = q

theorem splits_iff {p q target : Part n α} (h : Complementary p q target)
    (mask : ZMod n → Bool) :
    Splits p q target mask ↔ ∀ i, target i ≠ none → mask i = (p i).isSome := by
  constructor
  · rintro ⟨rfl, rfl⟩ i hi
    cases hm : mask i <;> cases ht : target i <;> simp_all [polos]
  · intro hm
    have atIndex (i : ZMod n) : polos mask target i = p i ∧ sangsih mask target i = q i := by
      have e := h i
      have m := hm i
      cases ep : p i <;> cases eq : q i <;> cases et : target i <;> cases em : mask i <;>
        simp [polos, sangsih, ep, eq, et, em] at e m ⊢ <;> grind
    exact ⟨funext fun i ↦ (atIndex i).1, funext fun i ↦ (atIndex i).2⟩

theorem complementary_iff (p q target : Part n α) :
    Complementary p q target ↔ ∃ mask, Splits p q target mask := by
  constructor
  · intro h
    exact ⟨fun i ↦ (p i).isSome, (splits_iff h _).mpr (fun _ _ ↦ rfl)⟩
  · rintro ⟨m, rfl, rfl⟩
    exact kotekan m target

noncomputable def restChoices {p q target : Part n α} (h : Complementary p q target) :
    {m // Splits p q target m} ≃ ({i // target i = none} → Bool) := by
  classical
  refine {
    toFun := fun m i ↦ m.val i.val
    invFun := fun f ↦ ⟨fun i ↦ if e : target i = none then f ⟨i, e⟩ else (p i).isSome,
      (splits_iff h _).mpr (fun i hi ↦ by simp [hi])⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro m
    apply Subtype.ext
    funext i
    by_cases e : target i = none
    · simp [e]
    · simp [e, (splits_iff h m.val).mp m.property i e]
  · intro f
    funext i
    simp [i.property]

theorem split_count {p q target : Part n α} (h : Complementary p q target) :
    Nat.card {m // Splits p q target m} = 2 ^ Nat.card {i // target i = none} := by
  classical
  rw [Nat.card_congr (restChoices h)]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun]

end Musiclib.Global.Gamelan
