import Math.Global.Indian
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Musiclib.Global.Carnatic

abbrev PairChoice := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev Mother := PairChoice × Bool × PairChoice

def scale (m : Mother) : List ℕ :=
  [0, m.1.val.1.val + 1, m.1.val.2.val + 1, if m.2.1 then 6 else 5, 7,
    m.2.2.val.1.val + 8, m.2.2.val.2.val + 8]

theorem exhaustive (r g a d n : ℕ) :
    (∃ m, scale m = [0,r,g,a,7,d,n]) ↔
    1 ≤ r ∧ r < g ∧ g ≤ 4 ∧ (a = 5 ∨ a = 6) ∧ 8 ≤ d ∧ d < n ∧ n ≤ 11 := by
  constructor
  · rintro ⟨⟨⟨⟨i,j⟩,h⟩,b,⟨⟨k,l⟩,e⟩⟩,eq⟩
    change i < j at h
    change k < l at e
    cases b <;> simp [scale] at eq <;> omega
  · rintro ⟨hr, hg, gu, ha, hd, hn, nu⟩
    let p : PairChoice := ⟨(⟨r-1, by omega⟩, ⟨g-1, by omega⟩), by
      change r - 1 < g - 1; omega⟩
    let q : PairChoice := ⟨(⟨d-8, by omega⟩, ⟨n-8, by omega⟩), by
      change d - 8 < n - 8; omega⟩
    refine ⟨(p, decide (a = 6), q), ?_⟩
    rcases ha with rfl | rfl <;> simp [scale, p, q, Nat.sub_add_cancel hr,
      Nat.sub_add_cancel hd, Nat.sub_add_cancel (show 1 ≤ g by omega),
      Nat.sub_add_cancel (show 8 ≤ n by omega)]

theorem distinct : Function.Injective scale := by
  rintro ⟨p,b,q⟩ ⟨u,c,v⟩ h
  cases b <;> cases c <;> simp [scale] at h
  all_goals
    obtain ⟨a,e,f,g⟩ := h
    have hp : p = u := Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext e))
    have hq : q = v := Subtype.ext (Prod.ext (Fin.ext f) (Fin.ext g))
    simp [hp, hq]

theorem count : Fintype.card Mother = 72 ∧ (Finset.univ.image scale).card = 72 := by
  rw [Finset.card_image_of_injective _ distinct, Finset.card_univ]
  have six : Fintype.card PairChoice = 6 := by decide +kernel
  simp [Mother, Fintype.card_prod, six]

def spelling : Fin 16 → Fin 12 := ![0,1,2,3,2,3,4,5,6,7,8,9,10,9,10,11]

theorem fibers : ∀ i : Fin 12, (Finset.univ.filter fun x ↦ spelling x = i).card =
    if i ∈ ([2,3,9,10] : List (Fin 12)) then 2 else 1 := by decide +kernel

def derived (m : Mother) (xs : List ℕ) := ∀ x ∈ xs, x ∈ scale m

theorem omission (p q : PairChoice) :
    derived (p,false,q) [0,7,0] ∧ derived (p,true,q) [0,7,0] ∧
    scale (p,false,q) ≠ scale (p,true,q) := by
  refine ⟨?_, ?_, fun h ↦ (by decide : false ≠ true) (congrArg (fun m ↦ m.2.1) (distinct h))⟩
  all_goals simp [derived, scale]

abbrev Glide := {f : ℝ → ℝ // Continuous f ∧ ∀ t, 0 < f t}

def same (S : Set ℝ) (f g : Glide) := Set.EqOn f.val g.val S

theorem skeleton (S : Set ℝ) : Equivalence (same S) :=
  ⟨fun _ _ _ ↦ rfl, fun h _ ht ↦ (h ht).symm, fun h k _ ht ↦ (h ht).trans (k ht)⟩

theorem slide : ∃ f g : Glide, same {0,1} f g ∧ f.val 2 ≠ g.val 2 := by
  refine ⟨⟨fun _ ↦ 1, continuous_const, fun _ ↦ zero_lt_one⟩,
    ⟨fun t ↦ 1 + (t * (1-t))^2,
      continuous_const.add ((continuous_id.mul (continuous_const.sub continuous_id)).pow 2),
      fun t ↦ by positivity⟩, ?_, ?_⟩
  · intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> norm_num
  · norm_num

def period (groups : List ℕ) (k : ℕ) := (groups.map (· * k)).sum

theorem subdivision (gs : List ℕ) (k : ℕ) : period gs k = gs.sum * k := by
  unfold period
  induction gs with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

theorem return_iff (before after : List ℕ) (k t : ℕ) :
    period before k + t ≡ period before k [MOD period (before ++ after) k] ↔
    (before.sum + after.sum) * k ∣ t := by
  rw [subdivision, subdivision, List.sum_append]
  let a := before.sum * k
  let m := (before.sum + after.sum) * k
  change a + t ≡ a [MOD m] ↔ m ∣ t
  constructor
  · intro h
    have h' : t + a ≡ 0 + a [MOD m] := by simpa [Nat.add_comm] using h
    have ht : t ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel h'
    exact Nat.modEq_zero_iff_dvd.mp ht
  · intro h
    have ht : t ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr h
    have h' : t + a ≡ 0 + a [MOD m] := ht.add_right a
    simpa [Nat.add_comm] using h'


theorem last_attack : period [4,2,2] 4 ∣ 32 ∧ ¬ period [4,2,2] 4 ∣ 31 := by decide

end Musiclib.Global.Carnatic
