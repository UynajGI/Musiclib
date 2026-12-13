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

structure Daughter (m : Mother) where
  ascent : List ℕ
  descent : List ℕ
  ascending : derived m ascent
  descending : derived m descent
  fromSa : ascent.head? = some 0
  toSa : descent.getLast? = some 0

def mothers (up down : List ℕ) := Finset.univ.filter fun m ↦
  up.head? = some 0 ∧ down.getLast? = some 0 ∧
    (up ++ down).all (fun x ↦ decide (x ∈ scale m)) = true

theorem mothers_iff (m : Mother) (up down : List ℕ) :
    m ∈ mothers up down ↔ ∃ d : Daughter m, d.ascent = up ∧ d.descent = down := by
  simp only [mothers, Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true,
    decide_eq_true_eq, List.forall_mem_append]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨up,down,c,d,a,b⟩,rfl,rfl⟩
  · rintro ⟨d,rfl,rfl⟩
    exact ⟨d.fromSa,d.toSa,d.ascending,d.descending⟩

theorem missing_ma (p q : PairChoice) (m : Mother) :
    m ∈ mothers [0,7] [7,0] ∧ m ∉ mothers [] [7,0] ∧
    (p,false,q) ∈ mothers [0,5,7] [7,0] ∧ (p,true,q) ∉ mothers [0,5,7] [7,0] := by
  have a := q.val.1.isLt
  have b := q.val.2.isLt
  have c := p.val.1.isLt
  have d := p.val.2.isLt
  simp [mothers, scale]
  omega

abbrev Glide := {f : ℝ → ℝ // Continuous f ∧ ∀ t, 0 < f t}

def same (S : Set ℝ) (f g : Glide) := Set.EqOn f.val g.val S

theorem skeleton (S : Set ℝ) : Equivalence (same S) :=
  ⟨fun _ _ _ ↦ rfl, fun h _ ht ↦ (h ht).symm, fun h k _ ht ↦ (h ht).trans (k ht)⟩

noncomputable def adorn (f : Glide) (u : C(ℝ, ℝ)) : Glide :=
  ⟨fun t ↦ f.val t * Real.exp (u t), f.property.1.mul (Real.continuous_exp.comp u.continuous),
    fun t ↦ mul_pos (f.property.2 t) (Real.exp_pos _)⟩

theorem adorn_iff (S : Set ℝ) (f : Glide) (u : C(ℝ, ℝ)) :
    same S (adorn f u) f ↔ ∀ t ∈ S, u t = 0 := by
  constructor
  · intro h t ht
    apply Real.exp_injective
    rw [Real.exp_zero]
    apply mul_left_cancel₀ (f.property.2 t).ne.symm
    rw [mul_one]
    exact h ht
  · intro h t ht
    change f.val t * Real.exp (u t) = f.val t
    rw [h t ht, Real.exp_zero, mul_one]

theorem adorn_twice (f : Glide) (u v : C(ℝ, ℝ)) :
    adorn (adorn f u) v = adorn f ⟨fun t ↦ u t + v t, u.continuous.add v.continuous⟩ := by
  apply Subtype.ext
  funext t
  change f.val t * Real.exp (u t) * Real.exp (v t) = f.val t * Real.exp (u t + v t)
  rw [Real.exp_add, mul_assoc]

theorem interior (f : Glide) : ∃ g : Glide, same {0,1} g f ∧ f.val (1/2) < g.val (1/2) := by
  let u : C(ℝ, ℝ) := ⟨fun t ↦ t * (1-t), continuous_id.mul (continuous_const.sub continuous_id)⟩
  refine ⟨adorn f u, (adorn_iff _ _ _).mpr ?_, ?_⟩
  · intro t ht
    rcases (show t = 0 ∨ t = 1 by simpa using ht) with rfl | rfl <;> norm_num [u]
  · apply lt_mul_of_one_lt_right (f.property.2 _)
    apply Real.one_lt_exp_iff.mpr
    norm_num [u]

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
    have ht : a + t ≡ a + 0 [MOD m] := by simpa using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a ht)
  · intro h
    have ht : t ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr h
    have h' : t + a ≡ 0 + a [MOD m] := ht.add_right a
    simpa [Nat.add_comm] using h'


theorem last_attack : period [4,2,2] 4 ∣ 32 ∧ ¬ period [4,2,2] 4 ∣ 31 := by decide

structure Grouping where
  groups : List (ℕ × ℕ)
  nonempty : groups ≠ []
  positive : ∀ g ∈ groups, 0 < g.1 ∧ 0 < g.2

def Grouping.size (g : Grouping) := (g.groups.map fun x ↦ x.1 * x.2).sum

theorem Grouping.size_pos (g : Grouping) : 0 < g.size := by
  have h := g.nonempty
  have hp := g.positive
  unfold size
  cases e : g.groups with
  | nil => exact False.elim (h e)
  | cons x xs =>
    obtain ⟨hx, hy⟩ := hp x (by simp [e])
    exact Nat.add_pos_left (Nat.mul_pos hx hy) _

theorem Grouping.uniform (g : Grouping) (k : ℕ) (h : ∀ x ∈ g.groups, x.2 = k) :
    g.size = period (g.groups.map Prod.fst) k := by
  unfold size period
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun x hx ↦ by simp [h x hx])

def Grouping.lands (g : Grouping) (start offset target : ℕ) :=
  (start + offset) % g.size = target % g.size

theorem Grouping.lands_iff (g : Grouping) (start offset target : ℕ) :
    g.lands start offset target ↔
      (g.size : ℤ) ∣ (target : ℤ) - (start + (offset : ℤ)) := by
  change start + offset ≡ target [MOD g.size] ↔ _
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Nat.cast_add]

theorem Grouping.reaches (g : Grouping) (start target : ℕ) :
    ∃ d < g.size, g.lands start d target := by
  let d := (target + g.size - start % g.size) % g.size
  refine ⟨d, Nat.mod_lt _ g.size_pos, ?_⟩
  have h := Nat.mod_lt start g.size_pos
  unfold lands d
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  rw [show start % g.size + (target + g.size - start % g.size) = target + g.size by omega,
    Nat.add_mod_right]

def mixedGrouping : Grouping := ⟨[(4,4),(2,3),(2,4)],by decide,by decide⟩

theorem offset_example : mixedGrouping.size = 30 ∧ mixedGrouping.lands 2 28 0 ∧
    ¬ mixedGrouping.lands 2 29 0 ∧ mixedGrouping.lands 2 29 1 := by
  unfold Grouping.lands
  decide

end Musiclib.Global.Carnatic
