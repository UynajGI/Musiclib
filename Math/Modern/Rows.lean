import Math.Transformational.TotalSerialism
import Math.Tuning.FiveLimit

namespace Musiclib.Modern

variable {ι α β : Type*}

theorem marginal [Fintype ι] [DecidableEq α] (x : ι → α) (π : Equiv.Perm ι) (a : α) :
    (∑ i, if x (π i) = a then 1 else 0 : ℕ) = ∑ i, if x i = a then 1 else 0 :=
  Equiv.sum_comp π (fun i ↦ if x i = a then (1 : ℕ) else 0)

theorem marginal_iff [Fintype ι] [DecidableEq α] (x : ι → α) (hx : Function.Injective x)
    (f : ι → ι) :
    (∀ a, (∑ i, if x (f i) = a then 1 else 0 : ℕ) = ∑ i, if x i = a then 1 else 0) ↔
      Function.Bijective f := by
  constructor
  · intro h
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, rfl⟩
    intro j
    by_contra! he
    have zero : (∑ i, if x (f i) = x j then 1 else 0 : ℕ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ if_neg (hx.ne (he i))
    rw [h (x j)] at zero
    have bound := Finset.single_le_sum (f := fun i ↦ if x i = x j then (1 : ℕ) else 0)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [zero, if_pos rfl] at bound
    omega
  · intro h
    exact marginal x (Equiv.ofBijective f h)

theorem pairing {x : ι → α} {y : ι → β} (hx : Function.Injective x)
    (hy : Function.Injective y) (π ρ : Equiv.Perm ι) :
    (∀ i, ∃ j, x (π i) = x j ∧ y (ρ i) = y j) ↔ π = ρ := by
  constructor
  · intro h
    ext i
    obtain ⟨j, a, b⟩ := h i
    exact (hx a).trans (hy b).symm
  · rintro rfl i
    exact ⟨π i, rfl, rfl⟩

theorem crossed : ¬ ∃ j : Fin 2, (0 : Fin 2) = j ∧ Fin.revPerm (0 : Fin 2) = j := by
  decide

def blocks (b : ι → α) : Subgroup (Equiv.Perm ι) where
  carrier := {π | ∀ i j, b (π i) = b (π j) ↔ b i = b j}
  one_mem' := fun _ _ ↦ Iff.rfl
  mul_mem' := by
    intro π ρ h k i j
    exact (h (ρ i) (ρ j)).trans (k i j)
  inv_mem' := by
    intro π h i j
    simpa using (h (π.symm i) (π.symm j)).symm

def reblock (b : ι → α) (π : blocks b) (x : ι → β) (i : ι) := x (π.val.symm i)

theorem reblock_comp (b : ι → α) (π ρ : blocks b) (x : ι → β) :
    reblock b π (reblock b ρ x) = reblock b (π * ρ) x := rfl

@[instance_reducible] def blockAction (b : ι → α) : MulAction (blocks b) (ι → β) where
  smul := reblock b
  one_smul _ := rfl
  mul_smul π ρ x := (reblock_comp b π ρ x).symm

open Musiclib.Transformational.Serialism Musiclib.Math.SetTheory in
theorem reblock_forms (b : Fin 12 → α) (π : blocks b) (x : ToneRow) (i : Fin 12) :
    reblock b π (transform P x) i = reblock b π x i ∧
    reblock b π (transform I x) i = -reblock b π x i ∧
    reblock b π (transform R x) i = x (π.val.symm i).rev ∧
    reblock b π (transform RI x) i = -x (π.val.symm i).rev :=
  forms x (π.val.symm i)

theorem same_block (b : ι → α) (π : blocks b) (i j : ι) :
    reblock b π b i = reblock b π b j ↔ b i = b j :=
  (π⁻¹ : blocks b).property i j

theorem two_blocks :
    Fin.revPerm ∈ blocks (fun i : Fin 4 ↦ i.val / 2) ∧
    Equiv.swap (1 : Fin 4) 2 ∉ blocks (fun i : Fin 4 ↦ i.val / 2) := by
  refine ⟨?_, ?_⟩
  · change ∀ i j : Fin 4,
      (Fin.revPerm i).val / 2 = (Fin.revPerm j).val / 2 ↔ i.val / 2 = j.val / 2
    decide +kernel
  · change ¬ ∀ i j : Fin 4,
      (Equiv.swap (1 : Fin 4) 2 i).val / 2 = (Equiv.swap 1 2 j).val / 2 ↔ i.val / 2 = j.val / 2
    decide +kernel

variable {n m : ℕ}

def rotate (a : ZMod n) (x : ZMod n → α) (i : ZMod n) := x (i + a)

theorem compose (a b : ZMod n) (x : ZMod n → α) :
    rotate a (rotate b x) = rotate (a + b) x := by
  funext i
  simp only [rotate, add_assoc]

@[instance_reducible] def rotationAction (n : ℕ) : AddAction (ZMod n) (ZMod n → α) where
  vadd := rotate
  zero_vadd x := by change rotate 0 x = x; funext i; simp [rotate]
  add_vadd a b x := (compose a b x).symm

theorem reflect (a c : ZMod n) (x : ZMod n → α) (i : ZMod n) :
    rotate a (fun j ↦ x (c - j)) (c - i) = rotate (-a) x i := by
  unfold rotate
  congr 1
  abel

def period (n d : ℕ) := n / n.gcd d

theorem returns [NeZero n] (d k : ℕ) :
    k • (d : ZMod n) = 0 ↔ period n d ∣ k := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  have e : addOrderOf (d : ZMod n) = period n d := by
    simpa [period, Nat.gcd_comm] using ZMod.addOrderOf_coe d (NeZero.ne n)
  rw [e]

theorem first [NeZero n] (d : ℕ) :
    IsLeast {k : ℕ | 0 < k ∧ k • (d : ZMod n) = 0} (period n d) := by
  have hp : 0 < period n d := Nat.div_pos
    (Nat.gcd_le_left d (NeZero.pos n)) (Nat.gcd_pos_of_pos_left d (NeZero.pos n))
  exact ⟨⟨hp, (returns d _).2 dvd_rfl⟩, fun k h ↦ Nat.le_of_dvd h.1 ((returns d k).1 h.2)⟩

theorem sync [NeZero n] [NeZero m] (d e k : ℕ) :
    (k • (d : ZMod n) = 0 ∧ k • (e : ZMod m) = 0) ↔
      Nat.lcm (period n d) (period m e) ∣ k := by
  rw [returns, returns]
  exact ⟨fun h ↦ Nat.lcm_dvd h.1 h.2,
    fun h ↦ ⟨dvd_trans (Nat.dvd_lcm_left _ _) h, dvd_trans (Nat.dvd_lcm_right _ _) h⟩⟩

theorem first_sync [NeZero n] [NeZero m] (d e : ℕ) :
    IsLeast {k : ℕ | 0 < k ∧ k • (d : ZMod n) = 0 ∧ k • (e : ZMod m) = 0}
      (Nat.lcm (period n d) (period m e)) := by
  have pos := Nat.lcm_pos (first (n := n) d).1.1 (first (n := m) e).1.1
  exact ⟨⟨pos, (sync d e _).mpr dvd_rfl⟩, fun k h ↦ Nat.le_of_dvd h.1 ((sync d e k).mp h.2)⟩

theorem clapping : period 12 1 = 12 ∧ period 12 0 = 1 := by decide

theorem interlock : IsLeast {k : ℕ | 0 < k ∧ k • (2 : ZMod 12) = 0 ∧ k • (1 : ZMod 8) = 0}
    24 := by
  have h : Nat.lcm (period 12 2) (period 8 1) = 24 := by decide +kernel
  rw [← h]
  exact first_sync (n := 12) (m := 8) 2 1

end Musiclib.Modern
