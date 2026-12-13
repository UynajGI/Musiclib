import Math.Transformational.TotalSerialism
import Math.Tuning.FiveLimit

namespace Musiclib.Modern

variable {ι α β : Type*}

theorem marginal [Fintype ι] [DecidableEq α] (x : ι → α) (π : Equiv.Perm ι) (a : α) :
    (∑ i, if x (π i) = a then 1 else 0 : ℕ) = ∑ i, if x i = a then 1 else 0 :=
  Equiv.sum_comp π (fun i ↦ if x i = a then (1 : ℕ) else 0)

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

variable {n m : ℕ}

def rotate (a : ZMod n) (x : ZMod n → α) (i : ZMod n) := x (i + a)

theorem compose (a b : ZMod n) (x : ZMod n → α) :
    rotate a (rotate b x) = rotate (a + b) x := by
  funext i
  simp only [rotate, add_assoc]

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

theorem clapping : period 12 1 = 12 ∧ period 12 0 = 1 := by decide

end Musiclib.Modern
