import Math.Tuning.Myhill

namespace Musiclib.Math.Tuning.Scale

variable {k n : ℕ} [NeZero k] [NeZero n]

def delta (a b : ZMod k) := (b - a).val

abbrev Around (a b c : ZMod k) := 0 < delta a b ∧ delta a b < delta a c

abbrev Embeds (σ : ZMod k → ZMod n) :=
  (∀ a b, σ a = σ b → a = b) ∧ ∀ a b c, Around a b c ↔ Around (σ a) (σ b) (σ c)

variable (σ : ZMod k → ZMod n) (u : ZMod k)

def offset (i : ℕ) := delta (σ u) (σ (u + i))

theorem offset_lt (h : Embeds σ) (i j : ℕ) (lt : i % k < j % k) :
    offset σ u i < offset σ u j := by
  have e (r : ℕ) : delta u (u + r) = r % k := by simp [delta, ZMod.val_natCast]
  by_cases hi : i % k = 0
  · have ei : (i : ZMod k) = 0 := (ZMod.val_eq_zero _).mp (by rwa [ZMod.val_natCast])
    have hj : (j : ZMod k) ≠ 0 := by
      intro he
      have t := (ZMod.val_eq_zero _).mpr he
      rw [ZMod.val_natCast] at t
      omega
    simp only [offset, delta, ei, add_zero, sub_self, ZMod.val_zero]
    apply Nat.pos_of_ne_zero
    intro hz
    have eq := h.1 _ _ (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
    exact hj (add_left_cancel (eq.trans (add_zero u).symm))
  have ht : Around u (u + i) (u + j) := by
    rw [Around, e, e]
    exact ⟨Nat.pos_of_ne_zero hi, lt⟩
  exact ((h.2 _ _ _).mp ht).2

def liftedPitch (i : ℕ) : ℤ := (σ u).val + (offset σ u i : ℤ) + (i / k : ℕ) * (n : ℤ)

def lift (h : Embeds σ) : Cyclic k n where
  positive := NeZero.pos k
  pitch := liftedPitch σ u
  increasing := by
    intro i j hij
    unfold liftedPitch
    have le : i / k ≤ j / k := Nat.div_le_div_right hij.le
    rcases le.eq_or_lt with e | e
    · have hi := Nat.mod_add_div i k
      have hj := Nat.mod_add_div j k
      rw [e] at hi ⊢
      have := offset_lt σ u h i j (by omega)
      omega
    · have hn := Nat.mul_le_mul_right n (show i / k + 1 ≤ j / k from e)
      have ht : ((i / k : ℕ) : ℤ) * n + n ≤ ((j / k : ℕ) : ℤ) * n := by
        rw [Nat.add_mul, Nat.one_mul] at hn
        exact_mod_cast hn
      have ho : offset σ u i < n := ZMod.val_lt _
      omega
  period := by
    intro i
    simp only [liftedPitch, offset, Nat.add_div_right _ (NeZero.pos k), Nat.cast_add,
      Nat.cast_one, ZMod.natCast_self, add_zero]
    ring

def Projects (s : Cyclic k n) := ∀ j : ℕ, (s.pitch j : ZMod n) = σ (u + j)

theorem projects_lift (h : Embeds σ) : Projects σ u (lift σ u h) := by
  intro j
  simp [lift, liftedPitch, offset, delta] <;> abel

theorem projected_span (s : Cyclic k n) (h : Projects σ u s) (j i : ℕ) (hi : i < k) :
    (delta (σ (u + j)) (σ (u + j + i)) : ℤ) = span s j i := by
  obtain ⟨lo, top⟩ := span_range s j i hi.le
  have nonneg : 0 ≤ span s j i := by omega
  have lt : (span s j i).toNat < n := by omega
  have eq : ((span s j i).toNat : ZMod n) = σ (u + j + i) - σ (u + j) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, span, Int.cast_sub, h (j+i), h j,
      Nat.cast_add, add_assoc]
  rw [delta, ← eq, ZMod.val_natCast_of_lt lt, Int.toNat_of_nonneg nonneg]

def spectrum (i : ℕ) : Set ℤ := Set.range fun v ↦ (delta (σ v) (σ (v + i)) : ℤ)

theorem spectrum_eq (s : Cyclic k n) (h : Projects σ u s) (i : ℕ) (hi : i < k) :
    spectrum σ i = Set.range (fun j ↦ span s j i) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(v-u).val, ?_⟩
    change span s (v-u).val i = _
    rw [← projected_span σ u s h _ i hi, ZMod.natCast_zmod_val,
      show u + (v-u) = v by abel]
  · rintro ⟨j, rfl⟩
    exact ⟨u+j, projected_span σ u s h j i hi⟩

theorem projects_of_period (s : Cyclic k n)
    (h : ∀ j : Fin k, (s.pitch j.val : ZMod n) = σ (u + j.val)) : Projects σ u s := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < k
    · exact h ⟨j,hj⟩
    have hk := NeZero.pos k
    have eq := ih (j-k) (by omega)
    calc
      (s.pitch j : ZMod n) = s.pitch (j-k+k) := by rw [Nat.sub_add_cancel (by omega)]
      _ = σ (u + ↑(j-k+k : ℕ)) := by simp [s.period, eq]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]

def modFour (x : ZMod 2) : ZMod 4 := x.val
def modSix (x : ZMod 3) : ZMod 6 := x.val

theorem original_examples :
    Embeds modFour ∧ Projects modFour 0 unequalPair ∧
    Embeds modSix ∧ Projects modSix 0 threeSix ∧
    (∀ i < 2, spectrum modFour i = Set.range fun j ↦ span unequalPair j i) ∧
    (∀ i < 3, spectrum modSix i = Set.range fun j ↦ span threeSix j i) := by
  have hp := projects_of_period modFour 0 unequalPair (by decide +kernel)
  have hq := projects_of_period modSix 0 threeSix (by decide +kernel)
  exact ⟨by unfold Embeds Around; decide +kernel, hp, by unfold Embeds Around; decide +kernel,
    hq, spectrum_eq _ _ _ hp, spectrum_eq _ _ _ hq⟩

end Musiclib.Math.Tuning.Scale
