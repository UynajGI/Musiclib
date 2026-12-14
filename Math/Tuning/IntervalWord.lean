import Math.Tuning.GeneratorSpectrum

namespace Musiclib.Math.Tuning.Scale

variable {k n m : ℕ} {s : Cyclic k n} {t : Cyclic k m}

def SameWord (s : Cyclic k n) (t : Cyclic k m) :=
  ∀ i < k, ∀ j < k, span s i 1 ≤ span s j 1 ↔ span t i 1 ≤ span t j 1

theorem SameWord.symm (h : SameWord s t) : SameWord t s :=
  fun i hi j hj ↦ (h i hi j hj).symm

theorem span_mod_start (s : Cyclic k n) (i r : ℕ) : span s (i % k) r = span s i r := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < k
    · rw [Nat.mod_eq_of_lt hi]
    have hk := s.positive
    let j := i - k
    have hj : i = j + k := by unfold j; omega
    have e := ih j (by omega)
    rw [hj, Nat.add_mod_right, e]
    unfold span
    rw [show j+k+r = j+r+k by omega, s.period, s.period]
    abel

theorem SameWord.le (h : SameWord s t) (i j : ℕ) :
    span s i 1 ≤ span s j 1 ↔ span t i 1 ≤ span t j 1 := by
  simpa only [span_mod_start] using
    h (i%k) (Nat.mod_lt _ s.positive) (j%k) (Nat.mod_lt _ s.positive)

theorem SameWord.equal (h : SameWord s t) (i j : ℕ) (e : span s i 1 = span s j 1) :
    span t i 1 = span t j 1 := le_antisymm ((h.le i j).mp e.le) ((h.le j i).mp e.ge)

theorem SameWord.uniform (h : SameWord s t) (hu : UniformSteps s) : UniformSteps t :=
  fun i ↦ h.equal i 0 (hu i)

theorem SameWord.myhill (h : SameWord s t) (hs : Myhill s) : Myhill t := by
  intro r hr hk
  obtain ⟨a,b,ab,⟨p,hp⟩,⟨q,hq⟩,steps⟩ := hs 1 (by decide) (by omega)
  let c := span t p 1
  let d := span t q 1
  have cd : c < d := lt_of_not_ge fun e ↦ by
    have := (h.le q p).mpr e
    omega
  have rel (i u : ℕ) : (b-a) * (span t i u - u*c) = (d-c) * (span s i u - u*a) := by
    induction u with
    | zero => simp [span]
    | succ u ih =>
      have add {N : ℕ} (y : Cyclic k N) : span y i (u+1) = span y i u + span y (i+u) 1 := by
        simp only [span, ← Nat.add_assoc]
        abel
      rw [add t, add s, Nat.cast_succ]
      rcases steps (i+u) with e | e
      · rw [show span t (i+u) 1 = c from h.equal _ _ (e.trans hp.symm), e]
        linarith only [ih]
      · rw [show span t (i+u) 1 = d from h.equal _ _ (e.trans hq.symm), e]
        linarith only [ih]
  have pos := sub_pos.mpr ab
  have eq (i j : ℕ) (e : span s i r = span s j r) : span t i r = span t j r := by
    have ee := rel i r
    rw [e, ← rel j r] at ee
    exact sub_left_inj.mp (mul_left_cancel₀ (ne_of_gt pos) ee)
  obtain ⟨x,y,xy,⟨i,hi⟩,⟨j,hj⟩,all⟩ := hs r hr hk
  have lt : span t i r < span t j r := by
    apply (mul_lt_mul_iff_right₀ pos).mp
    have e := (mul_lt_mul_iff_right₀ (sub_pos.mpr cd)).mpr (show span s i r < span s j r by omega)
    linarith only [e, rel i r, rel j r]
  refine ⟨_,_,lt,⟨i,rfl⟩,⟨j,rfl⟩,fun u ↦ ?_⟩
  exact (all u).imp (fun e ↦ eq u i (e.trans hi.symm)) (fun e ↦ eq u j (e.trans hj.symm))

theorem SameWord.myhill_iff (h : SameWord s t) : Myhill s ↔ Myhill t :=
  ⟨h.myhill, h.symm.myhill⟩

theorem SameWord.wellFormed_iff (h : SameWord s t) : WellFormed s ↔ WellFormed t := by
  by_cases hk : 2 ≤ k
  · rw [wellFormed_iff_uniform_or_myhill s hk, wellFormed_iff_uniform_or_myhill t hk]
    exact or_congr ⟨h.uniform, h.symm.uniform⟩ h.myhill_iff
  have one {N : ℕ} (y : Cyclic k N) : WellFormed y := by
    refine ⟨0,1,by simp,0,fun u hu ↦ ?_⟩
    obtain rfl : u = 0 := by omega
    simp
  exact iff_of_true (one s) (one t)

end Musiclib.Math.Tuning.Scale
