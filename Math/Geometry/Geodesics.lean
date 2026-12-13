import Math.Geometry.VoiceLeading

/-! # Geodesics between unordered chords -/

namespace Musiclib.Math.Geometry.VoiceLeading
open scoped ENNReal
noncomputable section

abbrev Cover (n : ℕ) (p : ℝ≥0∞) := PiLp p (fun _ : Fin n ↦ ℝ)

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def project (a : Cover n p) : Chord n p := chord (pitchClasses p a.ofLp)

omit [Fact (1 ≤ p)] in
theorem project_surjective : Function.Surjective (project : Cover n p → Chord n p) := by
  intro q
  induction q using Quotient.inductionOn with | _ x =>
    have up (i : Fin n) : ∃ a : ℝ, (a : AddCircle (12:ℝ)) = x i := by
      obtain ⟨a⟩ := x i; exact ⟨a,rfl⟩
    choose f hf using up
    refine ⟨WithLp.toLp p f, ?_⟩
    apply congrArg chord
    exact congrArg (WithLp.toLp p) (funext hf)

private theorem project_le (hp : p = ∞ ∨ 0 < p.toReal) (a b : Cover n p) :
    chordDist hp (project a) (project b) ≤ dist a b := by
  calc
    _ ≤ liftCost p a.ofLp b.ofLp (Equiv.refl _) 0 := (attained_cost hp a.ofLp b.ofLp).2 _ _
    _ = _ := by simp [liftCost]

private theorem octave_class (v : ℝ) (k : ℤ) : ((v+12*k : ℝ) : AddCircle (12 : ℝ)) = v := by
  have hz : ((12*(k:ℝ) : ℝ) : AddCircle (12:ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k,by rw [zsmul_eq_mul, mul_comm]⟩
  rw [AddCircle.coe_add, hz, add_zero]

private theorem optimal_lifts (hp : p = ∞ ∨ 0 < p.toReal) (x y : Chord n p) :
    ∃ a b : Cover n p, project a = x ∧ project b = y ∧ dist a b = chordDist hp x y := by
  obtain ⟨a,rfl⟩ := project_surjective x
  obtain ⟨u,rfl⟩ := project_surjective y
  obtain ⟨e,k,hd⟩ := (attained_cost hp a.ofLp u.ofLp).1
  let b : Cover n p := WithLp.toLp p (fun i ↦ u (e i) + 12 * (k (e i) : ℝ))
  refine ⟨a,b,rfl,?_,hd.symm⟩
  apply Eq.symm
  apply Quotient.sound
  refine ⟨e,?_⟩
  exact congrArg (WithLp.toLp p) (funext (fun i ↦ octave_class (u (e i)) (k (e i))))

private def line (a b : Cover n p) (t : ℝ) := a + t • (b-a)

private theorem line_dist (a b : Cover n p) (s t : ℝ) :
    dist (line a b s) (line a b t) = |s-t| * dist a b := by
  have diff : line a b s - line a b t = (s-t) • (b-a) := by rw [sub_smul]; unfold line; abel
  rw [dist_eq_norm, diff, norm_smul, Real.norm_eq_abs, dist_comm a b, dist_eq_norm]

/-- A straight segment between optimal lifts projects to a constant-speed shortest path. -/
theorem geodesic_for (hp : p = ∞ ∨ 0 < p.toReal) (x y : Chord n p) :
    ∃ γ : Set.Icc (0:ℝ) 1 → Chord n p, γ ⟨0,by norm_num⟩ = x ∧ γ ⟨1,by norm_num⟩ = y ∧
      ∀ s t, chordDist hp (γ s) (γ t) = |s.val-t.val| * chordDist hp x y := by
  obtain ⟨a,b,ha,hb,hd⟩ := optimal_lifts hp x y
  let Γ (t : ℝ) := project (line a b t)
  have h0 : Γ 0 = x := by simpa [Γ,line] using ha
  have h1 : Γ 1 = y := by simpa [Γ,line] using hb
  have upper (s t : ℝ) : chordDist hp (Γ s) (Γ t) ≤ |s-t| * chordDist hp x y := by
    simpa only [line_dist,hd] using project_le hp (line a b s) (line a b t)
  let : MetricSpace (Chord n p) := metricFor hp
  have d (u v : Chord n p) : dist u v = chordDist hp u v := rfl
  have ordered (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      chordDist hp (Γ s) (Γ t) = (t-s)*chordDist hp x y := by
    have h0s := upper 0 s
    have hst' := upper s t
    have ht1 := upper t 1
    rw [h0, zero_sub, abs_neg, abs_of_nonneg hs] at h0s
    rw [h1, abs_of_nonpos (sub_nonpos.mpr ht)] at ht1
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hst'
    have tri := dist_triangle x (Γ s) y
    have tri' := dist_triangle (Γ s) (Γ t) y
    simp only [d] at tri tri'
    apply le_antisymm <;> nlinarith
  refine ⟨fun t ↦ Γ t.val, h0, h1,?_⟩
  intro s t
  rcases le_total s.val t.val with h | h
  · rw [ordered _ _ s.property.1 h t.property.2, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [← d, dist_comm, d, ordered _ _ t.property.1 h s.property.2,
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem geodesic (hp : 0 < p.toReal) (x y : Chord n p) :
    ∃ γ : Set.Icc (0:ℝ) 1 → Chord n p, γ ⟨0,by norm_num⟩ = x ∧ γ ⟨1,by norm_num⟩ = y ∧
      ∀ s t, distance hp (γ s) (γ t) = |s.val-t.val| * distance hp x y :=
  geodesic_for (.inr hp) x y

theorem max_geodesic (x y : Chord n ∞) :
    ∃ γ : Set.Icc (0:ℝ) 1 → Chord n ∞, γ ⟨0,by norm_num⟩ = x ∧ γ ⟨1,by norm_num⟩ = y ∧
      ∀ s t, chordDist (.inl rfl) (γ s) (γ t) = |s.val-t.val| * chordDist (.inl rfl) x y :=
  geodesic_for (.inl rfl) x y

end
end Musiclib.Math.Geometry.VoiceLeading
