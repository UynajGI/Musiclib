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

def single (a : ℝ) : Chord 1 ∞ := chord (pitchClasses ∞ (fun _ ↦ a))

theorem single_dist {a b : ℝ} (h : |a-b| ≤ 6) :
    chordDist (.inl rfl) (single a) (single b) = |a-b| := by
  let x : Voicing 1 ∞ := pitchClasses ∞ (fun _ ↦ a)
  let y : Voicing 1 ∞ := pitchClasses ∞ (fun _ ↦ b)
  have eq : dist (a : AddCircle (12 : ℝ)) b = |a-b| := by
    rw [dist_eq_norm_sub, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num)).mpr (by norm_num; exact h)
  change dist x (reorder (matching x y) y) = _
  apply le_antisymm
  · rw [PiLp.dist_eq_iSup]
    exact ciSup_le fun _ ↦ eq.le
  · exact eq.ge.trans (PiLp.dist_apply_le x (reorder (matching x y) y) 0)

theorem tritone_arcs :
    ∃ γ δ : ℝ → Chord 1 ∞, γ 0 = single 0 ∧ δ 0 = single 0 ∧
      γ 1 = single 6 ∧ δ 1 = single 6 ∧ γ (1/2) ≠ δ (1/2) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        chordDist (.inl rfl) (γ s) (γ t) = 6 * |s-t| ∧
        chordDist (.inl rfl) (δ s) (δ t) = 6 * |s-t| := by
  refine ⟨fun t ↦ single (6*t), fun t ↦ single (-6*t), by simp, by simp, by simp, ?_, ?_, ?_⟩
  · change single (-6*1) = single 6
    rw [mul_one, show (-6 : ℝ) = 6 + 12 * ((-1 : ℤ) : ℝ) by norm_num]
    simp only [single, pitchClasses, octave_class]
  · change single (6*(1/2)) ≠ single (-6*(1/2))
    have mid := single_dist (a := 6*(1/2)) (b := -6*(1/2)) (by norm_num)
    intro h
    rw [h] at mid
    have z : chordDist (.inl rfl) (single (-6*(1/2))) (single (-6*(1/2))) = 0 :=
      (minDist_zero _ _).mpr rfl
    rw [z] at mid
    norm_num at mid
  · rintro s ⟨hs,hs'⟩ t ⟨ht,ht'⟩
    constructor
    · rw [single_dist (a := 6*s) (b := 6*t) (abs_le.mpr ⟨by linarith, by linarith⟩),
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    · rw [single_dist (a := -6*s) (b := -6*t) (abs_le.mpr ⟨by linarith, by linarith⟩),
        ← mul_sub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 6)]

section Dyads

omit [Fact (1 ≤ p)]

def dyad (p : ℝ≥0∞) (a : ℝ) : Voicing 2 p :=
  pitchClasses p fun i ↦ if i = 0 then 0 else a

private theorem dyad_cost (a : ℝ) (lo : 2 ≤ a) (hi : a ≤ 3) (p : ℝ≥0∞)
    (e : Equiv.Perm (Fin 2)) :
    let x := dyad p a
    let y := reorder e (dyad p (a+5))
    dist (x 0) (y 0) = (if e 0 = 0 then 0 else 7-a) ∧
    dist (x 1) (y 1) = (if e 0 = 0 then 5 else a) := by
  intro x y
  have cases' : ∀ g : Equiv.Perm (Fin 2), (g 0=0 ∧ g 1=1) ∨ (g 0=1 ∧ g 1=0) := by
    decide +kernel
  have short (u v : ℝ) (h : |u-v| ≤ 6) : dist (u : AddCircle (12 : ℝ)) v = |u-v| := by
    rw [dist_eq_norm_sub, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num)).mpr (by norm_num; exact h)
  rcases cases' e with ⟨h,k⟩ | ⟨h,k⟩
  · rw [ite_eq_left h, ite_eq_left h]
    change dist ((0:ℝ) : AddCircle (12:ℝ)) (dyad p (a+5) (e 0)) = 0 ∧
      dist (a : AddCircle (12:ℝ)) (dyad p (a+5) (e 1)) = 5
    rw [h,k]
    refine ⟨dist_self _, ?_⟩
    change dist (a : AddCircle (12:ℝ)) (a+5 : ℝ) = 5
    rw [short a (a+5) (abs_le.mpr ⟨by linarith, by linarith⟩)]
    rw [show a-(a+5) = -5 by ring]
    norm_num
  · have ne : e 0 ≠ 0 := by rw [h]; decide
    rw [ite_eq_right ne, ite_eq_right ne]
    change dist ((0:ℝ) : AddCircle (12:ℝ)) (dyad p (a+5) (e 0)) = 7-a ∧
      dist (a : AddCircle (12:ℝ)) (dyad p (a+5) (e 1)) = a
    rw [h,k]
    change dist ((0:ℝ) : AddCircle (12:ℝ)) (a+5 : ℝ) = 7-a ∧
      dist (a : AddCircle (12:ℝ)) (0 : ℝ) = a
    have wrap : ((a+5 : ℝ) : AddCircle (12:ℝ)) = ((a-7 : ℝ) : AddCircle (12:ℝ)) := by
      rw [show a+5 = a-7+12*((1:ℤ):ℝ) by norm_num; ring, octave_class]
    rw [wrap, short 0 (a-7) (abs_le.mpr ⟨by linarith, by linarith⟩),
      short a 0 (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith : 0 ≤ 0-(a-7)),
      abs_of_nonneg (by linarith : 0 ≤ a-0)]
    constructor <;> ring

private theorem min_dyad (x y : Voicing 2 p) (u v : ℝ)
    (cost : ∀ e : Equiv.Perm (Fin 2), dist x (reorder e y) = if e 0 = 0 then u else v) :
    minDist x y = min u v := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa only [cost, Equiv.refl_apply, ite_true] using minDist_le x y (Equiv.refl _)
    · simpa [cost] using minDist_le x y (Equiv.swap 0 1)
  · rw [minDist, cost]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem dyad_optima (a : ℝ) (lo : 2 ≤ a) (hi : a ≤ 3) (e : Equiv.Perm (Fin 2)) :
    (minDist (dyad 1 a) (dyad 1 (a+5)) = dist (dyad 1 a) (reorder e (dyad 1 (a+5))) ↔
      e 0 = 0) ∧
    (minDist (dyad ∞ a) (dyad ∞ (a+5)) = dist (dyad ∞ a) (reorder e (dyad ∞ (a+5))) ↔
      e 0 ≠ 0 ∨ a = 2) := by
  have sum (g : Equiv.Perm (Fin 2)) : dist (dyad 1 a) (reorder g (dyad 1 (a+5))) =
      if g 0 = 0 then 5 else 7 := by
    obtain ⟨u,v⟩ := dyad_cost a lo hi 1 g
    rw [sum_dist, Fin.sum_univ_two, u, v]
    split <;> ring
  have sup (x y : Voicing 2 ∞) : dist x y = max (dist (x 0) (y 0)) (dist (x 1) (y 1)) := by
    apply le_antisymm
    · rw [PiLp.dist_eq_iSup]
      apply ciSup_le
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (PiLp.dist_apply_le x y 0) (PiLp.dist_apply_le x y 1)
  have peak (g : Equiv.Perm (Fin 2)) : dist (dyad ∞ a) (reorder g (dyad ∞ (a+5))) =
      if g 0 = 0 then 5 else 7-a := by
    obtain ⟨u,v⟩ := dyad_cost a lo hi ∞ g
    rw [sup, u, v]
    split
    · exact max_eq_right (by norm_num)
    · exact max_eq_left (by linarith)
  rw [min_dyad _ _ 5 7 sum, min_dyad _ _ 5 (7-a) peak, sum e, peak e,
    min_eq_left (by norm_num : (5:ℝ) ≤ 7), min_eq_right (by linarith : 7-a ≤ 5)]
  by_cases h : e 0 = 0
  · simp [h]
    constructor <;> intro he <;> linarith
  · norm_num [h]

end Dyads
end
end Musiclib.Math.Geometry.VoiceLeading
