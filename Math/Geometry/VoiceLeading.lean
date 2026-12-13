import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Fintype.Perm

/-! # Voice-leading distance on unordered pitch-class configurations -/

namespace Musiclib.Math.Geometry.VoiceLeading
noncomputable section
open scoped ENNReal

abbrev Voicing (n : ℕ) (p : ℝ≥0∞) := PiLp p (fun _ : Fin n ↦ AddCircle (12 : ℝ))

variable {n : ℕ} {p : ℝ≥0∞}

def reorder (e : Equiv.Perm (Fin n)) (x : Voicing n p) : Voicing n p :=
  WithLp.toLp p (fun i ↦ x (e i))

@[simp] theorem reorder_id (x : Voicing n p) : reorder (Equiv.refl _) x = x := rfl

private theorem compose (a b : Equiv.Perm (Fin n)) (x : Voicing n p) :
    reorder a (reorder b x) = reorder (a.trans b) x := rfl

@[simp] private theorem undo (a : Equiv.Perm (Fin n)) (x : Voicing n p) :
    reorder a.symm (reorder a x) = x := by
  change WithLp.toLp p (fun i ↦ x (a (a.symm i))) = x
  simp

def equivalence (n : ℕ) (p : ℝ≥0∞) : Setoid (Voicing n p) where
  r x y := ∃ e : Equiv.Perm (Fin n), y = reorder e x
  iseqv := ⟨fun x ↦ ⟨Equiv.refl _, rfl⟩,
    fun ⟨e,h⟩ ↦ ⟨e.symm, by rw [h, undo]⟩,
    fun ⟨e,h⟩ ⟨f,k⟩ ↦ ⟨f.trans e, by rw [k,h,compose]⟩⟩

abbrev Chord (n : ℕ) (p : ℝ≥0∞) := Quotient (equivalence n p)

def chord (x : Voicing n p) : Chord n p := Quotient.mk _ x

theorem reorder_dist (hp : 0 < p.toReal) (e : Equiv.Perm (Fin n)) (x y : Voicing n p) :
    dist (reorder e x) (reorder e y) = dist x y := by
  rw [PiLp.dist_eq_sum hp, PiLp.dist_eq_sum hp]
  exact congrArg (fun t : ℝ ↦ t ^ (1 / p.toReal))
    (Equiv.sum_comp e (fun i ↦ dist (x i) (y i) ^ p.toReal))

private theorem has_best (x y : Voicing n p) : ∃ e : Equiv.Perm (Fin n),
    ∀ f : Equiv.Perm (Fin n), dist x (reorder e y) ≤ dist x (reorder f y) := by
  obtain ⟨e,_,h⟩ := Finset.exists_min_image Finset.univ (fun f ↦ dist x (reorder f y))
    (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty)
  exact ⟨e, fun f ↦ h f (Finset.mem_univ f)⟩

def matching (x y : Voicing n p) : Equiv.Perm (Fin n) := Classical.choose (has_best x y)

def minDist (x y : Voicing n p) : ℝ := dist x (reorder (matching x y) y)

theorem minDist_le (x y : Voicing n p) (e : Equiv.Perm (Fin n)) :
    minDist x y ≤ dist x (reorder e y) := Classical.choose_spec (has_best x y) e

variable [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem reorder_isometry (hp : p = ∞ ∨ 0 < p.toReal) (e : Equiv.Perm (Fin n))
    (x y : Voicing n p) : dist (reorder e x) (reorder e y) = dist x y := by
  rcases hp with rfl | h
  · rw [PiLp.dist_eq_iSup, PiLp.dist_eq_iSup]
    exact e.iSup_comp (fun i ↦ dist (x i) (y i))
  · exact reorder_dist h e x y

private theorem reverse_le (hp : p = ∞ ∨ 0 < p.toReal) (x y : Voicing n p) :
    minDist y x ≤ minDist x y := by
  let e := matching x y
  calc
    _ ≤ dist y (reorder e.symm x) := minDist_le _ _ _
    _ = dist (reorder e.symm (reorder e y)) (reorder e.symm x) := by rw [undo]
    _ = _ := by rw [reorder_isometry hp, dist_comm]; rfl

theorem minDist_symm (hp : p = ∞ ∨ 0 < p.toReal) (x y : Voicing n p) :
    minDist x y = minDist y x := le_antisymm (reverse_le hp y x) (reverse_le hp x y)

theorem minDist_comm (hp : 0 < p.toReal) (x y : Voicing n p) : minDist x y = minDist y x :=
  minDist_symm (.inr hp) x y

theorem minDist_tri (hp : p = ∞ ∨ 0 < p.toReal) (x y z : Voicing n p) :
    minDist x z ≤ minDist x y + minDist y z := by
  let a := matching x y
  let b := matching y z
  calc
    _ ≤ dist x (reorder (a.trans b) z) := minDist_le _ _ _
    _ ≤ dist x (reorder a y) + dist (reorder a y) (reorder a (reorder b z)) := dist_triangle _ _ _
    _ = _ := by rw [reorder_isometry hp]; rfl

theorem minDist_triangle (hp : 0 < p.toReal) (x y z : Voicing n p) :
    minDist x z ≤ minDist x y + minDist y z := minDist_tri (.inr hp) x y z

theorem minDist_zero (x y : Voicing n p) : minDist x y = 0 ↔ chord x = chord y := by
  unfold chord
  rw [Quotient.eq]
  constructor
  · intro h
    have he : x = reorder (matching x y) y := dist_eq_zero.mp h
    exact ⟨(matching x y).symm,
      (congrArg (reorder (matching x y).symm) he |>.trans (undo _ _)).symm⟩
  · rintro ⟨e,rfl⟩
    exact le_antisymm (by simpa only [undo, dist_self] using minDist_le x (reorder e x) e.symm)
      (show 0 ≤ dist x (reorder (matching x (reorder e x)) (reorder e x)) from dist_nonneg)

private theorem congr_min (hp : p = ∞ ∨ 0 < p.toReal) (x y z w : Voicing n p)
    (hx : (equivalence n p).r x z) (hy : (equivalence n p).r y w) : minDist x y = minDist z w := by
  have xz := (minDist_zero x z).mpr (Quotient.sound hx)
  have yw := (minDist_zero y w).mpr (Quotient.sound hy)
  have zx := (minDist_symm hp z x).trans xz
  have wy := (minDist_symm hp w y).trans yw
  linarith [minDist_tri hp x z y, minDist_tri hp z w y,
    minDist_tri hp z x w, minDist_tri hp x y w]

def chordDist (hp : p = ∞ ∨ 0 < p.toReal) (x y : Chord n p) : ℝ :=
  Quotient.liftOn₂ x y minDist (congr_min hp)

def distance (hp : 0 < p.toReal) (x y : Chord n p) : ℝ := chordDist (.inr hp) x y

theorem open_iff (hp : p = ∞ ∨ 0 < p.toReal) (S : Set (Chord n p)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, chordDist hp x y < ε → y ∈ S := by
  change IsOpen (chord ⁻¹' S) ↔ _
  constructor
  · intro h x
    induction x using Quotient.inductionOn with | _ x =>
      intro hx
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp h x hx
      refine ⟨ε,hε,?_⟩
      intro y
      induction y using Quotient.inductionOn with | _ y =>
        intro hy
        let e := matching x y
        have hy' : reorder e y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_comm]; exact hy
        have same : chord y = chord (reorder e y) := Quotient.sound ⟨e,rfl⟩
        change chord y ∈ S
        rw [same]
        exact hball hy'
  · intro h
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε,hε,hball⟩ := h (chord x) hx
    refine ⟨ε,hε,?_⟩
    intro y hy
    apply hball (chord y)
    exact lt_of_le_of_lt (minDist_le x y (Equiv.refl _))
      (by simpa [Metric.mem_ball,dist_comm] using hy)

theorem quotient_open (hp : 0 < p.toReal) (S : Set (Chord n p)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, distance hp x y < ε → y ∈ S := open_iff (.inr hp) S

@[instance_reducible] def metricFor (hp : p = ∞ ∨ 0 < p.toReal) : MetricSpace (Chord n p) :=
  MetricSpace.ofDistTopology (chordDist hp)
    (fun x ↦ Quotient.inductionOn x fun x ↦ (minDist_zero x x).mpr rfl)
    (fun x y ↦ Quotient.inductionOn₂ x y (minDist_symm hp))
    (fun x y z ↦ Quotient.inductionOn₃ x y z (minDist_tri hp))
    (open_iff hp)
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ (minDist_zero a b).mp)

/-- The minimum over matchings induces the finite permutation quotient topology. -/
@[instance_reducible] def chordMetric (hp : 0 < p.toReal) : MetricSpace (Chord n p) :=
  metricFor (.inr hp)

def pitchClasses (p : ℝ≥0∞) (x : Fin n → ℝ) : Voicing n p :=
  WithLp.toLp p (fun i ↦ (x i : AddCircle (12 : ℝ)))

def liftCost (p : ℝ≥0∞) (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ) : ℝ :=
  dist (WithLp.toLp p x : PiLp p (fun _ : Fin n ↦ ℝ))
    (WithLp.toLp p (fun i ↦ y (e i) + 12 * (k (e i) : ℝ)))

def octaves (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (j : Fin n) : ℤ :=
  round ((12 : ℝ)⁻¹ * (x (e.symm j) - y j))

private theorem circle_le (x y : ℝ) (k : ℤ) :
    dist (x : AddCircle (12 : ℝ)) y ≤ dist x (y+12*k) := by
  rw [dist_eq_norm_sub, ← AddCircle.coe_sub, AddCircle.norm_eq, Real.dist_eq]
  let a := (12 : ℝ)⁻¹ * (x-y)
  calc
    _ = |12*(a-round a)| := by congr 1; dsimp [a]; ring
    _ = 12 * |a-round a| := by rw [abs_mul]; norm_num
    _ ≤ 12 * |a-k| := mul_le_mul_of_nonneg_left (round_le a k) (by norm_num)
    _ = _ := by
      rw [← abs_of_nonneg (show (0:ℝ) ≤ 12 by norm_num), ← abs_mul]
      congr 1; dsimp [a]; ring

omit [Fact (1 ≤ p)] in
private theorem fixed_le (hp : p = ∞ ∨ 0 < p.toReal) (x y : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ) :
    dist (pitchClasses p x) (reorder e (pitchClasses p y)) ≤ liftCost p x y e k := by
  unfold liftCost
  rcases hp with rfl | hp
  · rw [PiLp.dist_eq_iSup]
    cases isEmpty_or_nonempty (Fin n)
    · simpa [liftCost] using (show 0 ≤ liftCost ∞ x y e k from dist_nonneg)
    · exact ciSup_le fun i ↦ (circle_le (x i) (y (e i)) (k (e i))).trans
        (PiLp.dist_apply_le (WithLp.toLp ∞ x : PiLp ∞ (fun _ : Fin n ↦ ℝ))
          (WithLp.toLp ∞ (fun j ↦ y (e j) + 12 * (k (e j) : ℝ))) i)
  rw [PiLp.dist_eq_sum hp, PiLp.dist_eq_sum hp]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) _
    (by positivity)
  apply Finset.sum_le_sum
  intro i _
  exact Real.rpow_le_rpow dist_nonneg (circle_le (x i) (y (e i)) (k (e i))) hp.le

omit [Fact (1 ≤ p)] in
private theorem fixed_attains (hp : p = ∞ ∨ 0 < p.toReal) (x y : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    dist (pitchClasses p x) (reorder e (pitchClasses p y)) = liftCost p x y e (octaves x y e) := by
  have eq (i : Fin n) : dist (x i : AddCircle (12 : ℝ)) (y (e i)) =
      dist (x i) (y (e i) + 12 * (octaves x y e (e i) : ℝ)) := by
    rw [dist_eq_norm_sub, ← AddCircle.coe_sub, AddCircle.norm_eq, Real.dist_eq]
    simp only [octaves, Equiv.symm_apply_apply]
    congr 1; ring
  unfold liftCost
  rcases hp with rfl | hp
  · rw [PiLp.dist_eq_iSup, PiLp.dist_eq_iSup]
    exact congrArg iSup (funext eq)
  rw [PiLp.dist_eq_sum hp, PiLp.dist_eq_sum hp]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun a : ℝ ↦ a ^ p.toReal) (eq i)

theorem attained_cost (hp : p = ∞ ∨ 0 < p.toReal) (x y : Fin n → ℝ) :
    let d := chordDist hp (chord (pitchClasses p x)) (chord (pitchClasses p y))
    (∃ e k, d = liftCost p x y e k) ∧ (∀ e k, d ≤ liftCost p x y e k) := by
  let e := matching (pitchClasses p x) (pitchClasses p y)
  exact ⟨⟨e,octaves x y e, fixed_attains hp x y e⟩,
    fun g k ↦ (minDist_le _ _ g).trans (fixed_le hp x y g k)⟩

/-- The quotient distance is attained over all matchings and all integer octave lifts. -/
theorem attained_voice_leading (hp : 0 < p.toReal) (x y : Fin n → ℝ) :
    let d := distance hp (chord (pitchClasses p x)) (chord (pitchClasses p y))
    (∃ e k, d = liftCost p x y e k) ∧ (∀ e k, d ≤ liftCost p x y e k) :=
  attained_cost (.inr hp) x y

section Optimal

omit [Fact (1 ≤ p)]

theorem max_match_iff (x y : Voicing n ∞) (e : Equiv.Perm (Fin n)) :
    minDist x y = dist x (reorder e y) ↔ ∀ i, dist (x i) (y (e i)) ≤ minDist x y := by
  constructor
  · intro h i
    rw [h]
    exact PiLp.dist_apply_le x (reorder e y) i
  · intro h
    refine le_antisymm (minDist_le x y e) ?_
    rw [PiLp.dist_eq_iSup]
    cases isEmpty_or_nonempty (Fin n)
    · simpa using (show 0 ≤ minDist x y from dist_nonneg)
    · exact ciSup_le h

theorem max_lift_iff (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ) :
    let d := minDist (pitchClasses ∞ x) (pitchClasses ∞ y)
    d = liftCost ∞ x y e k ↔ ∀ i, dist (x i) (y (e i) + 12 * (k (e i) : ℝ)) ≤ d := by
  intro d
  constructor
  · intro h i
    rw [h]
    exact PiLp.dist_apply_le (WithLp.toLp ∞ x : PiLp ∞ (fun _ : Fin n ↦ ℝ))
      (WithLp.toLp ∞ (fun j ↦ y (e j) + 12 * (k (e j) : ℝ))) i
  · intro h
    refine le_antisymm ((attained_cost (.inl rfl) x y).2 e k) ?_
    rw [liftCost, PiLp.dist_eq_iSup]
    cases isEmpty_or_nonempty (Fin n)
    · simpa using (show 0 ≤ d from dist_nonneg)
    · exact ciSup_le h

theorem sum_dist {α : Type} [MetricSpace α] (x y : PiLp 1 (fun _ : Fin n ↦ α)) :
    dist x y = ∑ i, dist (x i) (y i) := by
  rw [PiLp.dist_eq_sum (p := 1) (by norm_num)]
  simp

theorem sum_lift_iff (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ) :
    let d := minDist (pitchClasses 1 x) (pitchClasses 1 y)
    d = liftCost 1 x y e k ↔
    d = dist (pitchClasses 1 x) (reorder e (pitchClasses 1 y)) ∧
    ∀ i, dist (x i : AddCircle (12 : ℝ)) (y (e i)) =
      dist (x i) (y (e i) + 12 * (k (e i) : ℝ)) := by
  intro d
  have h := fixed_le (p := 1) (.inr (by norm_num)) x y e k
  have eq : dist (pitchClasses 1 x) (reorder e (pitchClasses 1 y)) = liftCost 1 x y e k ↔
      ∀ i, dist (x i : AddCircle (12 : ℝ)) (y (e i)) =
        dist (x i) (y (e i) + 12 * (k (e i) : ℝ)) := by
    rw [liftCost, sum_dist, sum_dist, Finset.sum_eq_sum_iff_of_le]
    · exact ⟨fun hs i ↦ hs i (Finset.mem_univ i), fun hs i _ ↦ hs i⟩
    · exact fun i _ ↦ circle_le (x i) (y (e i)) (k (e i))
  constructor
  · intro hd
    have best := le_antisymm (minDist_le (pitchClasses 1 x) (pitchClasses 1 y) e)
      (h.trans hd.ge)
    exact ⟨best, eq.mp (best.symm.trans hd)⟩
  · rintro ⟨best, hk⟩
    exact best.trans (eq.mpr hk)

end Optimal
end
end Musiclib.Math.Geometry.VoiceLeading
