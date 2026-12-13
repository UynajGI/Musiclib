import Math.Geometry.Shapes

namespace Musiclib.Math.Geometry.VoiceLeading.Shapes
open scoped ENNReal
noncomputable section

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : Bool}

def best (b : Bool) (x y : Voicing n p) : Move n b := (attained b x y).choose

def cost (b : Bool) (x y : Voicing n p) := dist x (run (best b x y) y)

theorem le_move (x y : Voicing n p) (g : Move n b) :
    cost b x y ≤ dist x (run g y) := (attained b x y).choose_spec g

theorem le_perm (b : Bool) (x y : Voicing n p) : cost b x y ≤ minDist x y := by
  have h := le_move x y (permute b (matching x y))
  rwa [reorder_eq] at h

theorem le_original (b : Bool) (x y : Voicing n p) : cost b x y ≤ dist x y :=
  (le_perm b x y).trans (minDist_le x y (Equiv.refl _))

theorem le_translation (x y : Voicing n p) : cost true x y ≤ cost false x y :=
  le_move x y (includeMove (best false x y))

theorem zero_iff (b : Bool) (x y : Voicing n p) : cost b x y = 0 ↔ shape b x = shape b y := by
  rw [show shape b x = shape b y ↔ shape b y = shape b x from eq_comm, shape_iff]
  constructor
  · intro h
    exact ⟨best b x y,(dist_eq_zero.mp h).symm⟩
  rintro ⟨g,rfl⟩
  exact le_antisymm ((le_move _ _ g).trans (dist_self _).le) dist_nonneg

variable (hp : p = ∞ ∨ 0 < p.toReal)
include hp

private theorem reverse (b : Bool) (x y : Voicing n p) : cost b y x ≤ cost b x y := by
  let g := best b x y
  calc
    _ ≤ dist y (run (undo g) x) := le_move _ _ _
    _ = dist (run (undo g) (run g y)) (run (undo g) x) := by rw [inverse]
    _ = _ := by rw [isometric hp, dist_comm]; rfl

theorem symmetry (b : Bool) (x y : Voicing n p) : cost b x y = cost b y x :=
  le_antisymm (reverse hp b y x) (reverse hp b x y)

theorem triangle (b : Bool) (x y z : Voicing n p) : cost b x z ≤ cost b x y + cost b y z := by
  let g := best b x y
  let h := best b y z
  calc
    _ ≤ dist x (run (combine g h) z) := le_move _ _ _
    _ = dist x (run g (run h z)) := by rw [composition]
    _ ≤ dist x (run g y) + dist (run g y) (run g (run h z)) := dist_triangle _ _ _
    _ = _ := by rw [isometric hp]; rfl

theorem representative (x y z w : Voicing n p) (hx : (relation n p b).r x z)
    (hy : (relation n p b).r y w) : cost b x y = cost b z w := by
  have xz := (zero_iff b x z).mpr (Quotient.sound hx)
  have yw := (zero_iff b y w).mpr (Quotient.sound hy)
  have zx := (symmetry hp b z x).trans xz
  have wy := (symmetry hp b w y).trans yw
  linarith [triangle hp b x z y, triangle hp b z w y,
    triangle hp b z x w, triangle hp b x y w]

def separation (hp : p = ∞ ∨ 0 < p.toReal) (x y : Shape n p b) : ℝ :=
  Quotient.liftOn₂ x y (cost b) (representative hp)

theorem separation_zero (x y : Shape n p b) : separation hp x y = 0 ↔ x = y :=
  Quotient.inductionOn₂ x y (zero_iff b)

theorem open_iff (S : Set (Shape n p b)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, separation hp x y < ε → y ∈ S := by
  change IsOpen (shape b ⁻¹' S) ↔ _
  constructor
  · intro hs x
    induction x using Quotient.inductionOn with | _ x =>
      intro hx
      obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨ε,hε,?_⟩
      intro y
      induction y using Quotient.inductionOn with | _ y =>
        intro hy
        let g := best b x y
        have he : shape b y = shape b (run g y) := (shape_iff ..).mpr ⟨g,rfl⟩
        change shape b y ∈ S
        rw [he]
        have hy' : run g y ∈ Metric.ball x ε := by rw [Metric.mem_ball, dist_comm]; exact hy
        exact ball hy'
  intro h
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨ε,hε,ball⟩ := h (shape b x) hx
  refine ⟨ε,hε,?_⟩
  intro y hy
  exact ball (shape b y) ((le_original b x y).trans_lt (by rwa [Metric.mem_ball,dist_comm] at hy))

omit hp in
@[instance_reducible] def metric (hp : p = ∞ ∨ 0 < p.toReal) : MetricSpace (Shape n p b) :=
  MetricSpace.ofDistTopology (separation hp)
    (fun x ↦ (separation_zero hp x x).mpr rfl)
    (fun x y ↦ Quotient.inductionOn₂ x y (symmetry hp b))
    (fun x y z ↦ Quotient.inductionOn₃ x y z (triangle hp b))
    (open_iff hp)
    (fun x y ↦ (separation_zero hp x y).mp)

theorem monotone (x y : Voicing n p) :
    separation hp (shape true x) (shape true y) ≤ separation hp (shape false x) (shape false y) ∧
    separation hp (shape false x) (shape false y) ≤ chordDist hp (chord x) (chord y) ∧
    chordDist hp (chord x) (chord y) ≤ dist x y :=
  ⟨le_translation x y,le_perm false x y,minDist_le x y (Equiv.refl _)⟩

end
end Musiclib.Math.Geometry.VoiceLeading.Shapes
