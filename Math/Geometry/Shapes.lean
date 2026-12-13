import Math.Geometry.Atlas
import Math.Geometry.Dyad

namespace Musiclib.Math.Geometry.VoiceLeading.Shapes
open scoped ENNReal
open Dyad
noncomputable section

variable {n : ℕ} {p : ℝ≥0∞} {b : Bool}

abbrev Mode (n : ℕ) (b : Bool) := Equiv.Perm (Fin n) × {s : Bool // s = true → b = true}
abbrev Move (n : ℕ) (b : Bool) := Mode n b × PC

def orient {A : Type} [Neg A] (s : Bool) (a : A) := if s then -a else a

def run (g : Move n b) (x : Voicing n p) : Voicing n p :=
  orient g.1.2.val (reorder g.1.1 x) + WithLp.toLp p (fun _ ↦ g.2)

theorem coord (g : Move n b) (x : Voicing n p) (i : Fin n) :
    run g x i = orient g.1.2.val (x (g.1.1 i)) + g.2 := by
  unfold run orient
  split <;> rfl

def permute (b : Bool) (e : Equiv.Perm (Fin n)) : Move n b :=
  ((e,⟨false,by simp⟩),0)

theorem reorder_eq (b : Bool) (e : Equiv.Perm (Fin n)) (x : Voicing n p) :
    run (permute b e) x = reorder e x := by
  change reorder e x + 0 = _
  rw [add_zero]

def undo (g : Move n b) : Move n b :=
  ((g.1.1.symm,g.1.2), -orient g.1.2.val g.2)

theorem inverse (g : Move n b) (x : Voicing n p) : run (undo g) (run g x) = x := by
  ext i
  rw [coord,coord]
  simp only [undo, Equiv.apply_symm_apply]
  cases g.1.2.val <;> simp [orient]

def combine (g h : Move n b) : Move n b :=
  ((g.1.1.trans h.1.1,⟨decide (g.1.2.val ≠ h.1.2.val), by
    have hg := g.1.2.property
    have hh := h.1.2.property
    cases b <;> cases e : g.1.2.val <;> cases f : h.1.2.val <;> simp_all⟩),
    orient g.1.2.val h.2 + g.2)

theorem composition (g h : Move n b) (x : Voicing n p) :
    run (combine g h) x = run g (run h x) := by
  ext i
  rw [coord,coord,coord]
  simp only [combine,Equiv.trans_apply]
  cases g.1.2.val <;> cases h.1.2.val <;> simp [orient] <;> abel

def relation (n : ℕ) (p : ℝ≥0∞) (b : Bool) : Setoid (Voicing n p) where
  r x y := ∃ g : Move n b, run g x = y
  iseqv := by
    constructor
    · intro x
      exact ⟨permute b (Equiv.refl _),reorder_eq ..⟩
    · rintro _ _ ⟨g,rfl⟩
      exact ⟨undo g,inverse ..⟩
    rintro _ _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨combine h g,composition ..⟩

abbrev Shape (n : ℕ) (p : ℝ≥0∞) (b : Bool) := Quotient (relation n p b)

def shape (b : Bool) (x : Voicing n p) : Shape n p b := Quotient.mk _ x

theorem shape_iff (b : Bool) (x y : Voicing n p) :
    shape b x = shape b y ↔ ∃ g : Move n b, run g x = y := Quotient.eq

def fromChord (b : Bool) : Chord n p → Shape n p b :=
  Quotient.lift (shape b) (by
    rintro x _ ⟨e,rfl⟩
    exact (shape_iff ..).mpr ⟨permute b e,reorder_eq ..⟩)

def includeMove (g : Move n false) : Move n true :=
  ((g.1.1,⟨g.1.2.val,fun _ ↦ rfl⟩),g.2)

def forgetOrientation : Shape n p false → Shape n p true :=
  Quotient.lift (shape true) (by
    rintro x _ ⟨g,rfl⟩
    exact (shape_iff ..).mpr ⟨includeMove g,rfl⟩)

theorem stages (x : Voicing n p) :
    forgetOrientation (fromChord false (chord x)) = fromChord true (chord x) := rfl

variable [Fact (1 ≤ p)]

theorem isometric (hp : p = ∞ ∨ 0 < p.toReal) (g : Move n b) (x y : Voicing n p) :
    dist (run g x) (run g y) = dist x y := by
  rw [run,run,dist_add_right]
  cases g.1.2.val <;> simpa [orient] using reorder_isometry hp g.1.1 x y

theorem attained (b : Bool) (x y : Voicing n p) :
    ∃ g : Move n b, ∀ h : Move n b, dist x (run g y) ≤ dist x (run h y) := by
  classical
  let : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩
  have best (m : Mode n b) : ∃ t : PC, ∀ u : PC,
      dist x (run (m,t) y) ≤ dist x (run (m,u) y) := by
    have ct : Continuous (fun t : PC ↦ (WithLp.toLp p (fun _ ↦ t) : Voicing n p)) :=
      (PiLp.continuous_toLp p (fun _ : Fin n ↦ PC)).comp (continuous_pi fun _ ↦ continuous_id)
    have c : Continuous (fun _ : PC ↦ orient m.2.val (reorder m.1 y)) := continuous_const
    have cont : Continuous (fun t : PC ↦ dist x (run (m,t) y)) :=
      (show Continuous (fun _ : PC ↦ x) from continuous_const).dist (c.add ct)
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.continuousOn
    exact ⟨t,fun u ↦ ht (Set.mem_univ u)⟩
  choose t ht using best
  have ne : (Finset.univ : Finset (Mode n b)).Nonempty :=
    ⟨(permute b (Equiv.refl (Fin n))).1,Finset.mem_univ _⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (fun i ↦ dist x (run (i,t i) y)) ne
  exact ⟨(m,t m),fun h ↦ (hm h.1 (Finset.mem_univ _)).trans (ht h.1 h.2)⟩

end
end Musiclib.Math.Geometry.VoiceLeading.Shapes
