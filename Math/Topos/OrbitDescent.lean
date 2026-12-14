import Math.Topos.Descent

noncomputable section
namespace Musiclib.Math.Topos.Descent
open CategoryTheory TopologicalSpace Musiclib.Core

variable {X : TopCat.{0}} {G : Type} [Group G] {f : Form}

structure CoordinateAction (G : Type) [Group G] (f : Form) (X : TopCat.{0}) where
  act : ∀ U : TimeWindow X, G →* Equiv.Perm (Section f U)
  natural : ∀ {V W : TimeWindow X} (h : W ≤ V) (g : G) (x : Section f V),
    cut h (act V g x) = act W g (cut h x)

namespace CoordinateAction

variable (a : CoordinateAction G f X) {U : Bool → TimeWindow X} {V : TimeWindow X}

def chart (W : TimeWindow X) (g : G) : Chart f W where
  decode {_} _ := a.act _ g
  natural _ h x := a.natural h g x

def Orbit {W : TimeWindow X} (x y : Section f W) := ∃ g : G, a.act W g x = y

variable (p : ∀ i, Section f (U i)) (inc : ∀ i, U i ≤ V)

def Match := a.Orbit (cut (inf_le_left : U false ⊓ U true ≤ U false) (p false))
  (cut inf_le_right (p true))

def Represents (x : Section f V) := ∀ i, a.Orbit (p i) (cut (inc i) x)

theorem compatible_iff_match : a.Match p ↔
    ∃ g : Bool → G, TopCat.Presheaf.IsCompatible (f.interpret X).obj U
      (fun i ↦ a.act (U i) (g i) (p i)) := by
  constructor
  · rintro ⟨g,h⟩
    have eq (W : TimeWindow X) (i : W ≤ U false) (j : W ≤ U true) :
        cut i (a.act _ g (p false)) = cut j (p true) := by
      have he := congrArg (cut (le_inf i j)) h
      rw [a.natural, cut_cut, cut_cut] at he
      rw [a.natural]
      exact he
    refine ⟨fun i ↦ if i then 1 else g, ?_⟩
    intro i j
    change cut (inf_le_left : U i ⊓ U j ≤ U i) (a.act _ (if i then 1 else g) (p i)) =
      cut inf_le_right (a.act _ (if j then 1 else g) (p j))
    cases i <;> cases j
    · rfl
    · simpa only [Bool.false_eq_true, ite_false, ite_true, map_one, Equiv.Perm.one_apply] using
        eq (U false ⊓ U true) inf_le_left inf_le_right
    · simpa only [Bool.false_eq_true, ite_false, ite_true, map_one, Equiv.Perm.one_apply] using
        (eq (U true ⊓ U false) inf_le_right inf_le_left).symm
    · rfl
  · rintro ⟨g,h⟩
    have e : cut (inf_le_left : U false ⊓ U true ≤ U false) (a.act _ (g false) (p false)) =
        cut inf_le_right (a.act _ (g true) (p true)) := h false true
    rw [a.natural, a.natural] at e
    refine ⟨(g true)⁻¹ * g false, ?_⟩
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, e]
    exact Equiv.symm_apply_apply _ _

theorem glue_iff (cover : V ≤ iSup U) : a.Match p ↔ ∃ x, a.Represents p inc x := by
  rw [a.compatible_iff_match p]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨x,hx,_⟩ := TopCat.Sheaf.existsUnique_gluing' (f.interpret X) U V
      (fun i ↦ homOfLE (inc i)) cover (fun i ↦ a.act (U i) (g i) (p i)) h
    exact ⟨x, fun i ↦ ⟨g i, (hx i).symm⟩⟩
  · rintro ⟨x,h⟩
    choose g hg using h
    refine ⟨g, ?_⟩
    intro i j
    change cut (inf_le_left : U i ⊓ U j ≤ U i) (a.act _ (g i) (p i)) =
      cut inf_le_right (a.act _ (g j) (p j))
    rw [hg i, hg j, cut_cut, cut_cut]

def Normalized (g : G) (x : Section f V) :=
  cut (inc false) x = a.act _ g (p false) ∧ cut (inc true) x = p true

theorem normalize {x : Section f V} (hx : a.Represents p inc x) :
    ∃ g y, a.Orbit x y ∧ a.Normalized p inc g y := by
  obtain ⟨g,hg⟩ := hx false
  obtain ⟨h,hh⟩ := hx true
  refine ⟨h⁻¹ * g, a.act V h⁻¹ x, ⟨h⁻¹, rfl⟩, ?_, ?_⟩
  · rw [a.natural, ← hg, map_mul, Equiv.Perm.mul_apply]
  · rw [a.natural, ← hh, map_inv]
    exact Equiv.symm_apply_apply _ _

theorem normalized_iff (cover : V ≤ iSup U) {g h : G} {x y : Section f V}
    (hx : a.Normalized p inc g x) (hy : a.Normalized p inc h y) :
    a.Orbit x y ↔ ∃ k : G, a.act _ k (p true) = p true ∧
      a.act _ (k*g) (p false) = a.act _ h (p false) := by
  constructor
  · rintro ⟨k,hk⟩
    have l := congrArg (cut (inc false)) hk
    have r := congrArg (cut (inc true)) hk
    rw [a.natural, hx.1, hy.1] at l
    rw [a.natural, hx.2, hy.2] at r
    exact ⟨k, r, by rw [map_mul, Equiv.Perm.mul_apply]; exact l⟩
  · rintro ⟨k,hr,hl⟩
    have agree : TopCat.Presheaf.IsCompatible (f.interpret X).obj U
        (fun i ↦ cut (inc i) y) := by
      intro i j
      change cut (inf_le_left : U i ⊓ U j ≤ U i) (cut (inc i) y) = cut inf_le_right (cut (inc j) y)
      rw [cut_cut, cut_cut]
    have unique := TopCat.Sheaf.existsUnique_gluing' (f.interpret X) U V
      (fun i ↦ homOfLE (inc i)) cover (fun i ↦ cut (inc i) y) agree
    refine ⟨k, unique.unique ?_ (fun _ ↦ rfl)⟩
    intro i
    change cut (inc i) (a.act V k x) = cut (inc i) y
    rw [a.natural]
    cases i
    · rw [hx.1, hy.1]
      rwa [map_mul, Equiv.Perm.mul_apply] at hl
    · rw [hx.2, hy.2, hr]

def permutations (X : TopCat.{0}) :
    CoordinateAction (Equiv.Perm PitchClass12) (.simple PitchClass12) X where
  act _ := {
    toFun := fun σ ↦ {
      toFun := fun x t ↦ σ (x t)
      invFun := fun x t ↦ σ.symm (x t)
      left_inv := fun x ↦ funext fun t ↦ σ.symm_apply_apply (x t)
      right_inv := fun x ↦ funext fun t ↦ σ.apply_symm_apply (x t) }
    map_one' := by ext x; rfl
    map_mul' := by intros; ext x; rfl }
  natural _ _ _ := rfl

open ThreeBeats

private abbrev melody := Section (.simple PitchClass12) (⊤ : TimeWindow time)

def ceg : melody := fun t ↦ if t.val.val = 0 then 0 else if t.val.val = 1 then 4 else 7
def geg : melody := fun t ↦ if t.val.val = 1 then 4 else 7

theorem different_orbits :
    let a := permutations time
    let p : ∀ i, Section (.simple PitchClass12) (window i) := phrase
    let inc : ∀ i, window i ≤ ⊤ := fun _ ↦ le_top
    a.Match p ∧ a.Represents p inc ceg ∧ a.Represents p inc geg ∧ ¬ a.Orbit ceg geg := by
  intro a p inc
  have first : a.Represents p inc ceg := by
    intro i
    refine ⟨1, ?_⟩
    rw [map_one, Equiv.Perm.one_apply]
    funext t
    cases i
    · have h : t.val.val ≤ 1 := t.property
      change phrase false t = ceg ⟨t.val,trivial⟩
      rcases (show t.val.val = 0 ∨ t.val.val = 1 by omega) with e | e <;>
        simp [phrase, ceg, e]
    · have h : 1 ≤ t.val.val := t.property
      change phrase true t = ceg ⟨t.val,trivial⟩
      simp [phrase, ceg, show t.val.val ≠ 0 by omega]
  refine ⟨(a.glue_iff p inc cover).mpr ⟨ceg, first⟩, first, ?_, ?_⟩
  · intro i
    cases i
    · refine ⟨Equiv.swap 0 7, ?_⟩
      funext t
      have h : t.val.val ≤ 1 := t.property
      change Equiv.swap (0 : PitchClass12) 7 (phrase false t) = geg ⟨t.val,trivial⟩
      rcases (show t.val.val = 0 ∨ t.val.val = 1 by omega) with e | e <;>
        simp [phrase, geg, e, Equiv.swap_apply_def] <;> decide
    · exact ⟨1, rfl⟩
  · rintro ⟨σ,h⟩
    have h0 : σ 0 = 7 := congrFun h ⟨0,trivial⟩
    have h2 : σ 7 = 7 := congrFun h ⟨2,trivial⟩
    exact (by decide : (0 : PitchClass12) ≠ 7) (σ.injective (h0.trans h2.symm))

end CoordinateAction
end Musiclib.Math.Topos.Descent
