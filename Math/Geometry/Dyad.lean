import Math.Geometry.VoiceLeading
import Mathlib.Topology.Homeomorph.Quotient

/-! # The Möbius band of unordered dyads -/

namespace Musiclib.Math.Geometry.VoiceLeading.Dyad
open Musiclib.Math.Geometry.VoiceLeading Topology
open scoped ENNReal
noncomputable section

abbrev PC := AddCircle (12 : ℝ)
abbrev Side := Set.Icc (0 : ℝ) 6
abbrev Rect := Side × Side

def reverseSide (r : Side) : Side := ⟨6-r.val, by constructor <;> linarith [r.property.1,r.property.2]⟩

/-- Product rectangle with the two vertical sides identified in opposite directions. -/
def Seam (a b : Rect) : Prop := a = b ∨
    ((a.1.val = 0 ∧ b.1.val = 6) ∨ (a.1.val = 6 ∧ b.1.val = 0)) ∧ a.2.val+b.2.val = 6
abbrev MobiusBand := Quot Seam

private def pair (a b : PC) : Voicing 2 2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private theorem pair_eq {a b c d : PC} : chord (pair a b) = chord (pair c d) ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h; obtain ⟨e,he⟩ := Quotient.exact h
    have perm : ∀ g : Equiv.Perm (Fin 2), (g 0=0 ∧ g 1=1) ∨ (g 0=1 ∧ g 1=0) := by decide +kernel
    have h0 := congrArg (fun x : Voicing 2 2 ↦ x 0) he
    have h1 := congrArg (fun x : Voicing 2 2 ↦ x 1) he
    rcases perm e with ⟨u,v⟩ | ⟨u,v⟩
    · left; simpa [pair,reorder,u,v] using And.intro h0.symm h1.symm
    · right; simpa [pair,reorder,u,v] using And.intro h1.symm h0.symm
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · apply Quotient.sound; refine ⟨Equiv.swap 0 1,?_⟩
      apply congrArg (WithLp.toLp 2); funext i; fin_cases i <;> simp [pair]

/-- The center and half-span determine an unordered pair of pitch classes. -/
def chart (a : Rect) : Chord 2 2 := chord (pair (((a.1.val-a.2.val):ℝ) : PC) (((a.1.val+a.2.val):ℝ) : PC))

private theorem chart_sum {a b : Rect} (h : chart a = chart b) :
    (((2*a.1.val : ℝ) : PC)) = ((2*b.1.val : ℝ) : PC) := by
  have add (u v : ℝ) : (((u-v : ℝ) : PC) + ((u+v : ℝ) : PC)) = (↑(2*u : ℝ) : PC) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  rw [← add a.1.val a.2.val, ← add b.1.val b.2.val]
  rcases pair_eq.mp h with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r]
  exact add_comm _ _

private theorem center_cases {u v : Side} (h : ((2*u.val : ℝ) : PC) = ((2*v.val : ℝ) : PC)) :
    u = v ∨ (u.val=0 ∧ v.val=6) ∨ (u.val=6 ∧ v.val=0) := by
  have hz : (((2*u.val-2*v.val : ℝ) : PC)) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨m,hm⟩ := hz
  rw [zsmul_eq_mul] at hm
  have lo : (-1:ℤ) ≤ m := by exact_mod_cast (show (-1:ℝ) ≤ m by linarith [u.property.1,v.property.2])
  have hi : m ≤ (1:ℤ) := by exact_mod_cast (show (m:ℝ) ≤ 1 by linarith [u.property.2,v.property.1])
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with h | h | h <;> rw [h] at hm <;> norm_num at hm
  · right; left; constructor <;> linarith [u.property.1,v.property.2]
  · left; apply Subtype.ext; linarith
  · right; right; constructor <;> linarith [u.property.2,v.property.1]

private theorem sameCenter (u r s : Side) (h : chart (u,r) = chart (u,s)) : r = s := by
  have normSide (t : Side) : ‖((t.val : ℝ) : PC)‖ = t.val := by
    rw [(AddCircle.norm_coe_eq_abs_iff (12:ℝ) (by norm_num)).mpr (by rw [abs_of_nonneg t.property.1]; norm_num; exact t.property.2), abs_of_nonneg t.property.1]
  rcases pair_eq.mp h with ⟨_,hr⟩ | ⟨_,hr⟩
  · change (((u.val+r.val:ℝ):PC)) = ((u.val+s.val:ℝ):PC) at hr
    simp only [AddCircle.coe_add,add_right_inj] at hr
    exact Subtype.ext (by rw [← normSide r,← normSide s,hr])
  · change (((u.val+r.val:ℝ):PC)) = ((u.val-s.val:ℝ):PC) at hr
    rw [AddCircle.coe_add,AddCircle.coe_sub,sub_eq_add_neg,add_right_inj] at hr
    exact Subtype.ext (by rw [← normSide r,← normSide s,hr,norm_neg])

private def first : Side := ⟨0,by norm_num⟩
private def last : Side := ⟨6,by norm_num⟩

private theorem ends (r : Side) : chart (first,r) = chart (last,reverseSide r) := by
  apply pair_eq.mpr; right; constructor
  · change ((0-r.val:ℝ):PC) = ((6+(6-r.val):ℝ):PC)
    have hp : ((12:ℝ):PC) = 0 := by rw [AddCircle.coe_eq_zero_iff]; exact ⟨1,by simp⟩
    rw [show 6+(6-r.val) = (0-r.val)+12 by ring,AddCircle.coe_add,hp,add_zero]
  · change ((0+r.val:ℝ):PC) = ((6-(6-r.val):ℝ):PC); congr 1; ring

private theorem seam_iff (a b : Rect) : Seam a b ↔ chart a = chart b := by
  rcases a with ⟨u,r⟩; rcases b with ⟨v,s⟩
  constructor
  · rintro (he | ⟨(⟨hu,hv⟩ | ⟨hu,hv⟩),hrs⟩)
    · rw [he]
    · have eu : u = first := Subtype.ext hu; have ev : v = last := Subtype.ext hv
      have es : s = reverseSide r := Subtype.ext (by change s.val = 6-r.val; linarith)
      rw [eu,ev,es]; exact ends r
    · have eu : u = last := Subtype.ext hu; have ev : v = first := Subtype.ext hv
      have er : r = reverseSide s := Subtype.ext (by change r.val = 6-s.val; linarith)
      rw [eu,ev,er]; exact (ends s).symm
  · intro h
    rcases center_cases (chart_sum h) with he | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · change u = v at he; subst v; exact Or.inl (Prod.ext rfl (sameCenter u r s h))
    · have eu : u = first := Subtype.ext hu; have ev : v = last := Subtype.ext hv
      have hs := sameCenter last (reverseSide r) s ((ends r).symm.trans (eu ▸ ev ▸ h))
      exact Or.inr ⟨Or.inl ⟨hu,hv⟩,by change r.val+s.val=6; rw [←hs]; dsimp [reverseSide]; ring⟩
    · have eu : u = last := Subtype.ext hu; have ev : v = first := Subtype.ext hv
      have hr := sameCenter last (reverseSide s) r ((ends s).symm.trans (eu ▸ ev ▸ h.symm))
      exact Or.inr ⟨Or.inr ⟨hu,hv⟩,by change r.val+s.val=6; rw [←hr]; dsimp [reverseSide]; ring⟩

def unison (c : PC) : Chord 2 2 := chord (pair c c)

/-- The two horizontal sides form the band boundary and represent precisely doubled pitches. -/
theorem unison_iff_boundary (z : Rect) : (∃ c : PC, chart z = unison c) ↔ z.2.val = 0 ∨ z.2.val = 6 := by
  let l := ((z.1.val-z.2.val:ℝ):PC)
  let r := ((z.1.val+z.2.val:ℝ):PC)
  have iff : (∃ c : PC, chart z = unison c) ↔ l = r := by
    constructor
    · rintro ⟨c,h⟩; rcases pair_eq.mp h with ⟨a,b⟩ | ⟨a,b⟩ <;> exact a.trans b.symm
    · intro h; exact ⟨r,pair_eq.mpr (Or.inl ⟨h,rfl⟩)⟩
  rw [iff]
  have diff : r-l = ((2*z.2.val:ℝ):PC) := by
    calc
      _ = (((z.1.val+z.2.val)-(z.1.val-z.2.val) : ℝ) : PC) := by rw [AddCircle.coe_sub]
      _ = _ := congrArg (fun t : ℝ ↦ (t : PC)) (by ring)
  constructor
  · intro h; have hz : ((2*z.2.val:ℝ):PC) = ((2*first.val:ℝ):PC) := by
                  rw [←diff,h,sub_self]; simp [first]
    rcases center_cases hz with a | ⟨a,_⟩ | ⟨a,_⟩
    · left; exact congrArg Subtype.val a
    · exact Or.inl a
    · exact Or.inr a
  · intro h; apply Eq.symm; apply sub_eq_zero.mp; rw [diff]
    rcases h with h | h
    · simp [h]
    · rw [h,show (2:ℝ)*6=12 by norm_num,AddCircle.coe_eq_zero_iff]; exact ⟨1,by simp⟩

private theorem chart_surjective : Function.Surjective chart := by
  intro z
  induction z using Quotient.inductionOn with | _ x =>
    let a := x 0; let b := x 1
    have rep : pair a b = x := by
      apply congrArg (WithLp.toLp 2); funext i; fin_cases i <;> simp [a,b]
    let : Fact (0 < (12:ℝ)) := ⟨by norm_num⟩
    let w := AddCircle.equivIco (12:ℝ) 0 (a+b)
    let u : Side := ⟨w.val/2,by constructor <;> linarith [w.property.1,w.property.2]⟩
    have add : (u.val:PC)+(u.val:PC) = a+b := by
      rw [← AddCircle.coe_add,show u.val+u.val=w.val by dsimp [u]; ring]
      simp [w]
    let t := AddCircle.equivIco (12:ℝ) (-6) (b-(u.val:PC))
    have tc : (t.val:PC) = b-(u.val:PC) := by simp [t]
    let r : Side := ⟨|t.val|,abs_nonneg _,abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
    have left : ((u.val-t.val:ℝ):PC)=a := by
      rw [AddCircle.coe_sub,tc]
      calc
        _ = (u.val:PC)+(u.val:PC)-b := by abel
        _ = a := by rw [add]; abel
    have right : ((u.val+t.val:ℝ):PC)=b := by rw [AddCircle.coe_add,tc]; abel
    refine ⟨(u,r),?_⟩
    change chart (u,r) = chord x
    rw [←rep]; apply pair_eq.mpr
    by_cases h : 0 ≤ t.val
    · left; simpa only [r,abs_of_nonneg h] using And.intro left right
    · right; simpa only [r,abs_of_neg (lt_of_not_ge h), sub_neg_eq_add, ←sub_eq_add_neg] using And.intro right left

private theorem continuous_chart : Continuous chart := by
  apply continuous_quotient_mk'.comp
  apply (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ PC)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun a : Rect ↦ ((a.1.val-a.2.val:ℝ):PC))
    exact (AddCircle.continuous_mk' (12:ℝ)).comp (by fun_prop)
  · change Continuous (fun a : Rect ↦ ((a.1.val+a.2.val:ℝ):PC))
    exact (AddCircle.continuous_mk' (12:ℝ)).comp (by fun_prop)

/-- Unordered dyads form a rectangle with a half twist. -/
def dyadHomeomorphMobius : Chord 2 2 ≃ₜ MobiusBand := by
  let : MetricSpace (Chord 2 2) := chordMetric (by norm_num)
  let f : C(Rect,Chord 2 2) := ⟨chart,continuous_chart⟩
  have q : IsQuotientMap f := .of_surjective_continuous chart_surjective continuous_chart
  let glue : MobiusBand ≃ₜ Quotient (Setoid.ker f) := Homeomorph.Quot.congrRight seam_iff
  exact (glue.trans (q.homeomorph (f := f))).symm

end
end Musiclib.Math.Geometry.VoiceLeading.Dyad
