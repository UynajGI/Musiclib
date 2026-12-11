import Math.Geometry.VoiceLeading
import Mathlib.Topology.Homeomorph.Quotient

/-! # Stabilizers and local quotient neighborhoods -/

namespace Musiclib.Math.Geometry.VoiceLeading
open scoped ENNReal
noncomputable section

variable {n : ℕ} {p : ℝ≥0∞}

/-- Exactly the permutations preserving each fiber of the pitch-class map. -/
def stabilizer (x : Voicing n p) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {e | ∀ i, x (e i) = x i}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb i := (ha (b i)).trans (hb i)
  inv_mem' {a} ha i := by simpa using (ha (a.symm i)).symm

private theorem fixes_iff (x : Voicing n p) (e : Equiv.Perm (Fin n)) :
    reorder e x = x ↔ e ∈ stabilizer x := by
  constructor
  · exact fun h i ↦ congrArg (fun y : Voicing n p ↦ y i) h
  · exact fun h ↦ congrArg (WithLp.toLp p) (funext h)

/-- A stabilizer is nontrivial precisely when two distinct voices coincide in pitch class. -/
theorem collision_iff (x : Voicing n p) : (∃ e ∈ stabilizer x, e ≠ 1) ↔
    ∃ i j : Fin n, i ≠ j ∧ x i = x j := by
  constructor
  · rintro ⟨e,he,hne⟩
    have moved : ∃ i, e i ≠ i := by
      by_contra! h; exact hne (Equiv.ext h)
    obtain ⟨i,hi⟩ := moved
    exact ⟨e i,i,hi,he i⟩
  · rintro ⟨i,j,hij,hx⟩
    refine ⟨Equiv.swap i j, ?_, ?_⟩
    · intro a
      by_cases h : a=i
      · subst a; simpa using hx.symm
      · by_cases g : a=j
        · subst a; simpa using hx
        · rw [Equiv.swap_apply_of_ne_of_ne h g]
    · intro h
      have he := congrArg (fun e : Equiv.Perm (Fin n) ↦ e i) h
      exact hij (by simpa [eq_comm] using he)

variable [Fact (1 ≤ p)]

private theorem separatingRadius (x : Voicing n p) : ∃ ε : ℝ, 0 < ε ∧
    ∀ e : Equiv.Perm (Fin n), e ∉ stabilizer x → 2*ε < dist x (reorder e x) := by
  classical
  let moved := Finset.univ.filter (fun e : Equiv.Perm (Fin n) ↦ e ∉ stabilizer x)
  by_cases h : moved.Nonempty
  · obtain ⟨e,he,hmin⟩ := Finset.exists_min_image moved (fun g ↦ dist x (reorder g x)) h
    have hn : e ∉ stabilizer x := (Finset.mem_filter.mp he).2
    have hd : 0 < dist x (reorder e x) := dist_pos.mpr (fun hz ↦ hn ((fixes_iff _ _).mp hz.symm))
    refine ⟨dist x (reorder e x)/3,by positivity,?_⟩
    intro f hf
    have := hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ f,hf⟩)
    linarith
  · exact ⟨1,by norm_num,fun e he ↦ False.elim (h ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩)⟩

/-- On a small enough ball, only permutations fixing the center identify points. -/
theorem local_orbit (hp : 0 < p.toReal) (x : Voicing n p) : ∃ ε : ℝ, 0 < ε ∧
    ∀ u ∈ Metric.closedBall x ε, ∀ v ∈ Metric.closedBall x ε,
    chord u = chord v ↔ ∃ e ∈ stabilizer x, v = reorder e u := by
  obtain ⟨ε,hε,sep⟩ := separatingRadius x
  refine ⟨ε,hε,?_⟩
  intro u hu v hv
  constructor
  · intro h
    obtain ⟨e,he⟩ := Quotient.exact h
    refine ⟨e,?_,he⟩
    by_contra hm
    have far := sep e hm
    have near := dist_triangle x (reorder e u) (reorder e x)
    rw [reorder_dist hp, ← he, dist_comm x v] at near
    have dv : dist v x ≤ ε := hv
    have du : dist u x ≤ ε := hu
    linarith
  · rintro ⟨e,_,h⟩; exact Quotient.sound ⟨e,h⟩

theorem image_closedBall (hp : 0 < p.toReal) (x : Voicing n p) (r : ℝ) :
    chord '' Metric.closedBall x r = {z | distance hp (chord x) z ≤ r} := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (minDist_le x u (Equiv.refl _)).trans (by rwa [reorder_id,dist_comm])
  · induction z using Quotient.inductionOn with | _ y =>
      intro h
      let e := matching x y
      refine ⟨reorder e y, ?_, (Quotient.sound (s := equivalence n p) ⟨e,rfl⟩).symm⟩
      change dist (reorder e y) x ≤ r
      rw [dist_comm]; exact h

def localRelation (x : Voicing n p) (r : ℝ) (a b : Metric.closedBall x r) : Prop :=
  ∃ e ∈ stabilizer x, b.val = reorder e a.val

open Topology

/-- A closed chord neighborhood is the ordered ball modulo its center's stabilizer. -/
theorem stabilizer_neighborhood (hp : 0 < p.toReal) (x : Voicing n p) : ∃ r : ℝ, 0 < r ∧
    Nonempty ((Quot (localRelation x r)) ≃ₜ {z : Chord n p // distance hp (chord x) z ≤ r}) := by
  obtain ⟨r,hr,scope⟩ := local_orbit hp x
  refine ⟨r,hr,?_⟩
  let : MetricSpace (Chord n p) := chordMetric hp
  let : Fact (0 < (12:ℝ)) := ⟨by norm_num⟩
  let : CompactSpace (Voicing n p) := (PiLp.homeomorph p (fun _ : Fin n ↦ AddCircle (12:ℝ))).symm.compactSpace
  let : CompactSpace (Metric.closedBall x r) := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let U := {z : Chord n p // distance hp (chord x) z ≤ r}
  have mem (a : Metric.closedBall x r) : distance hp (chord x) (chord a.val) ≤ r := by
    apply (minDist_le x a.val (Equiv.refl _)).trans
    rw [reorder_id, dist_comm]; exact a.property
  let f : C(Metric.closedBall x r, U) :=
    ⟨fun a ↦ ⟨chord a.val,mem a⟩,(continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Function.Surjective f := by
    intro z
    have hz : z.val ∈ chord '' Metric.closedBall x r := by rw [image_closedBall]; exact z.property
    obtain ⟨a,ha,he⟩ := hz
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  have kernel (a b : Metric.closedBall x r) : localRelation x r a b ↔ f a = f b := by
    constructor
    · intro h; exact Subtype.ext ((scope _ a.property _ b.property).mpr h)
    · intro h; exact (scope _ a.property _ b.property).mp (congrArg Subtype.val h)
  have q : IsQuotientMap f := .of_surjective_continuous onto f.continuous
  let changeRel : Quot (localRelation x r) ≃ₜ Quotient (Setoid.ker f) := Homeomorph.Quot.congrRight kernel
  exact ⟨changeRel.trans (q.homeomorph (f := f))⟩

end
end Musiclib.Math.Geometry.VoiceLeading
