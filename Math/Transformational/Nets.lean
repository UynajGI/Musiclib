import Math.Transformational.Spanning

namespace Musiclib.Transformational.KNet.Labels.Example
open Musiclib.Math.SetTheory Musiclib.Core

inductive Vertex where
  | low | high
  deriving DecidableEq

instance : Fintype Vertex := ⟨{.low,.high}, by intro v; cases v <;> simp⟩

inductive Arc : Vertex → Vertex → Type where
  | hold : Arc .low .high
  | extra : Arc .low .high
  | mirror : Arc .low .low

instance : Quiver Vertex := ⟨Arc⟩

theorem connected : Weak Vertex := by
  change ∀ a b : Vertex, Nonempty (Walk a b)
  intro a b
  cases a <;> cases b
  · exact ⟨.nil⟩
  · exact ⟨.cons .nil (Sum.inl Arc.hold)⟩
  · exact ⟨.cons .nil (Sum.inr Arc.hold)⟩
  exact ⟨.nil⟩

def network (g : TI) : Labels Vertex TI where
  edge {u v} e := match (show Arc u v from e) with
    | .hold => 1
    | .extra => g
    | .mirror => I 0

theorem solves_iff (g : TI) (a : Vertex → PitchClass12) :
    (network g).Solves a ↔ a .low = a .high ∧ g • a .low = a .low ∧ I 0 • a .low = a .low := by
  constructor
  · intro h
    have e : (1 : TI) • a .low = a .high := h (u := .low) (v := .high) Arc.hold
    rw [one_smul] at e
    have f : g • a .low = a .high := h (u := .low) (v := .high) Arc.extra
    exact ⟨e,f.trans e.symm,h (u := .low) (v := .low) Arc.mirror⟩
  rintro ⟨e,f,s⟩ u v edge
  change Arc u v at edge
  cases edge with
  | hold => exact (one_smul TI _).trans e
  | extra => exact f.trans e
  | mirror => exact s

theorem root_iff (tr : Tree Vertex.high) (g : TI) (b : PitchClass12) :
    tr.Common (network g) b ↔ g • b = b ∧ (b = 0 ∨ b = 6) := by
  let L := network g
  rw [← tr.loops]
  constructor
  · intro h
    let a : Vertex → PitchClass12 := fun v ↦ tr.weight L v • b
    have solved : L.Solves a := ((tr.routes L).fixed_iff b).mp h
    obtain ⟨eq,fixed,axis⟩ := (solves_iff g a).mp solved
    have top : a .high = b := by
      change tr.weight L .high • b = b
      rw [tr.unit, one_smul]
    rw [eq, top] at fixed axis
    exact ⟨fixed,(self_loops.1 b).mp axis⟩
  rintro ⟨hg,hb⟩
  have sol : L.Solves (fun _ ↦ b) := by
    intro u v e
    exact (solves_iff g (fun _ : Vertex ↦ b)).mpr ⟨rfl,hg,(self_loops.1 b).mpr hb⟩ e
  intro u v e
  exact ((tr.routes L).solutions (X := PitchClass12) ⟨fun _ ↦ b,sol⟩).property e

theorem parallel_loops :
    let tr := spanning connected Vertex.high
    (∀ b : PitchClass12, tr.Common (network 1) b ↔ b = 0 ∨ b = 6) ∧
    (¬∃ b : PitchClass12, tr.Common (network (T 1)) b) ∧ I 0 ≠ 1 := by
  refine ⟨fun b ↦ ?_, ?_, self_loops.2.1⟩
  · rw [root_iff, one_smul, and_iff_right rfl]
  rintro ⟨b,h⟩
  exact self_loops.2.2 b ((root_iff _ _ b).mp h).1

end Musiclib.Transformational.KNet.Labels.Example
