import Math.NeoRiemannian.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-! # The twelve-tone Tonnetz as an abstract triangulation of a periodic grid -/

namespace Musiclib.Math.NeoRiemannian.Tonnetz

open Musiclib.Core Musiclib.Math.SetTheory Triad

/-- Nonempty faces are precisely subsets of the major and minor triads. -/
def complex : AbstractSimplicialComplex PitchClass12 where
  faces := {s | s.Nonempty ∧ ∃ c : Triad, s ⊆ pitches c}
  isRelLowerSet_faces := by
    rintro s ⟨hs, c, hc⟩
    exact ⟨hs, fun _ hsub hn => ⟨hn, c, hsub.trans hc⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty _, .major v, by simp [pitches]⟩

def triangles : Finset PcSet := Finset.univ.image pitches

def edges : Finset PcSet := Finset.univ.biUnion fun c : Triad => (pitches c).powersetCard 2

theorem faceCounts : Fintype.card PitchClass12 = 12 ∧ edges.card = 36 ∧ triangles.card = 24 := by
  decide +kernel

def commonEdge (c d : Triad) := pitches c ∩ pitches d

/-- The three common edges are exactly the three two-element faces of the original triad. -/
theorem plr_edges : ∀ c : Triad,
    {commonEdge c (P c), commonEdge c (L c), commonEdge c (R c)} = (pitches c).powersetCard 2 := by
  decide +kernel

/-- Across any such edge the neighboring triangle is precisely its contextual flip. -/
theorem edge_neighbors : ∀ c d : Triad,
    (commonEdge c d).card = 2 ↔ d = P c ∨ d = L c ∨ d = R c := by decide +kernel

/-- Four semitones to the right, three upward. Three columns and four rows give one period. -/
abbrev Grid := Fin 3 × Fin 4

def label (v : Grid) : PitchClass12 := 4 * (v.1.val : PitchClass12) + 3 * (v.2.val : PitchClass12)

theorem label_bijective : Function.Bijective label := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

/-- The two triangles separated by the ascending diagonal of each square. -/
inductive Half where | lower | upper
  deriving DecidableEq

instance : Fintype Half := ⟨{.lower, .upper}, by rintro (_ | _) <;> simp⟩

def cellTriad (v : Grid) : Half → Triad
  | .lower => .major (label v)
  | .upper => .minor (label v)

def corners (v : Grid) (h : Half) : PcSet :=
  let middle := match h with | .lower => (v.1 + 1, v.2) | .upper => (v.1, v.2 + 1)
  {label v, label middle, label (v.1 + 1, v.2 + 1)}

theorem cell_pitches : ∀ (v : Grid) (h : Half), corners v h = pitches (cellTriad v h) := by
  decide +kernel

theorem all_triangles_are_cells : ∀ c : Triad, ∃ v h, cellTriad v h = c := by decide +kernel

end Musiclib.Math.NeoRiemannian.Tonnetz
