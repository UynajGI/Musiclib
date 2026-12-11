import Math.NeoRiemannian.Tonnetz
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Quotient

/-! # Realization of the periodic Tonnetz by gluing 24 closed triangles -/

namespace Musiclib.Math.NeoRiemannian.Tonnetz

open Topology Set

abbrev UnitSide := Set.Icc (0 : ℝ) 1

/-- The rising diagonal cuts the closed square into two Euclidean triangles. -/
def Triangle (h : Half) := {z : UnitSide × UnitSide // match h with
  | .lower => z.2 ≤ z.1
  | .upper => z.1 ≤ z.2}

instance (h : Half) : TopologicalSpace (Triangle h) := inferInstanceAs (TopologicalSpace (Subtype _))

instance (h : Half) : CompactSpace (Triangle h) := by
  cases h with
  | lower =>
    exact isCompact_iff_compactSpace.mp (isClosed_le (continuous_snd (X := UnitSide)) continuous_fst).isCompact
  | upper =>
    exact isCompact_iff_compactSpace.mp (isClosed_le (continuous_fst (X := UnitSide)) continuous_snd).isCompact

/-- Disjoint union of the closed triangular patches of the three-by-four grid. -/
abbrev Patches := Σ c : Grid × Half, Triangle c.2

/-- Put a point of a triangular patch into its cell in the fundamental rectangle. -/
def planePoint (p : Patches) : ℝ × ℝ :=
  ((p.1.1.1.val : ℝ) + p.2.val.1.val, (p.1.1.2.val : ℝ) + p.2.val.2.val)

/-- Glue coincident planar points and seams separated by periods (3,0) and (0,4). -/
def Glued (a b : Patches) : Prop :=
  (∃ m : ℤ, m • (3 : ℝ) = (planePoint a).1 - (planePoint b).1) ∧
  (∃ n : ℤ, n • (4 : ℝ) = (planePoint a).2 - (planePoint b).2)

/-- The quotient topology on the face gluing of all 24 triangles. -/
abbrev Realization := Quot Glued

/-- The diagonal endpoints and the remaining corner of either triangle. -/
inductive Corner where | origin | middle | diagonal

def cornerOffset (h : Half) : Corner → Fin 2 × Fin 2
  | .origin => (0, 0)
  | .middle => match h with | .lower => (1, 0) | .upper => (0, 1)
  | .diagonal => (1, 1)

private def endpoint (i : Fin 2) : UnitSide :=
  ⟨(i.val : ℝ), by positivity, by exact_mod_cast (show i.val ≤ 1 by omega)⟩

/-- Actual Euclidean corner in the closed triangular patch. -/
def cornerPoint (h : Half) (k : Corner) : Triangle h :=
  ⟨(endpoint (cornerOffset h k).1, endpoint (cornerOffset h k).2), by
    cases h <;> cases k <;> norm_num [cornerOffset, endpoint, Subtype.mk_le_mk]⟩

/-- Grid vertex after reducing the coordinates of a corner modulo 3 and 4. -/
def gridCorner (v : Grid) (h : Half) (k : Corner) : Grid :=
  (Fin.ofNat 3 (v.1.val + (cornerOffset h k).1.val),
   Fin.ofNat 4 (v.2.val + (cornerOffset h k).2.val))

private theorem wrap (n i d : ℕ) : ∃ m : ℤ,
    m • (n : ℝ) = (i : ℝ) + (d : ℝ) - (((i + d) % n : ℕ) : ℝ) := by
  refine ⟨((i + d) / n : ℕ), ?_⟩
  rw [zsmul_eq_mul, Int.cast_natCast, eq_sub_iff_add_eq, mul_comm, add_comm]
  exact_mod_cast Nat.mod_add_div (i + d) n

/-- A grid vertex viewed as a point in the realization. -/
def gridVertex (v : Grid) : Realization := Quot.mk Glued ⟨(v, .lower), cornerPoint .lower .origin⟩

/-- Each corner glues to its grid vertex, including across seams. -/
theorem corner_gluing (v : Grid) (h : Half) (k : Corner) :
    (Quot.mk Glued ⟨(v, h), cornerPoint h k⟩ : Realization) = gridVertex (gridCorner v h k) := by
  apply Quot.sound
  simpa [Glued, planePoint, gridCorner, cornerPoint, endpoint, cornerOffset, Fin.ofNat] using
    And.intro (wrap 3 v.1.val (cornerOffset h k).1.val) (wrap 4 v.2.val (cornerOffset h k).2.val)

/-- The three glued grid vertices carry precisely the pitch classes of the cell's triad. -/
theorem corner_labels : ∀ (v : Grid) (h : Half),
    {label (gridCorner v h .origin), label (gridCorner v h .middle),
      label (gridCorner v h .diagonal)} = Triad.pitches (cellTriad v h) := by decide +kernel

/-- The labelled corners of the closed patches recover exactly the faces of the abstract Tonnetz. -/
theorem mem_complex_iff (s : Musiclib.Math.SetTheory.PcSet) : s ∈ complex.faces ↔
    s.Nonempty ∧ ∃ v h, s ⊆ {label (gridCorner v h .origin), label (gridCorner v h .middle),
      label (gridCorner v h .diagonal)} := by
  simp_rw [corner_labels]
  constructor
  · rintro ⟨hs, c, hc⟩
    obtain ⟨v, h, rfl⟩ := all_triangles_are_cells c
    exact ⟨hs, v, h, hc⟩
  · rintro ⟨hs, v, h, hc⟩
    exact ⟨hs, cellTriad v h, hc⟩

private abbrev Periods := AddCircle (3 : ℝ) × AddCircle (4 : ℝ)

private def project (p : Patches) : Periods := ((planePoint p).1, (planePoint p).2)

private theorem continuous_project : Continuous project := by
  apply continuous_sigma
  intro c
  apply Continuous.prodMk
  · apply (AddCircle.continuous_mk' (3 : ℝ)).comp
    change Continuous (fun z : Triangle c.2 => (c.1.1.val : ℝ) + z.val.1.val)
    fun_prop
  · apply (AddCircle.continuous_mk' (4 : ℝ)).comp
    change Continuous (fun z : Triangle c.2 => (c.1.2.val : ℝ) + z.val.2.val)
    fun_prop

private theorem cell_position (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : x < n) :
    ∃ i : Fin n, ∃ u : UnitSide, (i.val : ℝ) + u.val = x := by
  have hi : ⌊x⌋₊ < n := (Nat.floor_lt hx).mpr hn
  refine ⟨⟨⌊x⌋₊, hi⟩, ⟨x - ⌊x⌋₊, sub_nonneg.mpr (Nat.floor_le hx), ?_⟩, ?_⟩
  · linarith [Nat.lt_floor_add_one x]
  · simp

private theorem project_surjective : Function.Surjective project := by
  rintro ⟨a, b⟩
  let : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  let x := AddCircle.equivIco (3 : ℝ) 0 a
  let y := AddCircle.equivIco (4 : ℝ) 0 b
  obtain ⟨i, u, hu⟩ := cell_position 3 x x.property.1 (by simpa using x.property.2)
  obtain ⟨j, v, hv⟩ := cell_position 4 y y.property.1 (by simpa using y.property.2)
  have finish (h : Half) (z : Triangle h) (hz : z.val = (u, v)) :
      project ⟨((i, j), h), z⟩ = (a, b) := by
    simp [project, planePoint, hz, hu, hv, x, y]
  rcases le_total v u with hlo | hup
  · exact ⟨_, finish .lower ⟨(u, v), hlo⟩ rfl⟩
  · exact ⟨_, finish .upper ⟨(u, v), hup⟩ rfl⟩

private theorem glued_iff (a b : Patches) : Glued a b ↔ project a = project b := by
  have period (p x y : ℝ) : (∃ m : ℤ, m • p = x - y) ↔ (x : AddCircle p) = (y : AddCircle p) := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, sub_eq_zero]
  rw [Prod.ext_iff]
  exact and_congr (period _ _ _) (period _ _ _)

/-- The quotient keeps all twelve labelled grid vertices distinct. -/
theorem gridVertex_injective : Function.Injective gridVertex := by
  intro v w he
  let descended : Realization → Periods := Quot.lift project (fun a b => (glued_iff a b).mp)
  have h := congrArg descended he
  have coord (n : ℕ) (i j : Fin n)
      (hij : (((i.val : ℝ) : AddCircle (n : ℝ))) = ((j.val : ℝ) : AddCircle (n : ℝ))) : i = j := by
    let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast Nat.zero_lt_of_lt i.isLt⟩
    have bounds (k : Fin n) : (k.val : ℝ) ∈ Ico 0 (0 + (n : ℝ)) :=
      ⟨by positivity, by rw [zero_add]; exact_mod_cast k.isLt⟩
    have hrep := congrArg (AddCircle.equivIco (n : ℝ) 0) hij
    rw [AddCircle.equivIco_coe_eq (bounds i), AddCircle.equivIco_coe_eq (bounds j)] at hrep
    have hval : (i.val : ℝ) = (j.val : ℝ) := congrArg Subtype.val hrep
    exact Fin.ext (by exact_mod_cast hval)
  apply Prod.ext
  · apply coord 3
    simpa [descended, gridVertex, project, planePoint, cornerPoint, endpoint, cornerOffset] using congrArg Prod.fst h
  · apply coord 4
    simpa [descended, gridVertex, project, planePoint, cornerPoint, endpoint, cornerOffset] using congrArg Prod.snd h

/-- The quotient is homeomorphic to the product of two standard unit circles. -/
noncomputable def realizationHomeomorphTorus : Realization ≃ₜ Circle × Circle :=
  let f : C(Patches, Periods) := ⟨project, continuous_project⟩
  have q : IsQuotientMap f := .of_surjective_continuous project_surjective continuous_project
  let glue : Realization ≃ₜ Quotient (Setoid.ker f) := Homeomorph.Quot.congrRight glued_iff
  glue.trans <| (q.homeomorph (f := f)).trans <|
    (AddCircle.homeomorphCircle (by norm_num : (3 : ℝ) ≠ 0)).prodCongr
      (AddCircle.homeomorphCircle (by norm_num : (4 : ℝ) ≠ 0))

end Musiclib.Math.NeoRiemannian.Tonnetz
