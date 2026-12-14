import Math.SetTheory.Triple
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

structure Irreducible (G : Type*) [Group G] [TopologicalSpace G] (d : ℕ) where
  positive : 0 < d
  matrix : G →* Matrix (Fin d) (Fin d) ℂ
  continuous : ∀ i j, Continuous fun g ↦ matrix g i j
  unitary : ∀ g, (matrix g).conjTranspose * matrix g = 1
  irreducible : ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ g, ∀ v ∈ W, (matrix g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

variable (μ : Measure G)

def fourier (f : G → ℂ) {d : ℕ} (D : Irreducible G d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ∫ g, f g * conj (D.matrix g j i) ∂μ

def Nonsingular (f : G → ℂ) := ∀ d, ∀ D : Irreducible G d, IsUnit (fourier μ f D)

def trivialRep (G : Type*) [Group G] [TopologicalSpace G] : Irreducible G 1 where
  positive := Nat.zero_lt_one
  matrix := 1
  continuous _ _ := continuous_const
  unitary _ := by simp
  irreducible W _ := by
    by_cases h : W = ⊥
    · exact Or.inl h
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have h0 : v 0 ≠ 0 := by
      intro e
      apply hne
      funext i
      rw [Subsingleton.elim i 0]
      exact e
    right
    apply Submodule.eq_top_iff'.mpr
    intro w
    have eq : (w 0 / v 0) • v = w := by
      funext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    exact eq ▸ W.smul_mem (w 0 / v 0) hv

omit [IsTopologicalGroup G] [BorelSpace G] in
theorem integral_ne_zero {r : G → ℂ} (h : Nonsingular μ r) : (∫ g, r g ∂μ) ≠ 0 := by
  intro hz
  apply (h 1 (trivialRep G)).ne_zero
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [fourier, trivialRep, hz]

omit [IsTopologicalGroup G] [BorelSpace G] in
theorem fourier_congr {r s : G → ℂ} (h : r =ᵐ[μ] s) {d : ℕ} (D : Irreducible G d) :
    fourier μ r D = fourier μ s D := by
  ext i j
  apply integral_congr_ae
  filter_upwards [h] with g hg
  rw [hg]

def correlation (f : G → ℂ) (w : G × G) :=
  ∫ g, conj (f g) * f (g * w.1) * f (g * w.2) ∂μ

def Translate (r s : G → ℂ) := ∃ x : G, s =ᵐ[μ] fun g ↦ r (x * g)

def Reconstruction := ∀ r s : G → ℂ, Integrable r μ → Integrable s μ → Nonsingular μ r →
  correlation μ r =ᵐ[μ.prod μ] correlation μ s → Translate μ r s

variable [CompactSpace G] [T2Space G] [μ.IsHaarMeasure]

variable {d : ℕ} (D : Irreducible G d)

omit [IsTopologicalGroup G] [T2Space G] [μ.IsHaarMeasure] in
theorem integrable_entry {r : G → ℂ} (hr : Integrable r μ) (i j : Fin d) :
    Integrable (fun t ↦ r t * conj (D.matrix t j i)) μ := by
  have hc : Continuous (fun t ↦ conj (D.matrix t j i)) := (D.continuous j i).star
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hr.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun t ↦ hC t (Set.mem_univ t))

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem adjoint_shift (x t : G) :
    (D.matrix (x * t)).conjTranspose * D.matrix x = (D.matrix t).conjTranspose := by
  rw [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, D.unitary, Matrix.mul_one]

omit [T2Space G] in
theorem fourier_left {r : G → ℂ} (hr : Integrable r μ) (x : G) :
    fourier μ (fun g ↦ r (x * g)) D = fourier μ r D * D.matrix x := by
  ext i j
  let f (k : Fin d) (t : G) := r t * conj (D.matrix t k i) * D.matrix x k j
  have hi (k : Fin d) : Integrable (f k) μ := (integrable_entry μ D hr i k).mul_const _
  calc
    _ = ∫ t, ∑ k, f k (x * t) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      change r (x * t) * (D.matrix t).conjTranspose i j = _
      rw [← adjoint_shift D x t, Matrix.mul_apply, Finset.mul_sum]
      simp only [f, Matrix.conjTranspose_apply, Complex.star_def, mul_assoc]
    _ = ∫ t, ∑ k, f k t ∂μ := integral_mul_left_eq_self (μ := μ) (fun t ↦ ∑ k, f k t) x
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ ↦ hi k), Matrix.mul_apply]
      simp only [f, integral_mul_const, fourier, Matrix.of_apply]

omit [T2Space G] in
theorem matrix_eq_of_translate_eq {r : G → ℂ} (hr : Integrable r μ) (hn : Nonsingular μ r)
    {x y : G} (h : (fun g ↦ r (x * g)) =ᵐ[μ] fun g ↦ r (y * g)) :
    D.matrix x = D.matrix y := by
  apply (hn d D).mul_right_inj.mp
  rw [← fourier_left μ D hr x, ← fourier_left μ D hr y]
  exact fourier_congr μ h D

omit [T2Space G] in
theorem right_null (u : G) : Measure.QuasiMeasurePreserving (fun g ↦ g * u) μ μ := by
  refine ⟨measurable_mul_const u, ?_⟩
  rw [Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (fun g ↦ g * u)) μ]
  intro s hs
  simp [Measure.smul_apply, hs]

omit [T2Space G] in
theorem correlation_congr {r s : G → ℂ} (h : r =ᵐ[μ] s) : correlation μ r = correlation μ s := by
  funext w
  apply integral_congr_ae
  filter_upwards [h, (right_null μ w.1).ae_eq_comp h, (right_null μ w.2).ae_eq_comp h]
    with g hg hu hv
  simp only [Function.comp_apply] at hu hv
  rw [hg, hu, hv]

omit [CompactSpace G] [T2Space G] in
theorem correlation_left (r : G → ℂ) (x : G) :
    correlation μ (fun g ↦ r (x * g)) = correlation μ r := by
  funext w
  simpa only [correlation, mul_assoc] using integral_mul_left_eq_self (μ := μ)
    (fun g ↦ conj (r g) * r (g * w.1) * r (g * w.2)) x

omit [T2Space G] in
theorem translate_preserves {r s : G → ℂ} (h : Translate μ r s) :
    correlation μ r =ᵐ[μ.prod μ] correlation μ s := by
  obtain ⟨x,hx⟩ := h
  exact Eventually.of_forall fun w ↦ congrFun
    ((correlation_left μ r x).symm.trans (correlation_congr μ hx).symm) w

end Musiclib.Math.SetTheory.CompactTriple
