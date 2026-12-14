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

def correlation (f : G → ℂ) (w : G × G) :=
  ∫ g, conj (f g) * f (g * w.1) * f (g * w.2) ∂μ

def Translate (r s : G → ℂ) := ∃ x : G, s =ᵐ[μ] fun g ↦ r (x * g)

def Reconstruction := ∀ r s : G → ℂ, Integrable r μ → Integrable s μ → Nonsingular μ r →
  correlation μ r =ᵐ[μ.prod μ] correlation μ s → Translate μ r s

variable [CompactSpace G] [T2Space G] [μ.IsHaarMeasure]

theorem right_null (u : G) : Measure.QuasiMeasurePreserving (fun g ↦ g * u) μ μ := by
  refine ⟨measurable_mul_const u, ?_⟩
  rw [Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (fun g ↦ g * u)) μ]
  intro s hs
  simp [Measure.smul_apply, hs]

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

theorem translate_preserves {r s : G → ℂ} (h : Translate μ r s) :
    correlation μ r =ᵐ[μ.prod μ] correlation μ s := by
  obtain ⟨x,hx⟩ := h
  exact Eventually.of_forall fun w ↦ congrFun
    ((correlation_left μ r x).symm.trans (correlation_congr μ hx).symm) w

end Musiclib.Math.SetTheory.CompactTriple
