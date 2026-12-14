import Math.SetTheory.CompactBijection
import Math.SetTheory.CompactSeparation
import Math.SetTheory.CompactUniqueness

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

include μ in
theorem tests_separate [T2Space G] : (tests G).SeparatesPoints := by
  intro x y h
  obtain ⟨V, hf, hv, f, hm, hne⟩ := separation μ x y h
  exact ⟨f, ⟨f, mem_tests.mpr ⟨V, hf, hv, hm⟩, rfl⟩, hne⟩

def gram (a b : tests G) := ∫ t, conj (a.val t) * b.val t ∂μ

private theorem gram_ext {a b : tests G} (he : ∀ c, gram μ c a = gram μ c b) : a = b := by
  have hi (c d : tests G) : Integrable (fun t ↦ conj (c.val t) * d.val t) μ :=
    (c.val.continuous.star.mul d.val.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply zero_of_gram_zero μ (a - b).val
  have hd (t : G) : (a - b).val t = a.val t - b.val t := rfl
  have hsub (c : tests G) : gram μ c (a - b) = gram μ c a - gram μ c b := by
    unfold gram
    simp only [hd, mul_sub]
    exact integral_sub (hi c a) (hi c b)
  exact (hsub (a - b)).trans (sub_eq_zero.mpr (he _))

variable {r s : G → ℂ} (hr : Integrable r μ) (hs : Integrable s μ) (hn : Nonsingular μ r)
  (e : correlation μ r =ᵐ[μ.prod μ] correlation μ s)

def transport : tests G ≃ₗ[ℂ] tests G :=
  (LinearEquiv.ofBijective (onTests μ hr) (onTests_bijective μ hr hn)).symm.trans
    (LinearEquiv.ofBijective (onTests μ hs) (onTests_bijective_of_correlation μ hr hs hn e))

theorem transport_apply (a : tests G) :
    transport μ hr hs hn e (onTests μ hr a) = onTests μ hs a := by
  simp only [transport, LinearEquiv.trans_apply, LinearEquiv.ofBijective_symm_apply_apply,
    LinearEquiv.ofBijective_apply]

theorem transport_gram (a b : tests G) :
    gram μ (transport μ hr hs hn e a) (transport μ hr hs hn e b) = gram μ a b := by
  obtain ⟨u, rfl⟩ := (onTests_bijective μ hr hn).2 a
  obtain ⟨v, rfl⟩ := (onTests_bijective μ hr hn).2 b
  rw [transport_apply, transport_apply]
  simp only [gram, onTests_apply]
  exact (moment_gram_eq μ u v hr hs hn e).symm

theorem transport_mul (a b : tests G) :
    transport μ hr hs hn e (a * b) = transport μ hr hs hn e a * transport μ hr hs hn e b := by
  apply gram_ext μ
  intro d
  obtain ⟨c, rfl⟩ := (transport μ hr hs hn e).surjective d
  rw [transport_gram]
  obtain ⟨u, rfl⟩ := (onTests_bijective μ hr hn).2 c
  obtain ⟨v, rfl⟩ := (onTests_bijective μ hr hn).2 a
  obtain ⟨w, rfl⟩ := (onTests_bijective μ hr hn).2 b
  rw [transport_apply, transport_apply, transport_apply]
  have prod (p q : tests G) (t : G) : (p * q).val t = p.val t * q.val t := rfl
  simp only [gram, prod, onTests_apply]
  exact moment_triple_eq μ u v w hr hs e

theorem transport_one : transport μ hr hs hn e 1 = 1 := by
  obtain ⟨a, ha⟩ := (transport μ hr hs hn e).surjective 1
  have h := transport_mul μ hr hs hn e 1 a
  rw [one_mul, ha, mul_one] at h
  exact h.symm

end Musiclib.Math.SetTheory.CompactTriple
