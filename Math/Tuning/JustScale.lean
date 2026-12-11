import Math.Tuning.EqualTemperament

/-! # Ordered just scales within one octave -/

namespace Musiclib.Math.Tuning

/-- A `p`-limit scale with `k + 1` degrees, starting at unison and omitting the upper octave. -/
structure JustScale (p k : ℕ) where
  degree : Fin (k + 1) → Ratio
  tonic : degree 0 = 1
  increasing : StrictMono (fun i ↦ (degree i).val)
  belowOctave : ∀ i, (degree i).val < 2
  degree_mem : ∀ i, degree i ∈ justGroup p

/-- The directed interval between any two scale degrees is again a `p`-limit ratio. -/
theorem JustScale.interval_mem {p k : ℕ} (s : JustScale p k) (i j : Fin (k + 1)) :
    s.degree j / s.degree i ∈ justGroup p :=
  (justGroup p).div_mem (s.degree_mem j) (s.degree_mem i)

/-- Exponents of (2,3,5) for the just major pentatonic degrees C, D, E, G, A. -/
private def pentatonicExponents (i : Fin 5) : Multiplicative (PrimeIndex 5 → ℤ) :=
  let e : ℤ × ℤ × ℤ := match i.val with
    | 0 => (0, 0, 0)
    | 1 => (-3, 2, 0)
    | 2 => (-2, 0, 1)
    | 3 => (-1, 1, 0)
    | _ => (0, -1, 1)
  Multiplicative.ofAdd fun q ↦
    if q.val.val = 2 then e.1 else if q.val.val = 3 then e.2.1 else e.2.2

private def pentatonicRatio (i : Fin 5) : Ratio := primeProduct 5 (pentatonicExponents i)

/-- Five degrees in the 5-limit just interval group. -/
def justPentatonic : JustScale 5 4 where
  degree := pentatonicRatio
  tonic := by decide +kernel
  increasing := by
    intro i j hij
    exact (by decide +kernel : ∀ a b : Fin 5, a < b →
      (pentatonicRatio a).val < (pentatonicRatio b).val) i j hij
  belowOctave := by decide +kernel
  degree_mem i := ⟨pentatonicExponents i, rfl⟩

theorem justPentatonic_ratios : List.ofFn (fun i ↦ (justPentatonic.degree i).val) =
    [1, 9/8, 5/4, 3/2, 5/3] := by decide +kernel

/-- Applying the 19-EDO tuning map gives integral steps for these same five ratios. -/
theorem justPentatonic_meantone19 : List.ofFn (fun i ↦ meantone19 (justPentatonic.degree i)) =
    [0, 3, 6, 11, 14] := by decide +kernel

end Musiclib.Math.Tuning
