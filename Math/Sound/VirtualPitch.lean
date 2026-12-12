import Math.Sound.Modes

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

/-- 频率均为正数，因而满足等式的谐波次数自动为正。 -/
def HarmonicFit (S : Spectrum) (f : Frequency) : Prop :=
  ∀ p ∈ S.partials, ∃ n : ℕ, p.1.val = (n : ℝ) * f.val

def IsFundamental (S : Spectrum) (f : Frequency) : Prop :=
  HarmonicFit S f ∧ ∀ g, HarmonicFit S g → g.val ≤ f.val

def MissingFundamental (S : Spectrum) (f : Frequency) : Prop :=
  IsFundamental S f ∧ ∀ p ∈ S.partials, p.1 ≠ f

theorem IsFundamental.unique {S : Spectrum} {f g : Frequency}
    (hf : IsFundamental S f) (hg : IsFundamental S g) : f = g :=
  Subtype.ext (le_antisymm (hg.2 f hf.1) (hf.2 g hg.1))

theorem HarmonicFit.suboctave {S : Spectrum} {f : Frequency} (h : HarmonicFit S f) :
    HarmonicFit S (f / Frequency.octaveRatio) := by
  intro p hp
  obtain ⟨n, hn⟩ := h p hp
  refine ⟨2 * n, ?_⟩
  change p.1.val = ((2 * n : ℕ) : ℝ) * (f.val / 2)
  rw [hn]
  push_cast
  ring

theorem IsFundamental.suboctave_not_fundamental {S : Spectrum} {f : Frequency}
    (h : IsFundamental S f) : ¬ IsFundamental S (f / Frequency.octaveRatio) := by
  intro h'
  have he := h'.2 f h.1
  change f.val ≤ f.val / 2 at he
  linarith [f.2]

theorem fundamental_of_spacing {S : Spectrum} {f : Frequency} (h : HarmonicFit S f)
    {p q : Partial} (hp : p ∈ S.partials) (hq : q ∈ S.partials)
    (hd : q.1.val - p.1.val = f.val) : IsFundamental S f := by
  refine ⟨h, ?_⟩
  intro g hg
  obtain ⟨i, hi⟩ := hg p hp
  obtain ⟨j, hj⟩ := hg q hq
  have hij : i < j := by
    by_contra! hji
    have hle : (j : ℝ) ≤ i := by exact_mod_cast hji
    have := mul_le_mul_of_nonneg_right hle g.2.le
    linarith [f.2]
  have hs : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have := mul_le_mul_of_nonneg_right hs g.2.le
  linarith

theorem fundamental_of_present {S : Spectrum} {f : Frequency} (h : HarmonicFit S f)
    {a : Amplitude} (ha : (f, a) ∈ S.partials) : IsFundamental S f := by
  refine ⟨h, ?_⟩
  intro g hg
  obtain ⟨i, hi⟩ := hg (f, a) ha
  change f.val = (i : ℝ) * g.val at hi
  cases i with
  | zero => simp [f.2.ne'] at hi
  | succ n =>
    rw [hi, Nat.cast_succ, add_mul, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) g.2.le)

theorem harmonicSpectrum_fundamental {n : ℕ} (f : Frequency) (a : Fin (n + 1) → Amplitude) :
    IsFundamental (harmonicSpectrum f a) f := by
  apply fundamental_of_present (a := a 0)
  · intro p hp
    simp only [harmonicSpectrum, stretchedSpectrum, Finset.mem_image, Real.rpow_one] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact ⟨i.val + 1, by simp⟩
  · simpa using harmonic_mem f a 0

theorem harmonic_multiple (f : Frequency) (i : ℕ) :
    ∃ n : ℕ, (harmonic f i).val = (n : ℝ) * f.val :=
  ⟨i.succ, by simp only [harmonic, Nat.cast_succ]⟩

def overtonePair (f : Frequency) (a : Amplitude) (k : ℕ) : Spectrum := by
  classical
  exact ⟨{(harmonic f (k + 1), a), (harmonic f (k + 2), a)},
    ⟨(harmonic f (k + 1), a), Finset.mem_insert_self _ _⟩⟩

theorem overtonePair_missing (f : Frequency) (a : Amplitude) (k : ℕ) :
    MissingFundamental (overtonePair f a k) f := by
  classical
  constructor
  · refine fundamental_of_spacing (p := (harmonic f (k + 1), a))
      (q := (harmonic f (k + 2), a)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [overtonePair, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact harmonic_multiple f (k + 1)
      · exact harmonic_multiple f (k + 2)
    · simp [overtonePair]
    · simp [overtonePair]
    · simp [harmonic]
      ring
  · intro p hp
    simp only [overtonePair, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa using (harmonic_strictMono f (show 0 < k + 1 by omega)).ne'
    · simpa using (harmonic_strictMono f (show 0 < k + 2 by omega)).ne'

theorem missing_100Hz :
    MissingFundamental (overtonePair ⟨100, by norm_num⟩ 1 0) ⟨100, by norm_num⟩ :=
  overtonePair_missing _ _ _

end Musiclib.Sound
