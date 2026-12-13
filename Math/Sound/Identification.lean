import Math.Observation
import Math.Sound.Spatial
import Math.Sound.VirtualPitch

noncomputable section
open Musiclib.Acoustics Musiclib.Core Musiclib.Math.Observation Set
namespace Musiclib.Sound.Identification

structure Source where
  spectrum : Spectrum
  pitch : Frequency
  fits : HarmonicFit spectrum pitch

def frequencies (s : Spectrum) : Set Frequency := Prod.fst '' (s.partials : Set Partial)

theorem fits_iff (s : Spectrum) (f : Frequency) : HarmonicFit s f ↔
    ∀ g ∈ frequencies s, ∃ n : ℕ, g.val = (n : ℝ) * f.val := by
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    exact h p hp
  · intro h p hp
    exact h _ ⟨p, hp, rfl⟩

def heard (x : Source) := frequencies x.spectrum

theorem transfer {x y : Source} (h : heard x = heard y) : HarmonicFit y.spectrum x.pitch := by
  rw [fits_iff]
  change ∀ g ∈ heard y, ∃ n : ℕ, g.val = (n : ℝ) * x.pitch.val
  rw [← h]
  exact (fits_iff _ _).mp x.fits

theorem greatest_decodes :
    let X := {x : Source // IsFundamental x.spectrum x.pitch}
    ∃! f, Factors (fun x : X ↦ heard x.val) (fun x : X ↦ x.val.pitch) f := by
  apply (unique_factor_iff _ _).mpr
  intro x y eq
  exact Subtype.ext (le_antisymm (y.2.2 _ (transfer eq)) (x.2.2 _ (transfer eq.symm)))

theorem octave_ambiguity (x : Source) : ∃ y, heard x = heard y ∧ y.pitch.val < x.pitch.val := by
  refine ⟨⟨x.spectrum, x.pitch / Frequency.octaveRatio, x.fits.suboctave⟩, rfl, ?_⟩
  change x.pitch.val / 2 < x.pitch.val
  linarith [x.pitch.2]

theorem missing_pair :
    let s := overtonePair ⟨100, by norm_num⟩ 1 0
    MissingFundamental s ⟨100, by norm_num⟩ ∧ HarmonicFit s ⟨50, by norm_num⟩ ∧
      ¬ IsFundamental s ⟨50, by norm_num⟩ := by
  have eq : (⟨100, by norm_num⟩ : Frequency) / Frequency.octaveRatio = ⟨50, by norm_num⟩ := by
    apply Subtype.ext
    change (100 : ℝ) / 2 = 50
    norm_num
  rw [← eq]
  exact ⟨missing_100Hz, missing_100Hz.1.1.suboctave, missing_100Hz.1.suboctave_not_fundamental⟩

def cues (r : ReceiverPair) (ears : ℝ → Binaural) (θ : ℝ) : ℝ × ℝ :=
  (r.itd θ, (ears θ).ild)

theorem same_cues (r : ReceiverPair) (ears : ℝ → Binaural) (θ φ : ℝ) :
    cues r ears θ = cues r ears φ ↔
      Real.sin θ = Real.sin φ ∧ (ears θ).ild = (ears φ).ild := by
  simp only [cues, Prod.mk.injEq, ReceiverPair.itd, mul_right_inj' r.maxDelay_pos.ne']

theorem directions_iff (r : ReceiverPair) (ears : ℝ → Binaural) (D : Set ℝ) :
    InjOn (cues r ears) D ↔ ∀ θ ∈ D, ∀ φ ∈ D, θ ≠ φ → Real.sin θ = Real.sin φ →
      (ears θ).ild ≠ (ears φ).ild := by
  constructor
  · intro inj θ hθ φ hφ ne e he
    exact ne (inj hθ hφ ((same_cues _ _ _ _).mpr ⟨e, he⟩))
  · intro h θ hθ φ hφ he
    obtain ⟨hs, hl⟩ := (same_cues _ _ _ _).mp he
    by_contra ne
    exact h θ hθ φ hφ ne hs hl

theorem frontal (r : ReceiverPair) (ears : ℝ → Binaural) :
    InjOn (cues r ears) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro θ hθ φ hφ he
  exact Real.strictMonoOn_sin.injOn hθ hφ ((same_cues _ _ _ _).mp he).1

theorem front_back (r : ReceiverPair) (m : Measurement) :
    let ears := fun _ : ℝ ↦ Binaural.mk m m rfl
    cues r ears 0 = cues r ears Real.pi ∧ (0 : ℝ) ≠ Real.pi := by
  exact ⟨(same_cues _ _ _ _).mpr ⟨by simp, rfl⟩, Real.pi_pos.ne⟩

def unsigned (r : ReceiverPair) (θ : ℝ) (b : Binaural) := (|r.itd θ|, |b.ild|)

theorem left_right (r : ReceiverPair) (b : Binaural) :
    unsigned r (-(Real.pi / 2)) b.swap = unsigned r (Real.pi / 2) b ∧
      r.itd (-(Real.pi / 2)) ≠ r.itd (Real.pi / 2) := by
  simp only [unsigned, r.itd_mirror, Binaural.ild_swap, abs_neg, r.itd_side]
  exact ⟨trivial, ne_of_lt (by linarith [r.maxDelay_pos])⟩

def simultaneous {α : Type} (onset : α → ℝ) (i j : α) := onset i = onset j

theorem onset_partition {α β : Type} (source : α → β) (time : β → ℝ) :
    (∀ i j, simultaneous (time ∘ source) i j ↔ source i = source j) ↔
      InjOn time (range source) := by
  constructor
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    exact (h i j).mp e
  · intro h i j
    exact ⟨fun e ↦ h (mem_range_self i) (mem_range_self j) e, congrArg time⟩

theorem onset_collision :
    (fun _ : Bool ↦ (0 : ℝ)) ∘ id = (fun _ : Unit ↦ (0 : ℝ)) ∘ (fun _ : Bool ↦ ()) ∧
    id true ≠ id false ∧ (fun _ : Bool ↦ ()) true = (fun _ : Bool ↦ ()) false :=
  ⟨rfl, by decide, rfl⟩

end Musiclib.Sound.Identification
