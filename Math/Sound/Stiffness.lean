import Math.Sound.Waves

noncomputable section
open Real
namespace Musiclib.Sound.Waves

def Pinned (L : ℝ) (u : ℝ → ℝ → ℝ) := ∀ t,
  u 0 t = 0 ∧ u L t = 0 ∧ second (fun x ↦ u x t) 0 = 0 ∧ second (fun x ↦ u x t) L = 0

theorem pinned {L : ℝ} (h : 0 < L) (n : ℕ) (ω θ : ℝ) :
    Pinned L (motion (full L n) 0 ω θ) := by
  intro t
  have eq : (fun x ↦ motion (full L n) 0 ω θ x t) =
      fun x ↦ tone ω θ t * tone (full L n) 0 x := funext fun _ ↦ mul_comm _ _
  have zero : tone (full L n) 0 0 = 0 := by simp [tone]
  rw [eq, scaled_second, scaled_second]
  simp [motion, zero, full_end h]

def inharmonicity (s : StringModel) (B₄ : ℝ) : ℝ :=
  π ^ 2 * B₄ / (s.speed ^ 2 * s.length ^ 2)

def partialHz (s : StringModel) (B : ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * s.fundamental.val * √(1 + B * (n + 1 : ℝ) ^ 2)

theorem round_string (s : StringModel) (E d : ℝ) :
    inharmonicity s (π * E * d ^ 4 / (64 * s.linearDensity)) =
      π ^ 3 * E * d ^ 4 / (64 * s.tension * s.length ^ 2) := by
  have hμ := s.density_pos
  have ht := s.tension_pos
  have hl := s.length_pos
  rw [inharmonicity, StringModel.speed, Real.sq_sqrt (div_pos ht hμ).le]
  field_simp
  ring

theorem angular_frequency (s : StringModel) (B₄ : ℝ) (n : ℕ) :
    let k := full s.length n
    √(s.speed ^ 2 * k ^ 2 + B₄ * k ^ 4) = 2 * π * partialHz s (inharmonicity s B₄) n := by
  let k := full s.length n
  have hs := s.speed_pos
  have hl := s.length_pos
  have hk : 0 < k := by unfold k full; positivity
  have he : s.speed ^ 2 * k ^ 2 + B₄ * k ^ 4 =
      (s.speed * k) ^ 2 * (1 + inharmonicity s B₄ * (n + 1 : ℝ) ^ 2) := by
    unfold inharmonicity k full
    field_simp
    ring
  change √(s.speed ^ 2 * k ^ 2 + B₄ * k ^ 4) = _
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hs hk).le]
  have hf : s.speed * k = 2 * π * (harmonic s.fundamental n).val := (fixed s n 0).2.2
  rw [hf, partialHz]
  simp only [harmonic]
  ring

theorem stiff_string (s : StringModel) {B₄ : ℝ} (hb : 0 ≤ B₄) (n : ℕ) (θ : ℝ) :
    let k := full s.length n
    let ω := 2 * π * partialHz s (inharmonicity s B₄) n
    let u := motion k 0 ω θ
    Equation s.speed B₄ u ∧ Pinned s.length u ∧ (s.speed * k < ω ↔ 0 < B₄) := by
  have hl := s.length_pos
  have hk : 0 < full s.length n := by unfold full; positivity
  have h := stiff s.speed_pos hk hb 0 θ
  dsimp only at h ⊢
  rw [angular_frequency] at h
  exact ⟨h.1, pinned hl _ _ _, h.2⟩

theorem first_partial (s : StringModel) (B : ℝ) :
    partialHz s B 0 = s.fundamental.val * √(1 + B) := by simp [partialHz]

theorem ratio_to_first (s : StringModel) {B : ℝ} (hb : 0 ≤ B) (n : ℕ) :
    partialHz s B n / partialHz s B 0 =
      (n + 1 : ℝ) * √((1 + B * (n + 1 : ℝ) ^ 2) / (1 + B)) := by
  rw [first_partial, partialHz, Real.sqrt_div (by positivity)]
  rw [mul_comm (n + 1 : ℝ) s.fundamental.val, mul_assoc,
    mul_div_mul_left _ _ s.fundamental.2.ne', mul_div_assoc]

theorem first_shift (s : StringModel) {B : ℝ} (hb : 0 < B) :
    s.fundamental.val < partialHz s B 0 := by
  rw [first_partial]
  apply lt_mul_of_one_lt_right s.fundamental.2
  rw [Real.lt_sqrt zero_le_one, one_pow]
  exact lt_add_of_pos_right _ hb

end Musiclib.Sound.Waves
