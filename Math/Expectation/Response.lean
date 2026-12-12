import Math.Expectation.Corpus

namespace Musiclib.Expectation.Response
open Musiclib.Core Musiclib.Cognition.InfoTheory Musiclib.Expectation.Corpus

def sounds (target : PitchClass12) : Event → Bool
  | .note p _ => decide (p.pitchClass = target)
  | .rest _ => false

def onset (target : PitchClass12) : List Event → Option Duration
  | [] => none
  | e :: es =>
    if sounds target e then some 0 else (onset target es).map (e.duration + ·)

theorem onset_after (target : PitchClass12) (xs ys : List Event) (h : onset target xs = none) :
    onset target (xs ++ ys) = (onset target ys).map (Voice.elapsed xs + ·) := by
  induction xs with
  | nil => simp [Voice.elapsed]
  | cons e xs ih =>
    by_cases he : sounds target e = true
    · simp [onset, he] at h
    simp [onset, he] at h
    cases hy : onset target ys <;> simp [onset, he, ih h, hy, Voice.elapsed, add_assoc]

def delay (due heard : TimePoint) : ℚ := max 0 (heard - due)

def resolution (target : PitchClass12) (due : Duration) (v : Voice) : Option ℚ :=
  (onset target v.events).map fun t ↦ delay due t

theorem delay_pos (due heard : TimePoint) : 0 < delay due heard ↔ due < heard := by
  simp [delay]

variable {α : Type*}

structure Forecast (α : Type*) where
  target : α
  due : Duration
  imaginedValue : ℚ
  thresholdBits : ℕ
  evaluate : α → ℚ

structure Reading where
  imagination : ℚ
  tension : ℚ
  correct : Bool
  reacts : Bool
  appraisal : ℚ
  deriving DecidableEq

def surpriseAtLeast (prob : ℚ) (bits : ℕ) : Bool := decide (prob * 2 ^ bits ≤ 1)

def respond [DecidableEq α] (f : Forecast α) (sample : List α) (event : α)
    (heard : Duration) : Reading :=
  let p := frequency sample f.target
  { imagination := p * f.imaginedValue
    tension := p * delay f.due heard
    correct := decide (event = f.target)
    reacts := surpriseAtLeast (frequency sample event) f.thresholdBits
    appraisal := f.evaluate event }

def fromContext [DecidableEq α] (f : Forecast α) (pieces : List (List α)) (ctx : List α)
    (event : α) (heard : Duration) : Option Reading :=
  let sample := successors pieces ctx
  if sample = [] then none else some (respond f sample event heard)

theorem tension_monotone [DecidableEq α] (f : Forecast α) (sample : List α) (event : α)
    (a b : Duration) (h : (a : ℚ) ≤ b) :
    (respond f sample event a).tension ≤ (respond f sample event b).tension :=
  mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h _))
    (frequency_nonneg sample f.target)

theorem tension_strict [DecidableEq α] (f : Forecast α) (sample : List α) (event : α)
    (a b : Duration) (ha : (f.due : ℚ) ≤ a) (hab : (a : ℚ) < b)
    (hp : 0 < frequency sample f.target) :
    (respond f sample event a).tension < (respond f sample event b).tension := by
  apply mul_lt_mul_of_pos_left _ hp
  rw [delay, delay, max_eq_right (sub_nonneg.mpr ha),
    max_eq_right (sub_nonneg.mpr (ha.trans hab.le))]
  exact sub_lt_sub_right hab _

theorem bit_threshold [Fintype α] (p : Distribution α) (x : α) (k : ℕ) :
    p.prob x * 2 ^ k ≤ 1 ↔ (↑(k : ℝ) : WithTop ℝ) ≤ surprisal p x := by
  by_cases h : p.prob x = 0
  · rw [impossible h, h]
    simp
  have hx : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm h)
  have hd := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  rw [surprisal, ite_eq_right h, WithTop.coe_le_coe, Real.logb, ← neg_div, le_div_iff₀ hd,
    ← Real.log_le_log_iff (mul_pos hx hpow) zero_lt_one, Real.log_mul h hpow.ne',
    Real.log_pow, Real.log_one]
  constructor <;> intro <;> linarith

theorem reaction_iff [Fintype α] [DecidableEq α] (f : Forecast α) (sample : List α)
    (hs : sample ≠ []) (event : α) (heard : Duration) :
    (respond f sample event heard).reacts = true ↔
      (↑(f.thresholdBits : ℝ) : WithTop ℝ) ≤ surprisal (empirical sample hs) event := by
  rw [← bit_threshold]
  simp only [respond, surpriseAtLeast, decide_eq_true_eq, empirical]
  norm_cast

def tonic : Forecast PitchClass12 := ⟨0, 1, 1, 2, fun x ↦ if x = 9 then 1 else 0⟩

theorem delayed_tonic :
    resolution 0 1 ⟨[.note ⟨.G, 0, 4⟩ 1, .rest 1, .note ⟨.C, 0, 5⟩ 1]⟩ = some 1 := by
  decide +kernel

theorem unresolved_tonic :
    resolution 0 1 ⟨[.note ⟨.G, 0, 4⟩ 1, .rest 1, .note ⟨.A, 0, 4⟩ 1]⟩ = none := by
  decide +kernel

theorem on_time :
    respond tonic [0, 0, 0, 9] 0 1 = ⟨3 / 4, 0, true, false, 0⟩ := by decide +kernel

theorem delayed_but_expected :
    respond tonic [0, 0, 0, 9] 0 2 = ⟨3 / 4, 3 / 4, true, false, 0⟩ := by decide +kernel

theorem surprising_but_valued :
    respond tonic [0, 0, 0, 9] 9 1 = ⟨3 / 4, 0, false, true, 1⟩ := by decide +kernel

end Musiclib.Expectation.Response
