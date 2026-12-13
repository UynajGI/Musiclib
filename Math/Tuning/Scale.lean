import Math.SetTheory.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Periodic

/-! # Maximally even scales on a discrete chromatic circle -/

namespace Musiclib.Math.Tuning.Scale

/-- The increasing cyclic lift of `k` scale degrees in an octave of `N` chromatic steps. -/
structure Cyclic (k N : ℕ) where
  positive : 0 < k
  pitch : ℕ → ℤ
  increasing : StrictMono pitch
  period (i : ℕ) : pitch (i+k) = pitch i + N

variable {k N : ℕ} (s : Cyclic k N)

def span (i r : ℕ) : ℤ := s.pitch (i+r) - s.pitch i

/-- Every interval of a given generic size has chromatic sizes differing by at most one. -/
def MaximallyEven := ∀ r, 0 < r → r < k → ∀ i j, span s i r ≤ span s j r + 1

/-- Exactly two chromatic sizes are attained at every proper positive generic interval. -/
def Myhill := ∀ r, 0 < r → r < k → ∃ a b : ℤ, a < b ∧
  (∃ i, span s i r = a) ∧ (∃ j, span s j r = b) ∧ ∀ t, span s t r = a ∨ span s t r = b

/-- Over one circuit each chromatic step occurs `r` times among the generic `r`-intervals. -/
theorem sum_span (start r : ℕ) :
    ∑ i ∈ Finset.range k, span s (start+i) r = (r : ℤ)*N := by
  induction r with
  | zero => simp [span]
  | succ r ih =>
    have step : ∑ i ∈ Finset.range k, (s.pitch (start+r+(i+1)) - s.pitch (start+r+i)) = N := by
      simpa [s.period] using Finset.sum_range_sub (fun i => s.pitch (start+r+i)) k
    rw [Nat.cast_succ, add_mul, one_mul, ← ih, ← step, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [span]
    rw [show start+i+(r+1) = start+r+(i+1) by omega, show start+i+r = start+r+i by omega]
    abel

/-- The mean `rN/k` is strictly within one chromatic step of every actual interval. -/
theorem span_bounds (h : MaximallyEven s) {r : ℕ} (hr : 0 < r) (hrk : r < k) (i : ℕ) :
    (span s i r-1)*k < (r : ℤ)*N ∧ (r : ℤ)*N < (span s i r+1)*k := by
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr s.positive
  have lo := Finset.sum_lt_sum (s := Finset.range k)
    (f := fun _ => span s i r-1) (g := fun j => span s (i+j) r)
    (fun j _ => by have := h r hr hrk i (i+j); omega)
    ⟨0, h0, by simp⟩
  have hi := Finset.sum_lt_sum (s := Finset.range k)
    (f := fun j => span s (i+j) r) (g := fun _ => span s i r+1)
    (fun j _ => h r hr hrk (i+j) i) ⟨0, h0, by simp⟩
  simpa [sum_span, mul_comm, mul_sub] using And.intro lo hi

private theorem uniform_iff (h : MaximallyEven s) {r : ℕ} (hr : 0 < r) (hrk : r < k) :
    (∀ i, span s i r = span s 0 r) ↔ k ∣ r*N := by
  constructor
  · intro unif
    have total := sum_span s 0 r
    simp [unif] at total
    have hz : (k : ℤ) ∣ ((r*N : ℕ) : ℤ) := ⟨span s 0 r, by simpa using total.symm⟩
    exact_mod_cast hz
  · rintro ⟨q, hq⟩
    have sum_eq : (r : ℤ)*N = (k : ℤ)*q := by exact_mod_cast hq
    have pos : (0 : ℤ) < k := by exact_mod_cast s.positive
    have one (i : ℕ) : span s i r = q := by
      obtain ⟨lo, hi⟩ := span_bounds s h hr hrk i
      rw [sum_eq, mul_comm (k : ℤ)] at lo hi
      have a := (mul_lt_mul_iff_left₀ pos).mp lo
      have b := (mul_lt_mul_iff_left₀ pos).mp hi
      omega
    intro i; rw [one i, one 0]

/-- In a maximally even scale of at least two degrees, Myhill's property holds exactly
when the number of degrees and the chromatic period are coprime. -/
theorem myhill_iff_coprime (hk : 2 ≤ k) (h : MaximallyEven s) : Myhill s ↔ k.Coprime N := by
  constructor
  · intro hm
    by_contra hn
    obtain ⟨p, hp, a, b⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨q, hq⟩ := a
    obtain ⟨n, hn⟩ := b
    have hpos : 0 < q := by
      by_contra! hz
      have hz' : q = 0 := by omega
      rw [hz', Nat.mul_zero] at hq
      omega
    have hlt : q < k := by rw [hq]; nlinarith [hp.two_le]
    have hd : k ∣ q*N := ⟨n, by rw [hq, hn]; ring⟩
    have hu := (uniform_iff s h hpos hlt).mpr hd
    obtain ⟨a, b, hab, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ := hm q hpos hlt
    rw [hu i] at hi; rw [hu j] at hj; omega
  · intro hc r hr hrk
    have hd : ¬ k ∣ r*N := fun hd => (Nat.not_dvd_of_pos_of_lt hr hrk) (hc.dvd_of_dvd_mul_right hd)
    have hn := mt (uniform_iff s h hr hrk).mp hd
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have distinct (u v : ℕ) (huv : span s u r < span s v r) :
        ∃ a b : ℤ, a < b ∧ (∃ i, span s i r = a) ∧ (∃ j, span s j r = b) ∧
          ∀ t, span s t r = a ∨ span s t r = b := by
      refine ⟨span s u r, span s v r, huv, ⟨u, rfl⟩, ⟨v, rfl⟩, fun t => ?_⟩
      have h₁ : span s t r ≤ span s u r + 1 := h r hr hrk t u
      have h₂ : span s v r ≤ span s t r + 1 := h r hr hrk v t
      have gap : span s v r ≤ span s u r + 1 := h r hr hrk v u
      by_cases he : span s t r = span s u r
      · exact Or.inl he
      · exact Or.inr (by omega)
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact distinct i 0 hi
    · exact distinct 0 i hi

/-- Chromatic positions of the lower mechanical scale. -/
def floorPitch (k N i : ℕ) : ℤ := (i : ℤ)*N/k

private theorem floor_period (hk : 0 < k) (i : ℕ) :
    floorPitch k N (i+k) = floorPitch k N i + N := by
  unfold floorPitch
  push_cast
  rw [add_mul, mul_comm (k : ℤ), Int.add_mul_ediv_right _ _ (by exact_mod_cast hk.ne')]

/-- Rotating to a degree maximizing `k*xᵢ−i*N` gives the lower mechanical scale. -/
theorem normalForm (h : MaximallyEven s) : ∃ j < k, ∀ r, r < k → span s j r = floorPitch k N r := by
  let phase (i : ℕ) := (k : ℤ)*s.pitch i - (i : ℤ)*N
  have per : Function.Periodic phase k := by
    intro i
    simp only [phase, s.period, Nat.cast_add]; ring
  obtain ⟨j, hj, hm⟩ := (Finset.range k).exists_max_image phase ⟨0, Finset.mem_range.mpr s.positive⟩
  refine ⟨j, Finset.mem_range.mp hj, fun r hrk => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [span, floorPitch]
  have upper := hm ((j+r)%k) (Finset.mem_range.mpr (Nat.mod_lt _ s.positive))
  rw [per.map_mod_nat] at upper
  simp only [phase, Nat.cast_add] at upper
  have hi := (span_bounds s h hr hrk j).2
  have lo : span s j r * k ≤ (r : ℤ)*N := by unfold span; linarith
  have kp : (0 : ℤ) < k := by exact_mod_cast s.positive
  apply le_antisymm ((Int.le_ediv_iff_mul_le kp).mpr lo)
  have hh := (Int.ediv_lt_iff_lt_mul kp).mpr hi
  omega

private theorem floor_span (hk : 0 < k) (i r : ℕ) :
    floorPitch k N (i+r) - floorPitch k N i = floorPitch k N r ∨
    floorPitch k N (i+r) - floorPitch k N i = floorPitch k N r + 1 := by
  unfold floorPitch
  rw [Nat.cast_add, add_mul, Int.add_ediv_of_pos (by exact_mod_cast hk : (0 : ℤ) < k)]
  split <;> omega

private theorem extendForm (j : ℕ) (h : ∀ r < k, span s j r = floorPitch k N r) (i : ℕ) :
    s.pitch (j+i) = s.pitch j + floorPitch k N i := by
  let diff (i : ℕ) := span s j i - floorPitch k N i
  have per : Function.Periodic diff k := by
    intro i
    simp only [diff, span, ← Nat.add_assoc, s.period, floor_period s.positive]; ring
  have H := per.map_mod_nat i
  change span s j (i%k) - floorPitch k N (i%k) = span s j i - floorPitch k N i at H
  rw [h _ (Nat.mod_lt _ s.positive)] at H
  unfold span at H; omega

/-- Every rotation/translation of the floor model is maximally even. -/
theorem maximallyEven_iff_normalForm : MaximallyEven s ↔
    ∃ j < k, ∀ r, r < k → span s j r = floorPitch k N r := by
  refine ⟨normalForm s, ?_⟩
  rintro ⟨j, hj, h⟩
  have form := extendForm s j h
  have spanPer (r : ℕ) : Function.Periodic (fun i => span s i r) k := by
    intro i
    simp only [span, show i+k+r = i+r+k by omega, s.period]; ring
  have two (i r : ℕ) : span s i r = floorPitch k N r ∨ span s i r = floorPitch k N r+1 := by
    let t := i+k-j
    have jt : j+t = i+k := by dsimp [t]; omega
    have rep : span s i r = span s (j+t) r := by rw [jt]; exact (spanPer r i).symm
    rw [rep]
    simp only [span, Nat.add_assoc, form]
    rcases floor_span (N := N) s.positive t r with a | b <;> omega
  intro r _ _ i j
  rcases two i r with a | a <;> rcases two j r with b | b <;> omega

/-- A well-formed generator advances by one fixed number of scale degrees modulo `k`
and one fixed chromatic interval modulo `N` along a chain visiting all `k` notes. -/
def WellFormed := ∃ j d : ℕ, d.Coprime k ∧ ∃ g : ZMod N, ∀ t < k,
  (s.pitch (j+t*d) : ZMod N) = (s.pitch j : ZMod N) + t • g

/-- Equivalent local characterization by the `k−1` successive links of the generator chain. -/
theorem wellFormed_iff_links : WellFormed s ↔ ∃ j d : ℕ, d.Coprime k ∧ ∃ g : ZMod N,
    ∀ t, t+1 < k → (s.pitch (j+(t+1)*d) : ZMod N) = (s.pitch (j+t*d) : ZMod N) + g := by
  constructor
  · rintro ⟨j, d, hd, g, h⟩
    exact ⟨j, d, hd, g, fun t ht => by rw [h (t+1) ht, h t (by omega), succ_nsmul]; abel⟩
  · rintro ⟨j, d, hd, g, h⟩
    refine ⟨j, d, hd, g, fun t => ?_⟩
    induction t with
    | zero => simp
    | succ t ih => intro ht; rw [h t ht, ih (by omega), succ_nsmul]; abel

theorem integer_generator (hk : 2 ≤ k) (hc : k.Coprime N) (h : MaximallyEven s) :
    ∃ j d : ℕ, d.Coprime k ∧ ∃ g : ℤ, ∀ t < k, span s j (t*d) = t*g := by
  obtain ⟨j, _, hj⟩ := normalForm s h
  obtain ⟨d, _, hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hk
  have hc' : (N*d).Coprime k := by
    change (N*d).gcd k = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, hd]; simp
  let g := N*d/k
  have hg : N*d = 1 + k*g := by simpa [g, hd] using (Nat.mod_add_div (N*d) k).symm
  refine ⟨j, d, (Nat.coprime_mul_iff_left.mp hc').2, (g : ℤ), fun t ht => ?_⟩
  have hfloor : floorPitch k N (t*d) = (t : ℤ)*g := by
    have z : (N : ℤ)*d = 1 + (k : ℤ)*g := by exact_mod_cast hg
    unfold floorPitch
    rw [Nat.cast_mul, show (t : ℤ)*d*N = t*(N*d) by ring, z,
      show (t : ℤ)*(1+k*g) = t+(t*g)*k by ring,
      Int.add_mul_ediv_right _ _ (by exact_mod_cast s.positive.ne'),
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ht), zero_add]
  rw [span, extendForm s j hj, hfloor, add_sub_cancel_left]

theorem wellFormed_of_generator {j d : ℕ} (hd : d.Coprime k) (g : ℤ)
    (h : ∀ t < k, span s j (t*d) = t*g) : WellFormed s := by
  refine ⟨j, d, hd, (g : ZMod N), fun t ht ↦ ?_⟩
  have e : s.pitch (j+t*d) - s.pitch j = (t : ℤ)*g := h t ht
  rw [sub_eq_iff_eq_add.mp e, add_comm ((t : ℤ)*g)]
  simp [nsmul_eq_mul]

/-- Every coprime maximally even scale is well-formed. Its chromatic generator is the
quotient of `Nd` by `k`, where `d` is the inverse of `N` modulo `k`. -/
theorem wellFormed_of_coprime (hk : 2 ≤ k) (hc : k.Coprime N) (h : MaximallyEven s) :
    WellFormed s := by
  obtain ⟨_, _, hd, g, gen⟩ := integer_generator s hk hc h
  exact wellFormed_of_generator s hd g gen

/-- A translated lower mechanical scale as an actual increasing cyclic pitch sequence. -/
def mechanical (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N) (a : ℤ) : Cyclic k N where
  positive := hk
  pitch i := a + floorPitch k N i
  period i := by rw [floor_period hk]; ring
  increasing := strictMono_nat_of_lt_succ (fun i => by
    apply add_lt_add_right
    have kp : (0 : ℤ) < k := by exact_mod_cast hk
    have nk : (k : ℤ) ≤ N := by exact_mod_cast hkN
    have h := Int.ediv_mul_le ((i : ℤ)*N) kp.ne'
    unfold floorPitch
    have hi : (i : ℤ)*N/k+1 ≤ (↑(i+1) : ℤ)*N/k := by
      apply (Int.le_ediv_iff_mul_le kp).mpr
      push_cast; linarith
    omega)

theorem mechanical_me (hk : 0 < k) (hkN : k ≤ N) (a : ℤ) : MaximallyEven (mechanical k N hk hkN a) := by
  apply (maximallyEven_iff_normalForm _).mpr
  exact ⟨0, hk, fun r _ => by simp [span, mechanical, floorPitch]⟩

end Musiclib.Math.Tuning.Scale
