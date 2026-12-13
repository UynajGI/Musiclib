import Math.Global.Indian
import Math.Global.Gamelan
import Math.Meter.Syncopation
import Math.Observation
import Syntax.EastAsia.Opera
import Mathlib.Tactic

namespace Musiclib.Syntax.Bridges.Time
open Musiclib.Global.Indian Musiclib.Global.Gamelan Musiclib.Syntax.EastAsia.Opera

theorem repeat_iff (w : ℚ → ℚ) (P Q : ℚ) :
    (∀ (n : ℕ) (t : ℚ), w (t + n * P) = w t + n * Q) ↔
      ∀ t, w (t + P) = w t + Q := by
  constructor
  · intro h t
    simpa using h 1 t
  · intro h n t
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]; ring

def cut (a b r : ℚ) := a + r * (b - a)

theorem commute_iff (w : ℚ → ℚ) (P Q : ℚ) :
    (∀ (n : ℕ) (a b r : ℚ), 0 ≤ r → r ≤ 1 →
      w (cut a b r + n * P) = cut (w a) (w b) r + n * Q) ↔
    (∀ t, w (t + P) = w t + Q) ∧
      ∀ a b r, 0 ≤ r → r ≤ 1 → w (cut a b r) = cut (w a) (w b) r := by
  constructor
  · intro h
    exact ⟨fun t ↦ by simpa [cut] using h 1 t t 0 le_rfl zero_le_one,
      fun a b r u v ↦ by simpa using h 0 a b r u v⟩
  · rintro ⟨h, g⟩ n a b r u v
    rw [(repeat_iff w P Q).mpr h n, g a b r u v]

theorem nonlinear : StrictMono (fun x : ℚ ↦ x ^ 3) ∧
    (cut 0 1 (1/2)) ^ 3 ≠ cut (0^3) (1^3) (1/2) := by
  refine ⟨?_, by norm_num [cut]⟩
  intro x y h
  change x ^ 3 < y ^ 3
  have p : 0 < (y - x) * ((y - x)^2 + 3*(x+y)^2) := by positivity
  linarith

section Marked
open Musiclib.Math.Observation Musiclib.Core Musiclib.Meter

variable {A : Type*} (w : ℚ → ℚ) (P k : ℕ) (Q : ℚ) (old fine : ℕ → A)

def Marked : Prop :=
  Monotone w ∧ ∀ (n i : ℕ) (a b r : ℚ), 0 ≤ r → r ≤ 1 →
    (w (cut a b r + n * (P : ℚ)), old i) =
      (cut (w a) (w b) r + n * Q, fine (k * (i + n * P)))

theorem marked_commute : Marked w P k Q old fine ↔
    Monotone w ∧ (∀ t, w (t + P) = w t + Q) ∧
    (∀ a b r, 0 ≤ r → r ≤ 1 → w (cut a b r) = cut (w a) (w b) r) ∧
    (∀ i, old (i + P) = old i) ∧ ∀ i, fine (k * i) = old i := by
  constructor
  · rintro ⟨hw, h⟩
    have clock := (commute_iff w P Q).mp fun n a b r u v ↦
      congrArg Prod.fst (h n 0 a b r u v)
    have marks (n i : ℕ) : fine (k * (i + n * P)) = old i :=
      congrArg Prod.snd (h n i 0 1 0 le_rfl zero_le_one).symm
    have embedded (i : ℕ) : fine (k * i) = old i := by simpa using marks 0 i
    refine ⟨hw, clock.1, clock.2, fun i ↦ ?_, embedded⟩
    rw [← embedded (i + P)]
    simpa using marks 1 i
  · rintro ⟨hw, shift, splitTime, cycle, embed⟩
    refine ⟨hw, fun n i a b r u v ↦ Prod.ext ?_ ?_⟩
    · exact (commute_iff w P Q).mpr ⟨shift, splitTime⟩ n a b r u v
    · change old i = fine (k * (i + n * P))
      rw [embed]
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, cycle, ih]

theorem grid_record (h : Marked w P k Q old fine) (n i : ℕ) :
    (w (i + n * (P : ℚ)), old i) = (w i + n * Q, fine (k * (i + n * P))) := by
  simpa [cut] using h.2 n i i i 0 le_rfl zero_le_one

theorem accent_recovery (grid : Set ℚ) :
    (∀ label : grid → Bool, ∃! read, Factors (fun t : grid ↦ w t) label read) ↔
      Set.InjOn w grid := by
  constructor
  · intro h x hx y hy e
    let label := fun t : grid ↦ decide (t.val = x)
    have eq := (unique_factor_iff _ label).mp (h label) ⟨x, hx⟩ ⟨y, hy⟩ e
    have hit : decide (y = x) = true := eq.symm.trans (by simp [label])
    exact (of_decide_eq_true hit).symm
  · intro h label
    apply (unique_factor_iff _ _).mpr
    exact fun x y e ↦ congrArg label (Subtype.ext (h x.property y.property e))

theorem weight_scale (ps : List Pulse) (t c : Duration) (hc : 0 < c) (strong : ℕ) :
    strong ≤ Musiclib.Meter.Accent.weight (ps.map (Musiclib.Meter.Accent.expand c)) (c * t) ↔
    strong ≤ Musiclib.Meter.Accent.weight ps t := by
  rw [Musiclib.Meter.Accent.weight_scale hc]

theorem double_grid (cycle : ∀ i, old (i + P) = old i)
    (embed : ∀ i, fine (2 * i) = old i) :
    Marked (fun t ↦ 2 * t) P 2 (2 * (P : ℚ)) old fine := by
  apply (marked_commute ..).mpr
  refine ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by norm_num),
    fun t ↦ mul_add _ _ _, ?_, cycle, embed⟩
  intro a b r _ _
  unfold cut
  ring

end Marked

theorem xipi_repeat (s : Span) (n : ℕ) :
    xipiMan ⟨2*s.entry + 4*n, 2*s.close + 4*n⟩ = true ↔ xipiYuan s = true := by
  rw [← stretch_xipi]
  change (decide (0 < (4 : ℕ) ∧ 2*s.entry + 4*n < 2*s.close + 4*n ∧
    (2*s.entry + 4*n) % 4 = 2 ∧ (2*s.close + 4*n) % 4 = 0) = true) ↔
    decide (0 < (4 : ℕ) ∧ 2*s.entry < 2*s.close ∧
      2*s.entry % 4 = 2 ∧ 2*s.close % 4 = 0) = true
  simp only [decide_eq_true_eq]
  omega

theorem sam {L G k : ℕ} (hk : 0 < k) (hl : 0 < L) (N : ℕ) :
    NextSam (k*N) (k*(L-1)+1) (k*(G+1)-1) ↔ NextSam N L G := by
  have h : 3*(k*(L-1)+1) + 2*(k*(G+1)-1) + k = k*(3*L+2*G) + 1 := by
    have hL : L - 1 + 1 = L := by omega
    have a : k*(L-1)+k = k*L := by
      calc
        k * (L - 1) + k = k * ((L - 1) + 1) := by rw [Nat.mul_succ]
        _ = k * L := congrArg (k * ·) hL
    have b : 0 < k*(G+1) := by positivity
    rw [mul_add k G] at b ⊢
    simp only [mul_one] at b ⊢
    rw [mul_add k (3*L), mul_left_comm k 3, mul_left_comm k 2]
    omega
  have e : k*(3*L+2*G) = k*(N+1) ↔ 3*L+2*G = N+1 := Nat.mul_left_cancel_iff hk
  rw [Nat.mul_add k N 1, Nat.mul_one] at e
  unfold NextSam
  omega

theorem cycles : NextSam (2*teentaal.period) 9 3 ∧ NextSam (2*jhaptal.period) 5 3 ∧
    ¬ NextSam (2*teentaal.period) 10 2 := by decide +kernel

variable {m n : ℕ} [NeZero m] [NeZero n] {α : Type}

def refinePart (r : ZMod m → Option (ZMod n)) (p : Part n α) : Part m α :=
  fun j ↦ (r j).bind p

theorem interlock (r : ZMod m → Option (ZMod n)) (e : ZMod n → ZMod m)
    (he : ∀ i, r (e i) = some i) (p q t : Part n α) :
    Complementary (refinePart r p) (refinePart r q) (refinePart r t) ↔ Complementary p q t := by
  constructor
  · intro h i
    simpa [refinePart, he] using h (e i)
  · intro h j
    cases hj : r j with
    | none => simp [refinePart, hj]
    | some i => simpa [refinePart, hj] using h i

theorem alternating :
    let t : Part 2 ℕ := fun i ↦ some (60 + i.val)
    let f : ZMod 2 → Bool := fun i ↦ decide (i = 0)
    let r : ZMod 4 → Option (ZMod 2) := fun j ↦
      if j = 0 then some 0 else if j = 2 then some 1 else none
    Complementary (refinePart r (polos f t)) (refinePart r (sangsih f t)) (refinePart r t) := by
  intro t f r
  exact (interlock r (fun i ↦ if i = 0 then 0 else 2) (by decide +kernel) _ _ _).mpr
    (kotekan f t)

end Musiclib.Syntax.Bridges.Time
