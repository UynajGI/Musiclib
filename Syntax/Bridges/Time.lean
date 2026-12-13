import Math.Global.Indian
import Math.Global.Gamelan
import Math.Meter.Syncopation
import Math.Observation
import Syntax.EastAsia.Practice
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

theorem cut_translate (a b r d : ℚ) : cut (a + d) (b + d) r = cut a b r + d := by
  unfold cut
  ring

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

theorem origin_commute :
    (Monotone w ∧ w 0 = 0 ∧ ∀ (n i : ℕ) (a b r : ℚ), 0 ≤ r → r ≤ 1 →
      (w (cut (a + n * (P : ℚ)) (b + n * (P : ℚ)) r), old i) =
        (cut (w a + n * Q) (w b + n * Q) r, fine (k * (i + n * P)))) ↔
    Monotone w ∧ w 0 = 0 ∧ (∀ t, w (t + P) = w t + Q) ∧
      (∀ a b r, 0 ≤ r → r ≤ 1 → w (cut a b r) = cut (w a) (w b) r) ∧
      (∀ i, old (i + P) = old i) ∧ ∀ i, fine (k * i) = old i := by
  constructor
  · rintro ⟨hw, zero, h⟩
    have m : Marked w P k Q old fine := ⟨hw, by simpa only [cut_translate] using h⟩
    exact ⟨hw, zero, ((marked_commute w P k Q old fine).mp m).2⟩
  · rintro ⟨hw, zero, h⟩
    have m := (marked_commute w P k Q old fine).mpr ⟨hw, h⟩
    exact ⟨hw, zero, by simpa only [cut_translate] using m.2⟩

theorem origin_record (h : Marked w P k Q old fine) (zero : w 0 = 0) (n : ℕ) :
    w (n * (P : ℚ)) = n * Q ∧ fine (k * (n * P)) = old 0 := by
  have e := grid_record w P k Q old fine h n 0
  simp only [Nat.cast_zero, zero_add, zero] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e.symm⟩

theorem record_recovery (h : Marked w P k Q old fine) (n : ℕ) :
    (∃! read, Factors (fun i : ℕ ↦ w (i + n * (P : ℚ)))
      (fun i : ℕ ↦ fine (k * (i + n * P))) read) ↔
    ∀ i j : ℕ, w i = w j → old i = old j := by
  have clock (i : ℕ) : w (i + n * (P : ℚ)) = w i + n * Q :=
    congrArg Prod.fst (grid_record w P k Q old fine h n i)
  have marks (i : ℕ) : fine (k * (i + n * P)) = old i :=
    congrArg Prod.snd (grid_record w P k Q old fine h n i).symm
  simp only [unique_factor_iff, clock, marks]
  exact ⟨fun recover i j e ↦ recover i j (congrArg (· + n * Q) e),
    fun recover i j e ↦ recover i j (add_right_cancel e)⟩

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

theorem xipi_bars (s : Span) (cuts : List (ℕ × ℕ)) :
    (xipiMan (stretch s) = true ∧ ∀ c ∈ cuts, 2 * c.1 % 4 = 2 * c.2) ↔
    (xipiYuan s = true ∧ ∀ c ∈ cuts, c.1 % 2 = c.2) :=
  bars 2 2 1 (by decide) s cuts

theorem xipi_phases (n i a : ℕ) : (2 * i + 4 * n) % 4 = 2 * a ↔ i % 2 = a := by
  rw [show (2 * i + 4 * n) % 4 = 2 * i % 4 by omega]
  exact phase 2 2 i a (by decide)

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

theorem sam_return (t : Tala) {L G : ℕ} (h : NextSam t.period L G) :
    3 * L + 2 * G - 1 = t.period ∧ t.atBeat (3 * L + 2 * G - 1) = t.atBeat 0 := by
  have index : 3 * L + 2 * G - 1 = t.period := by simp only [h.2, Nat.add_sub_cancel]
  refine ⟨index, ?_⟩
  rw [index]
  simpa only [Nat.zero_add] using t.cyclic 0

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

theorem embedded_pulse (r : ZMod m → Option (ZMod n)) (e : ZMod n → ZMod m)
    (he : ∀ i, r (e i) = some i) {p q t : Part n α} (h : Complementary p q t)
    (i : ZMod n) (a : α) : t i = some a ↔
    (refinePart r p (e i) = some a ∧ refinePart r q (e i) = none) ∨
    (refinePart r p (e i) = none ∧ refinePart r q (e i) = some a) := by
  have eq : refinePart r t (e i) = t i := by simp [refinePart, he]
  rw [← pulse_iff ((interlock r e he p q t).mpr h), eq]

namespace Examples
open Musiclib.Global.Chinese

def board (eyes i : ℕ) : Option Mark := (banYan eyes)[i % (eyes + 1)]?

theorem xipi_marked : Marked (fun t ↦ 2 * t) 2 2 4 (board 1) (board 3) := by
  have cycle (i : ℕ) : board 1 (i + 2) = board 1 i := by
    unfold board
    rw [show (i + 2) % (1 + 1) = i % (1 + 1) by omega]
  have embed (i : ℕ) : board 3 (2 * i) = board 1 i := by
    unfold board
    rcases (show i % (1 + 1) = 0 ∨ i % (1 + 1) = 1 by omega) with h | h
    · rw [h, show 2 * i % (3 + 1) = 0 by omega]; rfl
    · rw [h, show 2 * i % (3 + 1) = 2 by omega]; rfl
  convert double_grid 2 (board 1) (board 3) cycle embed using 1 <;> norm_num

theorem xipi_marks : xipiYuan ⟨1, 8⟩ = true ∧ xipiMan ⟨2, 16⟩ = true ∧
    board 1 1 = some .yan ∧ board 3 2 = some .yan ∧
    board 1 8 = some .ban ∧ board 3 16 = some .ban :=
  ⟨banshi_examples.1, banshi_examples.2.2.1, by decide +kernel⟩

theorem xipi_cycles (n : ℕ) : xipiMan ⟨2 + 4 * n, 16 + 4 * n⟩ = true ∧
    board 3 (2 + 4 * n) = some .yan ∧ board 3 (16 + 4 * n) = some .ban := by
  refine ⟨(xipi_repeat ⟨1, 8⟩ n).mpr banshi_examples.1, ?_⟩
  have entry : (2 + 4 * n) % 4 = 2 := (xipi_phases n 1 1).mpr rfl
  have close : (16 + 4 * n) % 4 = 0 := (xipi_phases n 8 0).mpr rfl
  change (banYan 3)[(2 + 4 * n) % 4]? = some .yan ∧
    (banYan 3)[(16 + 4 * n) % 4]? = some .ban
  rw [entry, close]
  decide +kernel

def refinedAccent (t : Tala) (i : ℕ) : Option Accent :=
  if i % 2 = 0 then t.atBeat (i / 2) else some .plain

theorem tala_marked (t : Tala) :
    Marked (fun x ↦ 2 * x) t.period 2 (2 * (t.period : ℚ)) t.atBeat (refinedAccent t) := by
  apply double_grid _ _ _ t.cyclic
  intro i
  unfold refinedAccent
  rw [if_pos (by omega), show 2 * i / 2 = i by omega]

def doubled : Tala := ⟨[(.sam, 8), (.tali, 8), (.khali, 8), (.tali, 8)], by decide⟩

theorem doubled_atBeat (i : ℕ) : doubled.atBeat (2 * i) = teentaal.atBeat i := by
  have table : ∀ j : Fin 16, doubled.beats[2 * j.val]? = teentaal.beats[j.val]? := by
    decide +kernel
  change doubled.beats[(2 * i) % 32]? = teentaal.beats[i % 16]?
  rw [show 2 * i % 32 = 2 * (i % 16) by omega]
  exact table ⟨i % 16, by omega⟩

theorem tihai_marked :
    Marked (fun t ↦ 2 * t) teentaal.period 2 32 teentaal.atBeat doubled.atBeat ∧
    NextSam teentaal.period 5 1 ∧ NextSam doubled.period 9 3 ∧
    teentaal.atBeat 16 = some .sam ∧ doubled.atBeat 32 = some .sam := by
  have base : NextSam teentaal.period 5 1 := by decide +kernel
  have scaled : NextSam doubled.period 9 3 :=
    (sam (k := 2) (L := 5) (G := 1) (by decide) (by decide) teentaal.period).mpr base
  refine ⟨?_, base, scaled, by decide +kernel⟩
  have eq : 2 * (teentaal.period : ℚ) = 32 := by
    rw [show teentaal.period = 16 by decide]
    norm_num
  rw [← eq]
  exact double_grid _ _ _ teentaal.cyclic doubled_atBeat

def tune : Part 2 ℕ := fun i ↦ some (60 + i.val)
def mask (i : ZMod 2) := decide (i = 0)
def sparse (j : ZMod 4) : Option (ZMod 2) :=
  if j = 0 then some 0 else if j = 2 then some 1 else none

def parts (i : ℕ) := (polos mask tune (i % 2 : ℕ), sangsih mask tune (i % 2 : ℕ))

def fineParts (i : ℕ) :=
  (refinePart sparse (polos mask tune) (i % 4 : ℕ), refinePart sparse (sangsih mask tune) (i % 4 : ℕ))

theorem alternating_marked : Marked (fun t ↦ 2 * t) 2 2 4 parts fineParts ∧
    Complementary (refinePart sparse (polos mask tune)) (refinePart sparse (sangsih mask tune))
      (refinePart sparse tune) ∧
    fineParts 0 = (some 60, none) ∧ fineParts 2 = (none, some 61) ∧
    fineParts 1 = (none, none) ∧ fineParts 3 = (none, none) := by
  refine ⟨?_, alternating, by decide +kernel⟩
  have cycle (i : ℕ) : parts (i + 2) = parts i := by
    unfold parts
    rw [show (i + 2) % 2 = i % 2 by omega]
  have embed (i : ℕ) : fineParts (2 * i) = parts i := by
    unfold fineParts parts
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
    · rw [h, show 2 * i % 4 = 0 by omega] <;> decide +kernel
    · rw [h, show 2 * i % 4 = 2 by omega] <;> decide +kernel
  convert double_grid 2 parts fineParts cycle embed using 1 <;> norm_num

end Examples

end Musiclib.Syntax.Bridges.Time
