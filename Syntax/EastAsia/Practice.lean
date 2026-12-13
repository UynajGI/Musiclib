import Syntax.EastAsia.Opera
import Syntax.EastAsia.Melody
import Syntax.EastAsia.Qin

namespace Musiclib.Syntax.EastAsia

namespace Gongche

def candidates (aliases : Char → List Char) (table : Char → List ℤ) (x : Char) :=
  (aliases x).flatMap table

theorem independent {ι : Type} (a b : ι → List ℤ) (d : ℤ) :
    (∃ f : ι → ℤ, ∀ i, f i ∈ a i ∧ f i + d ∈ b i) ↔
      ∀ i, ∃ x ∈ a i, x + d ∈ b i := by
  constructor
  · rintro ⟨f,h⟩ i; exact ⟨f i,h i⟩
  · intro h
    exact ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩

theorem inconsistent_loan : (∀ i : Bool, ∃ x ∈ ([0,1] : List ℤ), x = if i then 1 else 0) ∧
    ¬ ∃ x : ℤ, ∀ i : Bool, x = if i then 1 else 0 := by
  constructor
  · intro i; cases i <;> simp
  · rintro ⟨x,h⟩; exact (by decide : (0 : ℤ) ≠ 1) ((h false).symm.trans (h true))

end Gongche

namespace Qin

theorem pressed (t : Tuning) (s : Sign) (f : Finger) (h : Hui) :
    sound t {s with left := .press f (mirror h)} = sound t {s with left := .press f h} ↔
      h = 6 := by
  have e : ∀ i : Hui, (node (mirror i))⁻¹ = (node i)⁻¹ ↔ i = 6 := by decide +kernel
  exact (mul_right_inj' (t s.course).property.ne').trans (e h)

def glide (x y : Sign) : Bool := decide (x.course = y.course) &&
  match x.left, y.left with
  | .press f _, .press g _ => decide (f = g)
  | _, _ => false

def possible (t : Tuning) (last : Sign) : List (ℚ × List Sign) → Bool
  | [] => true
  | (p,choices) :: rest => choices.any fun s ↦
    glide last s && decide (sound t s = p) && possible t s rest

def route (t : Tuning) (last : Sign) : List (ℚ × List Sign) → Prop
  | [] => True
  | (p,choices) :: rest => ∃ s ∈ choices, glide last s = true ∧ sound t s = p ∧ route t s rest

theorem possible_iff (t : Tuning) (last : Sign) (xs : List (ℚ × List Sign)) :
    possible t last xs = true ↔ route t last xs := by
  induction xs generalizing last with
  | nil => simp [possible, route]
  | cons x xs ih => rcases x with ⟨p,c⟩; simp [possible, route, ih, and_assoc]

theorem disconnected (t : Tuning) (s : Sign) :
    let x := {s with left := Contact.loose}
    possible t s [(sound t x,[x])] = false := by
  cases s with
  | mk c l r => cases l <;> simp [possible, glide]

end Qin

namespace Opera

def dilate (k : ℕ) (s : Span) : Span := ⟨k * s.entry,k * s.close⟩

theorem phase (k p x a : ℕ) (hk : 0 < k) :
    k * x % (k * p) = k * a ↔ x % p = a := by
  rw [Nat.mul_mod_mul_left, Nat.mul_right_inj hk.ne']

theorem bars (k p a : ℕ) (hk : 0 < k) (s : Span) (cuts : List (ℕ × ℕ)) :
    (spanFits (k*p) (k*a) (dilate k s) = true ∧
      ∀ c ∈ cuts, k * c.1 % (k*p) = k * c.2) ↔
    (spanFits p a s = true ∧ ∀ c ∈ cuts, c.1 % p = c.2) := by
  have hz := phase k p s.close 0 hk
  rw [Nat.mul_zero] at hz
  simp only [spanFits, dilate, decide_eq_true_eq, hz, phase k p _ _ hk,
    Nat.mul_lt_mul_left hk, Nat.mul_pos_iff_of_pos_left hk]

theorem collapse : spanFits 2 1 ⟨1,2⟩ = true ∧ spanFits 0 0 (dilate 0 ⟨1,2⟩) = false := by
  decide

theorem cut_loss : ¬ Function.Injective (List.tail : List Char → List Char) := by
  intro h
  exact (by decide : ['上'] ≠ ['尺']) (h rfl)

end Opera

namespace Melody

theorem phrase (xs : List (Tone × ℕ)) (h : ∀ x ∈ xs, 0 < x.2 ∧ x.2 < x.1.2) :
    (xs.map fun x ↦ reduce (upperGrace x.1 x.2)) = xs.map Prod.fst ∧
    ∀ x ∈ xs, audible (notes (upperGrace x.1 x.2)) = true := by
  exact ⟨List.map_congr_left fun x hx ↦ reduce_grace _ _ (h x hx).2,
    fun x hx ↦ (upperGrace_exact _ _).mpr (h x hx)⟩

def unpack : List Tone → List Tone
  | a :: b :: xs => (b.1,a.2+b.2) :: unpack xs
  | _ => []

theorem unmarked (xs : List (Tone × ℕ)) (h : ∀ x ∈ xs, x.2 < x.1.2) :
    unpack (xs.flatMap fun x ↦ notes (upperGrace x.1 x.2)) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he := Nat.add_sub_of_le (h x (by simp)).le
    have ht := ih (fun y hy ↦ h y (by simp [hy]))
    simp only [List.flatMap_cons, notes, upperGrace, List.cons_append, List.nil_append,
      unpack, he, List.map_cons, Prod.mk.eta] at ht ⊢
    rw [ht]

theorem optional_pair : notes (upperGrace (60,4) 1) = [(62,1),(60,3)] ∧
    [reduce (upperGrace (60,4) 1)] ≠ [(62,1),(60,3)] := by decide

def silk (d : ℕ) := [upperGrace (60,4) d, upperGrace (62,4) 1]

theorem displaced : (silk 1).map reduce = (silk 2).map reduce ∧
    ticks ((silk 1).flatMap notes) = ticks ((silk 2).flatMap notes) ∧
    ticks (upperGrace (60,4) 1).lead ≠ ticks (upperGrace (60,4) 2).lead := by decide

end Melody

namespace Dong

structure Entries where
  lead : ℤ
  chorus : ℤ
  bass : ℤ

def timeline (u v w duration span : ℤ) (e : Entries) :=
  e.chorus - e.lead = u ∧ e.bass - e.chorus = v ∧ e.lead - e.bass = w ∧
  e.bass ≤ e.chorus ∧ e.chorus + duration ≤ e.bass + span

theorem feasible (u v w d s : ℤ) : (∃ e, timeline u v w d s e) ↔
    u + v + w = 0 ∧ v ≤ 0 ∧ d ≤ v + s := by
  constructor
  · rintro ⟨e,a,b,c,h,k⟩; omega
  · intro h; exact ⟨⟨0,u,u+v⟩, by simp only [timeline]; omega⟩

theorem short_bass : ¬ ∃ e, timeline 2 (-1) (-1) 4 4 e := by rw [feasible]; decide

end Dong
end Musiclib.Syntax.EastAsia
