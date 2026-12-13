import Syntax.EastAsia.Opera
import Syntax.EastAsia.Melody
import Syntax.EastAsia.Qin

namespace Musiclib.Syntax.EastAsia

namespace Gongche

theorem table_shift (a b : Char → ℤ) (xs : List Char) (t : ℤ) :
    (xs.map a).map (fun x ↦ t + x) = xs.map b ↔ ∀ x ∈ xs, b x - a x = t := by
  rw [List.map_map, List.map_inj_left]
  simp only [Function.comp_apply, sub_eq_iff_eq_add]
  exact ⟨fun h c hc ↦ (h c hc).symm, fun h c hc ↦ (h c hc).symm⟩

theorem unique_shift (a b : Char → ℤ) (xs : List Char) (t u : ℤ)
    (ht : (xs.map a).map (fun x ↦ t + x) = xs.map b)
    (hu : (xs.map a).map (fun x ↦ u + x) = xs.map b) : t = u ∨ xs = [] := by
  cases xs with
  | nil => exact Or.inr rfl
  | cons x xs =>
    exact Or.inl (((table_shift a b _ t).mp ht x (by simp)).symm.trans
      ((table_shift a b _ u).mp hu x (by simp)))

theorem empty_shift (t : ℤ) : ([] : List ℤ).map (fun x ↦ t + x) = [] := rfl

def candidates (aliases : Char → List Char) (table : Char → List ℤ) (x : Char) :=
  (aliases x).flatMap table

theorem candidate_iff (aliases : Char → List Char) (table : Char → List ℤ) (x : Char) (p : ℤ) :
    p ∈ candidates aliases table x ↔ ∃ y ∈ aliases x, p ∈ table y := List.mem_flatMap

theorem variants :
    let table := fun c ↦ (offset .kunqu c).toList
    candidates (fun _ ↦ ['四', '士']) table '士' = [-3, -3] ∧
    candidates (fun _ ↦ ['一', '乙']) table '乙' = [-1, 11] := by decide +kernel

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

def positions (t : Tuning) (choices : List Sign) (p : ℚ) :=
  choices.filter fun s ↦ decide (sound t s = p)

theorem position_iff (t : Tuning) (choices : List Sign) (p : ℚ) (s : Sign) :
    s ∈ positions t choices p ↔ s ∈ choices ∧ sound t s = p := by simp [positions]

def place (s : Sign) : StringNo × Option (Bool × Hui) :=
  (s.course, match s.left with
    | .loose => none
    | .press _ h => some (false, h)
    | .touch _ h => some (true, h))

def unison (t : Tuning) (choices : List Sign) (p : ℚ) : Bool :=
  (positions t choices p).any fun x ↦ (positions t choices p).any fun y ↦
    decide (place x ≠ place y)

theorem unison_iff (t : Tuning) (choices : List Sign) (p : ℚ) : unison t choices p = true ↔
    ∃ x ∈ choices, sound t x = p ∧ ∃ y ∈ choices, sound t y = p ∧
      place x ≠ place y := by
  simp only [unison, List.any_eq_true, position_iff, decide_eq_true_eq, and_assoc]

abbrev Move := Option Sign → Sign → Bool

inductive Plays (t : Tuning) (move : Move) :
    Option Sign → List (ℚ × List Sign) → List Sign → Prop where
  | done (prev) : Plays t move prev [] []
  | next {prev p} {choices : List Sign} {rest s ss} : s ∈ choices → sound t s = p →
      move prev s = true →
      Plays t move (some s) rest ss → Plays t move prev ((p, choices) :: rest) (s :: ss)

def fingerings (t : Tuning) (move : Move) (prev : Option Sign) :
    List (ℚ × List Sign) → List (List Sign)
  | [] => [[]]
  | (p, choices) :: rest =>
    ((positions t choices p).filter (move prev)).flatMap fun s ↦
      (fingerings t move (some s) rest).map (s :: ·)

theorem fingerings_iff (t : Tuning) (move : Move) (prev : Option Sign)
    (xs : List (ℚ × List Sign)) (ss : List Sign) :
    ss ∈ fingerings t move prev xs ↔ Plays t move prev xs ss := by
  induction xs generalizing prev ss with
  | nil =>
    constructor
    · intro h; simp [fingerings] at h; subst ss; exact .done _
    · intro h; cases h; simp [fingerings]
  | cons x xs ih =>
    obtain ⟨p, choices⟩ := x
    rw [fingerings, List.mem_flatMap]
    simp only [List.mem_filter, position_iff, List.mem_map, ih]
    constructor
    · rintro ⟨s, ⟨⟨hs, hp⟩, hm⟩, rest, hr, rfl⟩
      exact .next hs hp hm hr
    · intro h
      cases h with
      | next hs hp hm hr => exact ⟨_, ⟨⟨hs, hp⟩, hm⟩, _, hr, rfl⟩

theorem two_positions :
    let a : Sign := ⟨1, .press .thumb 8, .middle, .inward⟩
    let b : Sign := ⟨4, .loose, .index, .outward⟩
    let c : Sign := ⟨1, .touch .thumb 8, .middle, .inward⟩
    unison zheng [a,b] (27/16) = true ∧ unison zheng [a,a] (27/16) = false ∧
    unison zheng [a,{a with left := .press .index 8}] (27/16) = false ∧
    fingerings zheng (fun _ _ ↦ true) none [(27/16,[a,b]),(27/8,[c])] = [[a,c],[b,c]] := by
  decide +kernel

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

def embellish (xs : List (Char × List Char)) :=
  xs.flatMap fun x ↦ (x.1, true) :: x.2.map (fun c ↦ (c, false))

def strip (xs : List (Char × Bool)) := (xs.filter Prod.snd).map Prod.fst

theorem strip_embellish (xs : List (Char × List Char)) :
    strip (embellish xs) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : ∀ ys : List Char, ((ys.map (fun c ↦ (c, false))).filter Prod.snd) = [] := by
      intro ys
      induction ys <;> simp_all only [List.map_nil, List.filter_nil, List.map_cons,
        List.filter_cons, Bool.false_eq_true, ite_false]
    simp only [strip, embellish, List.flatMap_cons, List.cons_append, List.filter_cons,
      ite_true, List.filter_append, h, List.nil_append, List.map_cons] at ih ⊢
    rw [ih]

theorem cut_restore (xs ys : List Char) (n : ℕ) :
    ys ++ xs.drop n = xs ↔ ys = xs.take n := by
  constructor
  · intro h
    exact List.append_cancel_right (h.trans (List.take_append_drop n xs).symm)
  · rintro rfl
    exact List.take_append_drop n xs

theorem unmarked_loss :
    let a := [('上', ['尺'])]
    let b := [('上', []), ('尺', [])]
    (embellish a).map Prod.fst = (embellish b).map Prod.fst ∧
    strip (embellish a) ≠ strip (embellish b) := by decide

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

def gracePair (a b : Tone) : Bool := decide (a.1 = b.1 + 2 ∧ 0 < a.2 ∧ 0 < b.2)

inductive Reading : List Tone → List Tone → Prop where
  | empty : Reading [] []
  | single {xs ys} (x : Tone) : Reading xs ys → Reading (x :: xs) (x :: ys)
  | grace {xs ys} (a b : Tone) : gracePair a b = true → Reading xs ys →
      Reading (a :: b :: xs) ((b.1, a.2 + b.2) :: ys)

def noGrace : List Tone → Bool
  | a :: b :: xs => !gracePair a b && noGrace (b :: xs)
  | _ => true

theorem literal (xs : List Tone) : Reading xs xs := by
  induction xs with
  | nil => exact .empty
  | cons x _ ih => exact .single x ih

theorem unique_iff (xs : List Tone) : (∃! ys, Reading xs ys) ↔ noGrace xs = true := by
  have fixed : (∃! ys, Reading xs ys) ↔ ∀ ys, Reading xs ys → ys = xs := by
    constructor
    · intro h ys hy; exact h.unique hy (literal xs)
    · intro h; exact ⟨xs, literal xs, h⟩
  rw [fixed]
  clear fixed
  constructor
  · induction xs with
    | nil => intro _; rfl
    | cons a xs ih =>
      intro h
      have ht := ih fun ys hy ↦ (List.cons.inj (h _ (.single a hy))).2
      cases xs with
      | nil => rfl
      | cons b xs =>
        rw [noGrace, Bool.and_eq_true]
        refine ⟨?_, ht⟩
        cases he : gracePair a b with
        | false => rfl
        | true =>
          have bad := congrArg List.length (h _ (.grace a b he (literal xs)))
          simp at bad
  · intro h ys hy
    induction hy with
    | empty => rfl
    | @single xs ys x _ ih =>
      apply congrArg (x :: ·)
      apply ih
      cases xs with
      | nil => rfl
      | cons y xs => exact (Bool.and_eq_true _ _ |>.mp h).2
    | grace a b hab _ _ => simp [noGrace, hab] at h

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
