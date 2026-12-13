import Math.Performance.Groove

noncomputable section
namespace Musiclib.Performance.Groove

inductive Grid : ℕ → Type where
  | nil : Grid 0
  | cut {n : ℕ} (atBeat : Point) (tail : Grid n) : Grid (n + 1)

namespace Grid

def place (a : Point) (x : ℝ) : ℝ := a.val + (1 - a.val) * x

def localTime (a : Point) (x : ℝ) : ℝ := (x - a.val) / (1 - a.val)

theorem place_strict (a : Point) : StrictMono (place a) :=
  fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr a.2.2)) _

theorem local_strict (a : Point) : StrictMono (localTime a) :=
  fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.mpr a.2.2)

@[simp] theorem place_zero (a : Point) : place a 0 = a.val := by simp [place]
@[simp] theorem place_one (a : Point) : place a 1 = 1 := by simp [place]
@[simp] theorem local_self (a : Point) : localTime a a.val = 0 := by simp [localTime]
@[simp] theorem local_one (a : Point) : localTime a 1 = 1 := div_self (sub_pos.mpr a.2.2).ne'

@[simp] theorem local_place (a : Point) (x : ℝ) : localTime a (place a x) = x := by
  rw [localTime, place, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.mpr a.2.2).ne']

@[simp] theorem place_local (a : Point) (x : ℝ) : place a (localTime a x) = x := by
  rw [place, localTime, mul_div_cancel₀ _ (sub_pos.mpr a.2.2).ne']
  ring

def marks {n : ℕ} : Grid n → List ℝ
  | .nil => []
  | .cut a g => a.val :: g.marks.map (place a)

variable {n : ℕ}

def Ordered (xs : List ℝ) := (∀ x ∈ xs, x ∈ Set.Ioo (0 : ℝ) 1) ∧ xs.Pairwise (· < ·)

theorem ordered (g : Grid n) : Ordered g.marks := by
  induction g with
  | nil => simp [Ordered, marks]
  | cut a g ih =>
    obtain ⟨inRange, order⟩ := ih
    rw [Ordered, marks, List.forall_mem_cons, List.pairwise_cons, List.pairwise_map]
    have after (x : ℝ) (hx : x ∈ g.marks) : a.val < place a x := by
      simpa using place_strict a (inRange x hx).1
    refine ⟨⟨a.2, ?_⟩, ?_, order.imp (fun h ↦ place_strict a h)⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨a.2.1.trans (after x hx), by simpa using place_strict a (inRange x hx).2⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact after x hx

theorem realizes (xs : List ℝ) (h : Ordered xs) (len : xs.length = n) :
    ∃ g : Grid n, g.marks = xs := by
  induction n generalizing xs with
  | zero => exact ⟨.nil, (List.length_eq_zero_iff.mp len).symm⟩
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [Ordered, List.forall_mem_cons, List.pairwise_cons] at h
      let a : Point := ⟨x, h.1.1⟩
      have ok : Ordered (xs.map (localTime a)) := by
        rw [Ordered, List.pairwise_map]
        refine ⟨?_, h.2.2.imp (fun e ↦ local_strict a e)⟩
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have hz' : a.val < z := h.2.1 z hz
        exact ⟨by simpa using local_strict a hz', by simpa using local_strict a (h.1.2 z hz).2⟩
      obtain ⟨g, hg⟩ := ih _ ok (by simpa using len)
      refine ⟨.cut a g, ?_⟩
      rw [marks, hg, List.map_map]
      simp [Function.comp_def, a]

def phase {k : ℕ} : Grid k → Grid k → ℝ → ℝ
  | .nil, .nil, x => x
  | .cut a g, .cut b h, x => if x ≤ a.val then Groove.phase a b x
    else place b (phase g h (localTime a x))

theorem phase_cut (a b : Point) (g h : Grid n) (x : ℝ) :
    phase (.cut a g) (.cut b h) x = if x ≤ a.val then Groove.phase a b x
      else place b (phase g h (localTime a x)) := by rw [phase]

@[simp] theorem zero (g h : Grid n) : phase g h 0 = 0 := by
  cases g with
  | nil => cases h; rfl
  | cut a g =>
    cases h with
    | cut b h => rw [phase, ite_eq_left a.2.1.le, phase_zero]

@[simp] theorem one (g h : Grid n) : phase g h 1 = 1 := by
  induction g with
  | nil => cases h; rfl
  | cut a g ih =>
    cases h with
    | cut b h => rw [phase, ite_eq_right a.2.2.not_ge, local_one, ih, place_one]

theorem strict (g h : Grid n) : StrictMono (phase g h) := by
  induction g with
  | nil => cases h; exact strictMono_id
  | cut a g ih =>
    cases h with
    | cut b h =>
      intro x y hxy
      by_cases hy : y ≤ a.val
      · rw [phase, ite_eq_left (hxy.le.trans hy), phase, ite_eq_left hy]
        exact phase_strict a b hxy
      rw [phase_cut a b g h y, ite_eq_right hy]
      by_cases hx : x ≤ a.val
      · rw [phase, ite_eq_left hx]
        apply (phase_le a b hx).trans_lt
        have pos := ih h (local_strict a (lt_of_not_ge hy))
        simpa using place_strict b pos
      rw [phase, ite_eq_right hx]
      exact place_strict b (ih h (local_strict a hxy))

theorem comp (g h k : Grid n) (x : ℝ) : phase h k (phase g h x) = phase g k x := by
  induction g generalizing x with
  | nil => cases h; cases k; rfl
  | cut a g ih =>
    cases h with
    | cut b h =>
      cases k with
      | cut c k =>
        by_cases hx : x ≤ a.val
        · rw [phase_cut a b g h x, ite_eq_left hx, phase,
            ite_eq_left (phase_le a b hx), phase, ite_eq_left hx, phase_comp]
        have pos := strict g h (local_strict a (lt_of_not_ge hx))
        have gt : b.val < place b (phase g h (localTime a x)) := by
          simpa using place_strict b pos
        rw [phase_cut a b g h x, ite_eq_right hx, phase, ite_eq_right gt.not_ge,
          local_place, ih, phase_cut a c g k x, ite_eq_right hx]

theorem self (g : Grid n) (x : ℝ) : phase g g x = x := by
  induction g generalizing x with
  | nil => rfl
  | cut a g ih =>
    by_cases h : x ≤ a.val
    · rw [phase, ite_eq_left h, Groove.phase, ite_eq_left h, div_self a.2.1.ne', one_mul]
    · rw [phase, ite_eq_right h, ih, place_local]

theorem map_marks (g h : Grid n) : g.marks.map (phase g h) = h.marks := by
  induction g with
  | nil => cases h; rfl
  | cut a g ih =>
    cases h with
    | cut b h =>
      rw [marks, marks, List.map_cons, phase, ite_eq_left le_rfl, phase_break, ← ih h]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_inj_left.mpr
      intro x hx
      have ha : a.val < place a x := by simpa using place_strict a ((ordered g).1 x hx).1
      simp only [Function.comp_apply, phase, ite_eq_right ha.not_ge, local_place]

theorem single (a b : Point) : phase (.cut a .nil) (.cut b .nil) = Groove.phase a b := by
  funext x
  by_cases h : x ≤ a.val
  · rw [phase, ite_eq_left h]
  rw [phase, ite_eq_right h, phase, place, localTime, Groove.phase, ite_eq_right h]
  field_simp [(sub_pos.mpr a.2.2).ne']
  ring

def warp (g h : Grid n) (t : ℝ) := (⌊t⌋ : ℝ) + phase g h (t - ⌊t⌋)

theorem floor (g h : Grid n) (t : ℝ) : ⌊warp g h t⌋ = ⌊t⌋ := by
  have lo := (strict g h).monotone (sub_nonneg.mpr (Int.floor_le t))
  have hi := strict g h (show t - (⌊t⌋ : ℝ) < 1 by linarith [Int.lt_floor_add_one t])
  rw [zero] at lo
  rw [one] at hi
  rw [Int.floor_eq_iff, warp]
  constructor <;> linarith

theorem warp_comp (g h k : Grid n) : warp h k ∘ warp g h = warp g k := by
  funext t
  rw [Function.comp_apply, warp, floor, warp, add_sub_cancel_left, comp]
  rfl

theorem warp_inverse (g h : Grid n) (t : ℝ) : warp h g (warp g h t) = t := by
  rw [warp, floor, warp, add_sub_cancel_left, comp, self]
  ring

theorem warp_strict (g h : Grid n) : StrictMono (warp g h) := by
  intro x y hxy
  rcases (Int.floor_mono hxy.le).eq_or_lt with he | hl
  · unfold warp
    rw [he]
    exact add_lt_add_right (strict _ _ (sub_lt_sub_right hxy _)) _
  · have e : ⌊warp g h x⌋ < ⌊warp g h y⌋ := by simpa only [floor] using hl
    exact lt_of_not_ge (fun hge ↦ e.not_ge (Int.floor_mono hge))

theorem beat (g h : Grid n) (i : ℤ) : warp g h i = i := by simp [warp]

end Grid
end Musiclib.Performance.Groove
