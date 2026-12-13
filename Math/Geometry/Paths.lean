import Math.Geometry.VoiceLeading

namespace Musiclib.Math.Geometry.VoiceLeading.Paths
open scoped ENNReal Classical
noncomputable section

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
abbrev Frame (n : ℕ) := Fin n → ℝ
abbrev Steps (n : ℕ) := List (Frame n × Order n)

variable {n : ℕ} (p : ℝ≥0∞)

def segment (x y : Frame n) (e : Order n) :=
  dist (pitchClasses p x) (reorder e (pitchClasses p y))

def minimum (x y : Frame n) := minDist (pitchClasses p x) (pitchClasses p y)

def total (x : Frame n) (a : Order n) : Steps n → ℝ
  | [] => 0
  | (y,e) :: rest =>
    dist (reorder a (pitchClasses p x)) (reorder (a.trans e) (pitchClasses p y)) +
      total y (a.trans e) rest

def lower (x : Frame n) : List (Frame n) → ℝ
  | [] => 0
  | y :: rest => minimum p x y + lower y rest

def optimal (x : Frame n) : Steps n → Prop
  | [] => True
  | (y,e) :: rest => segment p x y e = minimum p x y ∧ optimal y rest

def finish (a : Order n) (xs : Steps n) : Order n := xs.foldl (fun b ye ↦ b.trans ye.2) a

theorem extend (a b : Order n) : ∃! e : Order n, a.trans e = b := by
  refine ⟨a.symm.trans b,by ext i; simp,?_⟩
  intro e he
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := a.surjective i
  simpa using congrArg (fun t : Order n ↦ t j) he

theorem select_steps (x : Frame n) (ys : List (Frame n)) :
    ∃ xs : Steps n, xs.map Prod.fst = ys ∧ optimal p x xs := by
  induction ys generalizing x with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons y ys ih =>
    obtain ⟨xs,h,ok⟩ := ih y
    exact ⟨(y,matching (pitchClasses p x) (pitchClasses p y)) :: xs,
      by simp only [List.map_cons,h],rfl,ok⟩

variable {p} (hp : p = ∞ ∨ 0 < p.toReal)
include hp

theorem splice (x y : Frame n) (a e : Order n) (xs : Steps n) :
    total p x a ((y,e) :: xs) = segment p x y e + total p y (a.trans e) xs := by
  rw [total]
  exact congrArg (· + total p y (a.trans e) xs)
    (reorder_isometry hp a (pitchClasses p x) (reorder e (pitchClasses p y)))

theorem bound (x : Frame n) (a : Order n) (xs : Steps n) :
    lower p x (xs.map Prod.fst) ≤ total p x a xs := by
  induction xs generalizing x a with
  | nil => exact le_rfl
  | cons ye xs ih =>
    obtain ⟨y,e⟩ := ye
    rw [splice hp,List.map_cons,lower]
    exact add_le_add (minDist_le _ _ e) (ih y (a.trans e))

theorem optimal_iff (x : Frame n) (a : Order n) (xs : Steps n) :
    total p x a xs = lower p x (xs.map Prod.fst) ↔ optimal p x xs := by
  induction xs generalizing x a with
  | nil => exact ⟨fun _ ↦ trivial,fun _ ↦ rfl⟩
  | cons ye xs ih =>
    obtain ⟨y,e⟩ := ye
    rw [splice hp,List.map_cons,lower,optimal,← ih y (a.trans e)]
    have h₁ : minimum p x y ≤ segment p x y e := minDist_le _ _ _
    have h₂ := bound hp y (a.trans e) xs
    constructor
    · intro eq
      constructor <;> linarith
    rintro ⟨he,ht⟩
    rw [he,ht]

theorem memoryless (x : Frame n) (a : Order n) (ys : List (Frame n)) :
    IsLeast {r | ∃ xs : Steps n, xs.map Prod.fst = ys ∧ total p x a xs = r} (lower p x ys) := by
  obtain ⟨xs,rfl,h⟩ := select_steps p x ys
  refine ⟨⟨xs,rfl,(optimal_iff hp x a xs).mpr h⟩,?_⟩
  rintro _ ⟨zs,hz,rfl⟩
  rw [← hz]
  exact bound hp x a zs

omit hp

structure Rules (n : ℕ) where
  fixed : Set (Fin n)
  range : Fin n → Set ℝ
  below : Fin n → Fin n → Prop

def Rules.permits (r : Rules n) (x : Frame n) (a : Order n) :=
  (∀ i ∈ r.fixed, a i = i) ∧ (∀ i, x (a i) ∈ r.range i) ∧
  ∀ i j, r.below i j → x (a i) ≤ x (a j)

def legal (r : Rules n) (x : Frame n) (a : Order n) : Steps n → Prop
  | [] => r.permits x a
  | (y,e) :: rest => r.permits x a ∧ legal r y (a.trans e) rest

def endings (p : ℝ≥0∞) (r : Rules n) (x : Frame n) (a : Order n) :
    List (Frame n) → Finset (Order n)
  | [] => if r.permits x a then {a} else ∅
  | y :: rest => if r.permits x a then
      (Finset.univ.filter fun e ↦ segment p x y e = minimum p x y).biUnion fun e ↦
        endings p r y (a.trans e) rest
    else ∅

theorem mem_endings (r : Rules n) (x : Frame n) (a b : Order n) (ys : List (Frame n)) :
    b ∈ endings p r x a ys ↔ ∃ xs : Steps n, xs.map Prod.fst = ys ∧ legal r x a xs ∧
      optimal p x xs ∧ finish a xs = b := by
  induction ys generalizing x a with
  | nil =>
    by_cases h : r.permits x a <;> simp [endings,legal,optimal,finish,h]
    exact eq_comm
  | cons y ys ih =>
    rw [endings]
    constructor
    · intro h
      split at h
      · rename_i hx
        obtain ⟨e,he,k⟩ := Finset.mem_biUnion.mp h
        obtain ⟨xs,hm,hl,ho,hf⟩ := (ih y (a.trans e)).mp k
        exact ⟨(y,e) :: xs,by simp only [List.map_cons,hm],⟨hx,hl⟩,
          ⟨(Finset.mem_filter.mp he).2,ho⟩,hf⟩
      simp at h
    rintro ⟨_ | ⟨⟨z,e⟩,xs⟩,hm,hl,ho,hf⟩
    · cases hm
    change z :: xs.map Prod.fst = y :: ys at hm
    obtain ⟨hy,hys⟩ := List.cons.inj hm
    subst z
    rw [legal] at hl
    rw [optimal] at ho
    rw [ite_eq_left hl.1, Finset.mem_biUnion]
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho.1⟩,
      (ih y (a.trans e)).mpr ⟨xs,hys,hl.2,ho.2,hf⟩⟩

include hp in
theorem pinned_iff (r : Rules n) (x : Frame n) (a : Order n) (ys : List (Frame n))
    (accept : Order n → Prop) :
    (∃ xs : Steps n, xs.map Prod.fst = ys ∧ legal r x a xs ∧ accept (finish a xs) ∧
      total p x a xs = lower p x ys) ↔ ∃ b ∈ endings p r x a ys, accept b := by
  constructor
  · rintro ⟨xs,rfl,hl,ok,eq⟩
    exact ⟨_, (mem_endings ..).mpr ⟨xs,rfl,hl,(optimal_iff hp x a xs).mp eq,rfl⟩,ok⟩
  rintro ⟨b,h,ok⟩
  obtain ⟨xs,rfl,hl,ho,rfl⟩ := (mem_endings ..).mp h
  exact ⟨xs,rfl,hl,ok,(optimal_iff hp x a xs).mpr ho⟩

end
end Musiclib.Math.Geometry.VoiceLeading.Paths
