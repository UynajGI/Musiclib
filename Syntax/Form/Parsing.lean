import Mathlib.Data.List.Basic

namespace Musiclib.Syntax.Parsing

inductive Tree (Q A : Type) where
  | leaf (q : Q) (xs : List A)
  | unary (q : Q) (child : Tree Q A)
  | split (q : Q) (left right : Tree Q A)

structure Grammar (Q A : Type) where
  terminal : Q → List A → Bool
  unary : Q → List Q
  binary : Q → List (Q × Q)

variable {Q A : Type}

def Tree.surface : Tree Q A → List A
  | .leaf _ xs => xs
  | .unary _ t => t.surface
  | .split _ l r => l.surface ++ r.surface

inductive Derives (g : Grammar Q A) : Q → Tree Q A → Prop where
  | leaf {q xs} : g.terminal q xs = true → Derives g q (.leaf q xs)
  | unary {q a t} : a ∈ g.unary q → Derives g a t → Derives g q (.unary q t)
  | split {q a b l r} : (a,b) ∈ g.binary q → Derives g a l → Derives g b r →
      Derives g q (.split q l r)

structure Ranking (g : Grammar Q A) where
  rank : Q → ℕ
  bound : ℕ
  lt : ∀ q, rank q < bound
  unary : ∀ q a, a ∈ g.unary q → rank a < rank q
  left : ∀ q a b, (a,b) ∈ g.binary q → ∀ t, Derives g b t → t.surface = [] → rank a < rank q
  right : ∀ q a b, (a,b) ∈ g.binary q → ∀ t, Derives g a t → t.surface = [] → rank b < rank q

variable {g : Grammar Q A}

def Ranking.height (r : Ranking g) (q : Q) (n : ℕ) := n * r.bound + r.rank q + 1

theorem Ranking.decreases (r : Ranking g) (q a : Q) {m n : ℕ} (le : m ≤ n)
    (same : m = n → r.rank a < r.rank q) : r.height a m < r.height q n := by
  unfold height
  by_cases eq : m = n
  · subst m
    have := same rfl
    omega
  have step := Nat.mul_le_mul_right r.bound (show m + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at step
  have := r.lt a
  omega

def search (g : Grammar Q A) : ℕ → Q → List A → List (Tree Q A)
  | 0, _, _ => []
  | n + 1, q, xs =>
    (if g.terminal q xs then [Tree.leaf q xs] else []) ++
    ((g.unary q).flatMap fun a ↦ (search g n a xs).map (Tree.unary q)) ++
    (g.binary q).flatMap fun ab ↦ (List.range (xs.length + 1)).flatMap fun i ↦
      (search g n ab.1 (xs.take i)).flatMap fun l ↦
        (search g n ab.2 (xs.drop i)).map (Tree.split q l)

theorem sound {n : ℕ} {q : Q} {xs : List A} {t : Tree Q A}
    (h : t ∈ search g n q xs) : Derives g q t ∧ t.surface = xs := by
  induction n generalizing q xs t with
  | zero => simp [search] at h
  | succ n ih =>
    simp only [search, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (h | ⟨a, ha, u, hu, rfl⟩) | ⟨⟨a,b⟩, hab, i, _, l, hl, r, hr, rfl⟩
    · split at h
      · rename_i term
        rw [List.mem_singleton] at h
        subst t
        exact ⟨.leaf term, rfl⟩
      · cases h
    · exact ⟨.unary ha (ih hu).1, (ih hu).2⟩
    · refine ⟨.split hab (ih hl).1 (ih hr).1, ?_⟩
      rw [Tree.surface, (ih hl).2, (ih hr).2, List.take_append_drop]

theorem complete (r : Ranking g) {q : Q} {t : Tree Q A} (h : Derives g q t)
    {n : ℕ} (enough : r.height q t.surface.length ≤ n) : t ∈ search g n q t.surface := by
  induction h generalizing n with
  | @leaf q xs ht =>
    cases n with
    | zero => simp [Ranking.height] at enough
    | succ n => simp [search, Tree.surface, ht]
  | @unary q a t ha _ ih =>
    have short := r.decreases q a (m := t.surface.length) (Nat.le_refl _) (fun _ ↦ r.unary q a ha)
    rw [Tree.surface] at enough
    cases n with
    | zero => omega
    | succ n =>
      rw [Tree.surface, search, List.mem_append, List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
        ⟨t, ih (by omega), rfl⟩⟩))
  | @split q a b l t pair hl ht il it =>
    rw [Tree.surface, List.length_append] at enough
    have dl := r.decreases q a (Nat.le_add_right l.surface.length t.surface.length) (by
      intro eq
      apply r.left q a b pair t ht
      exact List.length_eq_zero_iff.mp (by omega))
    have dt := r.decreases q b (Nat.le_add_left t.surface.length l.surface.length) (by
      intro eq
      apply r.right q a b pair l hl
      exact List.length_eq_zero_iff.mp (by omega))
    cases n with
    | zero => omega
    | succ n =>
      rw [Tree.surface, search, List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨(a,b), pair, List.mem_flatMap.mpr
        ⟨l.surface.length, ?_, ?_⟩⟩)
      · rw [List.mem_range, List.length_append]
        omega
      rw [List.take_left, List.drop_left]
      exact List.mem_flatMap.mpr ⟨l, il (by omega), List.mem_map.mpr ⟨t, it (by omega), rfl⟩⟩

def parses (r : Ranking g) (q : Q) (xs : List A) := search g (r.height q xs.length) q xs

theorem mem_parses (r : Ranking g) (q : Q) (xs : List A) (t : Tree Q A) :
    t ∈ parses r q xs ↔ Derives g q t ∧ t.surface = xs := by
  refine ⟨sound, ?_⟩
  rintro ⟨h, rfl⟩
  exact complete r h (Nat.le_refl _)

theorem no_loss (r : Ranking g) (q : Q) (xs : List A) (n : ℕ)
    (enough : r.height q xs.length ≤ n) (t : Tree Q A) :
    t ∈ search g n q xs ↔ t ∈ parses r q xs := by
  rw [mem_parses]
  refine ⟨sound, ?_⟩
  rintro ⟨h, rfl⟩
  exact complete r h enough

variable {P B : Type} {f : Grammar P A}

theorem translates_iff (r : Ranking g) (s : Ranking f) (q : Q) (p : P) (xs : List A)
    (left : Tree Q A → B) (right : Tree P A → B) :
    (parses r q xs).map left ⊆ (parses s p xs).map right ↔
      ∀ t, Derives g q t → t.surface = xs →
        ∃ u, Derives f p u ∧ u.surface = xs ∧ right u = left t := by
  constructor
  · intro inc t h eq
    have mem := inc (List.mem_map.mpr ⟨t, (mem_parses r q xs t).mpr ⟨h,eq⟩, rfl⟩)
    obtain ⟨u, hu, same⟩ := List.mem_map.mp mem
    exact ⟨u, ((mem_parses _ _ _ _).mp hu).1, ((mem_parses _ _ _ _).mp hu).2, same⟩
  · intro all x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h, eq⟩ := (mem_parses _ _ _ _).mp ht
    obtain ⟨u, hu, he, same⟩ := all t h eq
    exact List.mem_map.mpr ⟨u, (mem_parses _ _ _ _).mpr ⟨hu, he⟩, same⟩

namespace Cycle

def loop (A : Type) : Grammar Unit A := ⟨fun _ _ ↦ true, fun _ ↦ [()], fun _ ↦ []⟩

def nest (xs : List A) : ℕ → Tree Unit A
  | 0 => .leaf () xs
  | n + 1 => .unary () (nest xs n)

def depth : Tree Unit A → ℕ
  | .unary _ u => depth u + 1
  | _ => 0

theorem arbitrary (xs : List A) (n : ℕ) : Derives (loop A) () (nest xs n) ∧
    (nest xs n).surface = xs ∧ depth (nest xs n) = n := by
  induction n with
  | zero => exact ⟨.leaf rfl, rfl, rfl⟩
  | succ n ih =>
    rw [nest, Tree.surface, depth, ih.2.2]
    exact ⟨.unary (List.mem_singleton_self _) ih.1, ih.2.1, rfl⟩

theorem no_finite_list (xs : List A) (ts : List (Tree Unit A)) :
    ∃ t, Derives (loop A) () t ∧ t.surface = xs ∧ t ∉ ts := by
  have bound : ∃ n, ∀ t ∈ ts, depth t < n := by
    induction ts with
    | nil => exact ⟨0, by simp⟩
    | cons t ts ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨depth t + n + 1, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | tail
      · omega
      · have := hn u tail
        omega
  obtain ⟨n, hn⟩ := bound
  obtain ⟨h, eq, d⟩ := arbitrary xs n
  refine ⟨_, h, eq, fun ht ↦ ?_⟩
  have := hn _ ht
  omega

end Cycle
end Musiclib.Syntax.Parsing
