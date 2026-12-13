import Syntax.Traditions.Ensembles
import Syntax.Traditions.WestAfrica

namespace Musiclib.Syntax.Traditions.Oral
open Pulse Ensembles

def breath (b : Bool) (i : ℕ) := if i % 2 = 0 then b else !b

theorem next (b : Bool) (i : ℕ) : breath b (i+1) = !(breath b i) := by
  by_cases h : i % 2 = 0
  · simp [breath, h, show (i+1) % 2 ≠ 0 by omega]
  · simp [breath, h, show (i+1) % 2 = 0 by omega]

theorem katajjait (n : ℕ) :
    (∃ f : ℕ → Bool, (∀ i, f (i+1) = !(f i)) ∧ f n = f 0) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨f, step, e⟩
    have h (i : ℕ) : f i = breath (f 0) i := by
      induction i with
      | zero => simp [breath]
      | succ i ih => rw [step, ih, next]
    rw [h n] at e
    by_contra hn
    cases eq : f 0 <;> simp [breath, hn, eq] at e
  · intro h
    exact ⟨breath true, next true, by simp [breath,h]⟩

def relativeLine (t : ℤ) (xs : List ℤ) := xs.map (· - t)

theorem waiata (s t : ℤ) (xs ys : List ℤ) :
    relativeLine s xs = relativeLine t ys ↔ ys = xs.map (· + (t-s)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [relativeLine]
  | cons x xs ih =>
    cases ys with
    | nil => simp [relativeLine]
    | cons y ys =>
      simp only [relativeLine, List.map_cons, List.cons.injEq]
      constructor
      · intro h
        have hy := h.1
        have ht : y = x + (t-s) := by omega
        subst y
        exact ⟨rfl, (ih ys).mp h.2⟩
      · rintro ⟨rfl, h⟩
        exact ⟨by omega, (ih ys).mpr h⟩

def duet (n delay : ℕ) (lead echo : ℕ → Bool) :=
  (∀ i, lead (i+1) = !(lead i)) ∧ lead n = lead 0 ∧
  (∀ i, echo (i+1) = !(echo i)) ∧ echo n = echo 0 ∧
  ∀ i, 2*i + delay = 2*i + 1 ∧ echo i = lead i

theorem duet_iff (n delay : ℕ) :
    (∃ lead echo, duet n delay lead echo) ↔ n % 2 = 0 ∧ delay = 1 := by
  constructor
  · rintro ⟨lead, echo, hs, hc, _, _, he⟩
    exact ⟨(katajjait n).mp ⟨lead, hs, hc⟩, by simpa using (he 0).1⟩
  · rintro ⟨hn, rfl⟩
    obtain ⟨lead, hs, hc⟩ := (katajjait n).mpr hn
    exact ⟨lead, lead, hs, hc, hs, hc, fun _ ↦ ⟨rfl, rfl⟩⟩

theorem duet_unique {n d : ℕ} {f g : ℕ → Bool} (h : duet n d f g) :
    f = breath (f 0) ∧ g = f := by
  refine ⟨?_, funext fun i ↦ (h.2.2.2.2 i).2⟩
  funext i
  induction i with
  | zero => simp [breath]
  | succ i ih => rw [h.1, ih, next]

theorem duet_examples : (∃ f g, duet 4 1 f g) ∧ ¬ (∃ f g, duet 3 1 f g) ∧
    ¬ (∃ f g, duet 4 0 f g) := by simp [duet_iff]

structure Syllable where
  text : String
  onset : ℤ
  continuation : List ℤ

def Syllable.notes (x : Syllable) := x.onset :: x.continuation

def setting (t : ℤ) (xs : List Syllable) := xs.map fun x ↦ relativeLine t x.notes

theorem setting_iff (s t : ℤ) (xs ys : List Syllable) :
    setting s xs = setting t ys ↔
    List.Forall₂ (fun x y ↦ y.notes = x.notes.map (· + (t-s))) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [setting]
  | cons x xs ih =>
    cases ys with
    | nil => simp [setting]
    | cons y ys =>
      change relativeLine s x.notes :: setting s xs = relativeLine t y.notes :: setting t ys ↔ _
      rw [List.cons.injEq, waiata, ih, List.forall₂_cons]

private theorem flatten_setting (r : ℤ) (zs : List Syllable) :
    relativeLine r (zs.flatMap Syllable.notes) = (setting r zs).flatten := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change relativeLine r (z.notes ++ zs.flatMap Syllable.notes) =
      relativeLine r z.notes ++ (setting r zs).flatten
    rw [← ih]
    exact List.map_append

theorem setting_flat (s t : ℤ) (xs ys : List Syllable) (h : setting s xs = setting t ys) :
    ys.flatMap Syllable.notes = (xs.flatMap Syllable.notes).map (· + (t-s)) := by
  rw [← waiata s t, flatten_setting, flatten_setting, h]

private theorem recover_groups {α : Type} (xs ys : List (List α))
    (flat : xs.flatten = ys.flatten) (sizes : xs.map List.length = ys.map List.length) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at sizes
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at sizes
      simp only [List.flatten_cons] at flat
      have eq := congrArg (List.take x.length) flat
      rw [List.take_left, sizes.1, List.take_left] at eq
      subst y
      have rest := congrArg (List.drop x.length) flat
      rw [List.drop_left, List.drop_left] at rest
      exact congrArg (List.cons x) (ih ys rest sizes.2)

theorem setting_cuts_iff (s t : ℤ) (xs ys : List Syllable) :
    setting s xs = setting t ys ↔
      relativeLine s (xs.flatMap Syllable.notes) = relativeLine t (ys.flatMap Syllable.notes) ∧
      xs.map (fun x ↦ x.notes.length) = ys.map (fun y ↦ y.notes.length) := by
  have sizes (r : ℤ) (zs : List Syllable) :
      (setting r zs).map List.length = zs.map (fun z ↦ z.notes.length) := by
    simp [setting, relativeLine, Function.comp_def]
  rw [flatten_setting, flatten_setting, ← sizes s xs, ← sizes t ys]
  exact ⟨fun h ↦ ⟨congrArg List.flatten h, congrArg (List.map List.length) h⟩,
    fun h ↦ recover_groups _ _ h.1 h.2⟩

theorem resegmented :
    let xs : List Syllable := [⟨"a",0,[1]⟩,⟨"e",0,[]⟩]
    let ys : List Syllable := [⟨"i",5,[]⟩,⟨"o",6,[5]⟩]
    relativeLine 0 (xs.flatMap Syllable.notes) = relativeLine 5 (ys.flatMap Syllable.notes) ∧
      setting 0 xs ≠ setting 5 ys := by decide +kernel

def chau : Pattern 16 := {4,7,12,15}
def saKhun : Pattern 16 := {1,3,6,9,11,14}

theorem yodaya : stabilizer chau = {0,8} ∧ stabilizer saKhun = {0,8} ∧
    stabilizer (chau ∪ saKhun) = {0,8} ∧ rotate 4 chau ≠ chau := by decide +kernel

theorem tuki (v w g : Finset ℕ) : v ∪ w ∪ g = v ∪ w ↔ g ⊆ v ∪ w := by
  constructor
  · intro h x hx
    rw [← h]
    exact Finset.mem_union.mpr (.inr hx)
  · intro h
    ext x
    rw [Finset.mem_union]
    exact ⟨fun e ↦ e.elim id (fun hx ↦ h hx), Or.inl⟩

theorem hidden : ({0,2} : Finset ℕ) ∪ {1} ∪ {1,2} = {0,2} ∪ {1} ∧
    ({1,2} : Finset ℕ) ≠ {0,2} ∧ ({1,2} : Finset ℕ) ≠ {1} := by decide

def yawulyu (syllables notes : ℕ) (phrase rhythm : Finset ℕ) :=
  syllables = notes ∧ phrase ⊆ rhythm

theorem added_edges (s n : ℕ) (p b f : Finset ℕ) :
    yawulyu s n (p ∪ f) b ↔ yawulyu s n p b ∧ f ⊆ b := by
  simp [yawulyu, Finset.union_subset_iff, and_assoc]

theorem feet : yawulyu 6 6 {3} {2,3} ∧ ¬ yawulyu 6 6 {1,3} {2,3} ∧
    ({3} : Finset ℕ) ≠ {2,3} := by unfold yawulyu; decide

theorem honor (n : ℕ) (hn : 0 < n) (marks : Finset ℕ) (bound : ∀ x ∈ marks, x < n) :
    (∀ i : ℕ, i % n ∈ marks ↔ i % n = 0) ↔ marks = {0} := by
  constructor
  · intro h
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      simpa [Nat.mod_eq_of_lt (bound x hx)] using (h x).mp
        (by rwa [Nat.mod_eq_of_lt (bound x hx)])
    · rintro rfl
      simpa [Nat.mod_eq_of_lt hn] using (h 0).mpr (Nat.mod_eq_of_lt hn)
  · rintro rfl i; simp

theorem extra_mark : (1 : ℕ) % 4 ∈ ({0,1} : Finset ℕ) ∧ 1 % 4 ≠ (0 : ℕ) := by decide

end Musiclib.Syntax.Traditions.Oral
