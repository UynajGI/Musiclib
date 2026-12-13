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
        have tail := ih.mp h.2
        simp [tail]
      · rintro ⟨rfl, h⟩
        exact ⟨by omega, ih.mpr h⟩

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
