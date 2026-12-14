import Syntax.Traditions.JavaCycle

namespace Musiclib.Syntax.Traditions.JavaCycle.Cadence
open Ensembles

abbrev Rule := Pathet → ℕ → Finset ℕ

structure Ending where
  tick : ℕ
  key : ℕ
  deriving DecidableEq

def allowed (g : Gongan) (r : Rule) (p : Pathet) (t : ℕ) : Finset ℕ :=
  if 0 < t ∧ t ∈ g.kenong then keys p ∩ r p t else ∅

def candidates (g : Gongan) (r : Rule) (played : Finset ℕ) (xs : List Ending) :=
  ({.lima, .nem, .barang} : Finset Pathet).filter fun p ↦
    played ⊆ keys p ∧ ∀ e ∈ xs, e.key ∈ allowed g r p e.tick

variable {g : Gongan} {r : Rule} {p q : Pathet} {t i k : ℕ} {played : Finset ℕ}
  {xs : List Ending}

theorem mem_allowed : i ∈ allowed g r p t ↔
    (0 < t ∧ t ∈ g.kenong) ∧ i ∈ keys p ∧ i ∈ r p t := by
  unfold allowed
  split <;> simp_all

theorem mem_candidates : p ∈ candidates g r played xs ↔
    played ⊆ keys p ∧ ∀ e ∈ xs, e.key ∈ allowed g r p e.tick := by
  have all : p ∈ ({.lima, .nem, .barang} : Finset Pathet) := by cases p <;> decide
  simp only [candidates, Finset.mem_filter, all, true_and]

theorem unrestricted (valid : ∀ e ∈ xs, 0 < e.tick ∧ e.tick ∈ g.kenong) :
    p ∈ candidates g (fun a _ ↦ keys a) played xs ↔
      played ∪ (xs.map Ending.key).toFinset ⊆ keys p := by
  rw [mem_candidates, Finset.union_subset_iff]
  constructor
  · rintro ⟨h, ok⟩
    refine ⟨h, fun i hi ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact (mem_allowed.mp (ok e he)).2.1
  · rintro ⟨h, ok⟩
    refine ⟨h, fun e he ↦ mem_allowed.mpr ?_⟩
    have key := ok (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
    exact ⟨valid e he, key, key⟩

theorem excluded_iff (same : keys p = keys q) (hp : p ∈ candidates g r played xs) :
    q ∉ candidates g r played xs ↔ ∃ e ∈ xs, e.key ∈ r p e.tick ∧ e.key ∉ r q e.tick := by
  obtain ⟨playedOk, ends⟩ := mem_candidates.mp hp
  constructor
  · intro no
    by_contra! none
    apply no
    refine mem_candidates.mpr ⟨same ▸ playedOk, fun e he ↦ ?_⟩
    obtain ⟨edge, key, rule⟩ := mem_allowed.mp (ends e he)
    exact mem_allowed.mpr ⟨edge, same ▸ key, none e he rule⟩
  · rintro ⟨e, he, _, no⟩ ok
    exact no (mem_allowed.mp ((mem_candidates.mp ok).2 e he)).2.2

theorem lima_nem_iff (g : Gongan) (r : Rule) (played : Finset ℕ) :
    (∀ xs, .lima ∈ candidates g r played xs ↔ .nem ∈ candidates g r played xs) ↔
    (played ⊆ keys .lima → ∀ t ∈ g.kenong, 0 < t →
      keys .lima ∩ r .lima t = keys .nem ∩ r .nem t) := by
  constructor
  · intro same ok t ht pos
    ext i
    have e := same [⟨t, i⟩]
    simp only [mem_candidates, List.forall_mem_singleton, allowed, pos, ht, and_self, ite_true] at e
    exact ⟨fun hi ↦ (e.mp ⟨ok, hi⟩).2, fun hi ↦ (e.mpr ⟨ok, hi⟩).2⟩
  · intro same xs
    rw [mem_candidates, mem_candidates]
    have eq (ok : played ⊆ keys .lima) (t : ℕ) :
        allowed g r .lima t = allowed g r .nem t := by
      unfold allowed
      split
      · rename_i h
        exact same ok t h.2 h.1
      · rfl
    exact ⟨fun ⟨ok, h⟩ ↦ ⟨ok, fun e he ↦ (eq ok e.tick) ▸ h e he⟩,
      fun ⟨ok, h⟩ ↦ ⟨ok, fun e he ↦ (eq ok e.tick).symm ▸ h e he⟩⟩

def subdivide (r : Rule) (k : ℕ) : Rule := fun p x ↦ r p (x / k)

def Ending.scale (k : ℕ) (e : Ending) : Ending := ⟨e.tick * k, e.key⟩

theorem allowed_scale (g : Gongan) (r : Rule) (p : Pathet) (t : ℕ) (hk : 0 < k) :
    allowed (g.refine k hk) (subdivide r k) p (t * k) = allowed g r p t := by
  have edge : t * k ∈ (g.refine k hk).kenong ↔ t ∈ g.kenong := by
    rw [g.kenong_iff hk]
    exact ⟨fun ⟨_, h, e⟩ ↦ Nat.eq_of_mul_eq_mul_right hk e ▸ h, fun h ↦ ⟨t, h, rfl⟩⟩
  simp only [allowed, edge, Nat.mul_pos_iff_of_pos_right hk, subdivide, Nat.mul_div_cancel _ hk]

theorem allowed_origin (hk : 0 < k) (h : i ∈ allowed (g.refine k hk) (subdivide r k) p t) :
    ∃! j, i ∈ allowed g r p j ∧ j * k = t := by
  obtain ⟨j, _, rfl⟩ := (g.kenong_iff hk t).mp (mem_allowed.mp h).1.2
  rw [allowed_scale] at h
  exact ⟨j, ⟨h, rfl⟩, fun _ e ↦ Nat.eq_of_mul_eq_mul_right hk e.2⟩

theorem candidates_scale (g : Gongan) (r : Rule) (played : Finset ℕ) (xs : List Ending)
    (hk : 0 < k) : candidates (g.refine k hk) (subdivide r k) played (xs.map (Ending.scale k)) =
      candidates g r played xs := by
  ext p
  simp only [mem_candidates, List.forall_mem_map, Ending.scale, allowed_scale]

namespace Example

def cycle : Gongan := ⟨2, 2, 2, 2, by decide⟩

def rule : Rule
  | .lima, 8 => {5}
  | .nem, 8 => {6}
  | .barang, 8 => {7}
  | _, _ => {2, 5, 6}

theorem observations :
    candidates cycle rule {1, 2} [⟨2, 5⟩] = {.lima, .nem} ∧
    candidates cycle rule {1, 2} [⟨2, 5⟩, ⟨8, 5⟩] = {.lima} ∧
    candidates cycle rule {1, 2} [⟨2, 5⟩, ⟨8, 6⟩] = {.nem} ∧
    candidates cycle rule {2} [⟨8, 7⟩] = {.barang} ∧
    candidates cycle rule {1, 2} [⟨8, 7⟩] = ∅ ∧
    candidates cycle rule {2} [⟨3, 5⟩] = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Example
end Musiclib.Syntax.Traditions.JavaCycle.Cadence
