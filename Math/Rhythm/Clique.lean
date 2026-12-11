import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

/-! # Certified finite clique search for cyclic difference graphs -/

namespace Musiclib.Math.Rhythm.Vuza.Search

open Finset

/-- Vertices encoded by the set bits of a natural number. -/
def vertices (s : ℕ) : Finset ℕ := s.bitIndices.toFinset

def bit (i : ℕ) := 2 ^ i

def without (s t : ℕ) := s ^^^ (s &&& t)

@[simp] theorem mem_vertices (s i : ℕ) : i ∈ vertices s ↔ s.testBit i := by simp [vertices]

@[simp] theorem vertices_zero : vertices 0 = ∅ := by ext; simp
@[simp] theorem vertices_bit (i : ℕ) : vertices (bit i) = {i} := by
  ext x; simp [bit, Nat.testBit_two_pow, eq_comm]
@[simp] theorem vertices_or (s t : ℕ) : vertices (s ||| t) = vertices s ∪ vertices t := by
  ext; simp [Nat.testBit_or]
@[simp] theorem vertices_and (s t : ℕ) : vertices (s &&& t) = vertices s ∩ vertices t := by
  ext; simp [Nat.testBit_and]
@[simp] theorem vertices_without (s t : ℕ) : vertices (without s t) = vertices s \ vertices t := by
  ext i; simp only [mem_sdiff, mem_vertices, without, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

def Clique (g : ℕ → ℕ) (C : Finset ℕ) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ vertices (g x)

private theorem Clique.subset {g : ℕ → ℕ} {C S : Finset ℕ} (h : Clique g C) (hs : S ⊆ C) :
    Clique g S := fun x hx y hy => h x (hs hx) y (hs hy)

/-- Take one independent color class greedily. Fuel may stop the scan early. -/
def color (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, s => if s = 0 then 0 else
      let i := s.log2
      let rest := without (without s (bit i)) (g i)
      bit i ||| (rest &&& color g k rest)

private theorem color_bound {g : ℕ → ℕ} {C : Finset ℕ} (hc : Clique g C) (k s : ℕ) :
    (C ∩ vertices (color g k s)).card ≤ 1 := by
  induction k generalizing s with
  | zero => simp [color]
  | succ k ih =>
    by_cases hs : s = 0
    · simp [hs, color]
    let i := s.log2
    let rest := without (without s (bit i)) (g i)
    have small := Finset.card_le_one.mp (ih rest)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [color, ite_eq_right hs, vertices_or, vertices_bit, vertices_and, mem_inter, mem_union,
      mem_singleton] at hx hy
    change x ∈ C ∧ (x = i ∨ x ∈ vertices rest ∧ x ∈ vertices (color g k rest)) at hx
    change y ∈ C ∧ (y = i ∨ y ∈ vertices rest ∧ y ∈ vertices (color g k rest)) at hy
    have excludes (v : ℕ) (hv : v ∈ vertices rest) : v ∉ vertices (g i) := by
      exact (Finset.mem_sdiff.mp (vertices_without _ _ ▸ hv)).2
    obtain ⟨hxc, hxi | ⟨hxr,hxk⟩⟩ := hx <;> obtain ⟨hyc, hyi | ⟨hyr,hyk⟩⟩ := hy
    · exact hxi.trans hyi.symm
    · subst x; by_contra h; exact excludes _ hyr (hc i hxc y hyc h)
    · subst y; by_contra h; exact excludes _ hxr (hc i hyc x hxc (Ne.symm h))
    · exact small x (mem_inter.mpr ⟨hxc,hxk⟩) y (mem_inter.mpr ⟨hyc,hyk⟩)

/-- If fewer than `k` independent color classes cover the candidates, they contain no `k`-clique. -/
def prune (g : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, s => s == 0 || prune g fuel k (without s (color g fuel s))

private theorem prune_sound {g : ℕ → ℕ} (fuel k s : ℕ) (C : Finset ℕ) (hc : Clique g C)
    (hs : C ⊆ vertices s) (h : prune g fuel k s = true) : C.card < k := by
  induction k generalizing s C with
  | zero => simp [prune] at h
  | succ k ih =>
    simp only [prune, Bool.or_eq_true, beq_iff_eq] at h
    obtain rfl | h := h
    · have hcard := Finset.card_le_card hs; simp only [vertices_zero, card_empty] at hcard; omega
    let I := vertices (color g fuel s)
    have hI := color_bound hc fuel s
    have hdiff : C \ I ⊆ vertices (without s (color g fuel s)) := by
      rw [vertices_without]; exact fun _ hx => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hsmall := ih _ _ (hc.subset Finset.sdiff_subset) hdiff h
    have hsum := Finset.card_sdiff_add_card_inter C I
    change (C ∩ I).card ≤ 1 at hI
    omega

/-- A successful search certifies the leaf predicate on every clique of the requested size.
The first branch includes the chosen vertex and keeps only its neighbors. -/
def search (g : ℕ → ℕ) (leaf : ℕ → Bool) (colorFuel : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, need, chosen, s =>
    if need = 0 then leaf chosen else if prune g colorFuel need s then true else
    let i := s.log2
    let rest := without s (bit i)
    search g leaf colorFuel fuel (need-1) (chosen ||| bit i) (rest &&& g i) &&
      search g leaf colorFuel fuel need chosen rest

theorem search_sound {g : ℕ → ℕ} {leaf : ℕ → Bool} {colorFuel fuel need chosen s : ℕ}
    (h : search g leaf colorFuel fuel need chosen s) (T : Finset ℕ)
    (hc : Clique g T) (hs : T ⊆ vertices s) (hk : T.card = need) :
    ∃ m, vertices m = vertices chosen ∪ T ∧ leaf m := by
  induction fuel generalizing need chosen s T with
  | zero => simp [search] at h
  | succ fuel ih =>
    by_cases hzero : need = 0
    · have ht : T = ∅ := Finset.card_eq_zero.mp (hk.trans hzero)
      exact ⟨chosen, by simp [ht], by simpa [search, hzero] using h⟩
    by_cases hprune : prune g colorFuel need s
    · have := prune_sound _ _ _ T hc hs hprune; omega
    simp only [search, ite_eq_right hzero, Bool.not_eq_true] at hprune h
    simp only [hprune, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    let i := s.log2
    by_cases hi : i ∈ T
    · have hsub : T.erase i ⊆ vertices (without s (bit i) &&& g i) := by
        rw [vertices_and, vertices_without, vertices_bit]
        intro x hx
        obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs hx, by simpa using hne⟩, hc i hi x hx hne.symm⟩
      obtain ⟨m, hm, hl⟩ := ih h.1 (T.erase i) (hc.subset (erase_subset _ _)) hsub (by simp [Finset.card_erase_of_mem hi,hk])
      refine ⟨m, ?_, hl⟩
      rw [hm, vertices_or, vertices_bit, union_assoc, singleton_union, insert_erase hi]
    · have hsub : T ⊆ vertices (without s (bit i)) := by
        rw [vertices_without, vertices_bit]
        intro x hx; exact mem_sdiff.mpr ⟨hs hx, by simpa using (fun he : x=i => hi (he ▸ hx))⟩
      exact ih h.2 T hc hsub hk

end Musiclib.Math.Rhythm.Vuza.Search
