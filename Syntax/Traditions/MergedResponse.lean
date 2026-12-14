import Syntax.Traditions.Ensembles

namespace Musiclib.Syntax.Traditions.Ensembles
open Pulse

variable {n : ℕ} [NeZero n]

def delays (p u : Pattern n) (allowed : Finset (ZMod n)) :=
  allowed.filter fun d ↦ u \ p ⊆ rotate d p ∧ rotate d p ⊆ u

theorem union_iff (p q u : Pattern n) : u = p ∪ q ↔ p ⊆ u ∧ u \ p ⊆ q ∧ q ⊆ u := by
  constructor
  · rintro rfl
    refine ⟨Finset.subset_union_left, ?_, Finset.subset_union_right⟩
    intro x hx
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp h).resolve_left hn
  · rintro ⟨hp, hd, hq⟩
    ext x
    rw [Finset.mem_union]
    constructor
    · intro hx
      by_cases h : x ∈ p
      · exact .inl h
      exact .inr (hd (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    · exact fun h ↦ h.elim (fun ha ↦ hp ha) (fun hb ↦ hq hb)

theorem unique_merged (p u : Pattern n) (allowed : Finset (ZMod n)) :
    (∃! d, d ∈ allowed ∧ u = p ∪ rotate d p) ↔ p ⊆ u ∧ (delays p u allowed).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨d, ⟨hd, he⟩, hu⟩
    obtain ⟨hp, hr⟩ := (union_iff _ _ _).mp he
    refine ⟨hp, d, ?_⟩
    ext e
    rw [delays, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ hu e ⟨h.1, (union_iff _ _ _).mpr ⟨hp,h.2⟩⟩, fun h ↦ h.symm ▸ ⟨hd,hr⟩⟩
  · rintro ⟨hp, d, hd⟩
    have mem (e : ZMod n) : e ∈ allowed ∧ u = p ∪ rotate e p ↔ e = d := by
      constructor
      · rintro ⟨he, hu⟩
        have hdelay : e ∈ delays p u allowed := by
          rw [delays, Finset.mem_filter]
          exact ⟨he, (union_iff _ _ _).mp hu |>.2⟩
        rw [hd, Finset.mem_singleton] at hdelay
        exact hdelay
      · intro he
        subst e
        have hdelay : d ∈ delays p u allowed := by rw [hd]; simp
        rw [delays, Finset.mem_filter] at hdelay
        obtain ⟨hd, hparts⟩ := hdelay
        exact ⟨hd, (union_iff _ _ _).mpr ⟨hp, hparts.1, hparts.2⟩⟩
    exact ⟨d, (mem d).mpr rfl, fun e ↦ (mem e).mp⟩

theorem masked :
    let p : Pattern 3 := {0,1}
    rotate 1 p ≠ rotate 2 p ∧ p ∪ rotate 1 p = p ∪ rotate 2 p ∧
      (delays p {0,1,2} {1,2}).card = 2 ∧ (delays p p {0,1,2}).card = 1 := by
  decide +kernel

end Musiclib.Syntax.Traditions.Ensembles
