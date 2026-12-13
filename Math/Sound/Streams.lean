import Core.Pitch
import Math.Sound.Scene
import Mathlib.Data.Multiset.ZeroCons

namespace Musiclib.Sound.Streams
open Musiclib.Core Multiset

variable {α : Type}

def frame (p : α × α) : Multiset α := p.1 ::ₘ p.2 ::ₘ 0

theorem frame_swap (p : α × α) : frame p.swap = frame p := cons_swap _ _ _

theorem frame_iff (p q : α × α) : frame p = frame q ↔ p = q ∨ p = q.swap := by
  constructor
  · intro e
    have h : p.1 ∈ frame q := e ▸ (show p.1 ∈ frame p from mem_cons_self _ _)
    simp only [frame, mem_cons, notMem_zero, or_false] at h
    have first (r : α × α) (hr : p.1 = r.1) (he : frame p = frame r) : p = r := by
      rw [frame, frame, hr, cons_inj_right, cons_inj_left] at he
      exact Prod.ext hr he
    rcases h with h | h
    · exact Or.inl (first q h e)
    · exact Or.inr (first q.swap h (e.trans (frame_swap _).symm))
  · rintro (rfl | rfl)
    · rfl
    · exact frame_swap _

def voices (x y : α × α) : Multiset (α × α) := frame ((x.1, y.1), (x.2, y.2))

theorem crossed_iff (x y : α × α) :
    voices x y = voices x y.swap ↔ x.1 = x.2 ∨ y.1 = y.2 := by
  simp [voices, frame_iff, Prod.swap, eq_comm, or_comm]

def Follows (R : α → α → Prop) (x y : α × α) := R x.1 y.1 ∧ R x.2 y.2

def assignments (R : α → α → Prop) (x : α × α) (m : Multiset α) : Set (Multiset (α × α)) :=
  {v | ∃ y, frame y = m ∧ Follows R x y ∧ voices x y = v}

theorem solutions (R : α → α → Prop) (x y : α × α) (v : Multiset (α × α)) :
    v ∈ assignments R x (frame y) ↔
      Follows R x y ∧ voices x y = v ∨ Follows R x y.swap ∧ voices x y.swap = v := by
  constructor
  · rintro ⟨p, hp, h, he⟩
    rcases (frame_iff _ _).mp hp with rfl | rfl
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr ⟨h, he⟩
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · exact ⟨y, rfl, h, he⟩
    · exact ⟨y.swap, frame_swap y, h, he⟩

theorem unique_iff (R : α → α → Prop) (x y : α × α) (h : Follows R x y) :
    assignments R x (frame y) = {voices x y} ↔
      ¬ Follows R x y.swap ∨ x.1 = x.2 ∨ y.1 = y.2 := by
  rw [← crossed_iff]
  constructor
  · intro he
    by_cases hs : Follows R x y.swap
    · have hm := (solutions R x y (voices x y.swap)).mpr (Or.inr ⟨hs, rfl⟩)
      rw [he, Set.mem_singleton_iff] at hm
      exact Or.inr hm.symm
    exact Or.inl hs
  · intro he
    ext v
    rw [solutions, Set.mem_singleton_iff]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hs, rfl⟩)
      · rfl
      · exact (he.resolve_left (not_not.mpr hs)).symm
    · rintro rfl
      exact Or.inl ⟨h, rfl⟩

theorem coherent_iff (x y : Scene.Observation × Scene.Observation) (gap limit p c : ℝ)
    (h₁ : Scene.coherent [x.1, y.1] gap limit p c)
    (h₂ : Scene.coherent [x.2, y.2] gap limit p c) (hx : x.1 ≠ x.2) (hy : y.1 ≠ y.2) :
    assignments (fun a b ↦ Scene.coherent [a, b] gap limit p c) x (frame y) = {voices x y} ↔
      ¬ (Scene.coherent [x.1, y.2] gap limit p c ∧ Scene.coherent [x.2, y.1] gap limit p c) := by
  have h : Follows (fun a b ↦ Scene.coherent [a, b] gap limit p c) x y := ⟨h₁, h₂⟩
  exact (unique_iff _ _ _ h).trans (or_iff_left (not_or.mpr ⟨hx, hy⟩))

def within (n : ℕ) (p q : SpelledPitch) := (q.chromatic - p.chromatic).natAbs ≤ n

theorem crossing :
    let x : SpelledPitch × SpelledPitch := (⟨.C, 0, 4⟩, ⟨.G, 0, 4⟩)
    let y : SpelledPitch × SpelledPitch := (⟨.D, 0, 4⟩, ⟨.F, 0, 4⟩)
    voices x y ≠ voices x y.swap ∧
    voices x y ∈ assignments (within 5) x (frame y) ∧
    voices x y.swap ∈ assignments (within 5) x (frame y) ∧
    assignments (within 2) x (frame y) = {voices x y} := by
  dsimp only
  refine ⟨?_, ⟨_, rfl, ?_, rfl⟩, ⟨_, frame_swap _, ?_, rfl⟩, (unique_iff _ _ _ ?_).mpr ?_⟩
  · rw [Ne, crossed_iff]
    decide
  all_goals
    unfold Follows within
    decide

end Musiclib.Sound.Streams
