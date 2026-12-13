import Math.Observation
import Mathlib.Data.Fintype.Basic

namespace Musiclib.Syntax.Polyphony.JointChoice.Windows
open Musiclib.Math.Observation

variable {A : Type}

abbrev Rule (A : Type) := A → A → Bool

def Walk : List (Rule A) → A → A → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, r x z = true ∧ Walk rs z y

theorem walk_append (l r : List (Rule A)) (x y : A) :
    Walk (l ++ r) x y ↔ ∃ z, Walk l x z ∧ Walk r z y := by
  induction l generalizing x with
  | nil => simp [Walk]
  | cons a l ih =>
    simp only [List.cons_append, Walk, ih]
    exact ⟨fun ⟨b, hb, z, hz, hr⟩ ↦ ⟨z, ⟨b, hb, hz⟩, hr⟩,
      fun ⟨z, ⟨b, hb, hz⟩, hr⟩ ↦ ⟨b, hb, z, hz, hr⟩⟩

section Finite
variable [Fintype A]

def forward : List (Rule A) → Finset A → Finset A
  | [], s => s
  | r :: rs, s => forward rs (Finset.univ.filter fun y ↦ ∃ x ∈ s, r x y = true)

def backward : List (Rule A) → Finset A → Finset A
  | [], t => t
  | r :: rs, t => Finset.univ.filter fun x ↦ ∃ y ∈ backward rs t, r x y = true

theorem mem_forward (rs : List (Rule A)) (s : Finset A) (y : A) :
    y ∈ forward rs s ↔ ∃ x ∈ s, Walk rs x y := by
  induction rs generalizing s with
  | nil => simp [forward, Walk]
  | cons r rs ih =>
    rw [forward, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk]
    exact ⟨fun ⟨z, ⟨x, hx, hz⟩, hw⟩ ↦ ⟨x, hx, z, hz, hw⟩,
      fun ⟨x, hx, z, hz, hw⟩ ↦ ⟨z, ⟨x, hx, hz⟩, hw⟩⟩

theorem mem_backward (rs : List (Rule A)) (t : Finset A) (x : A) :
    x ∈ backward rs t ↔ ∃ y ∈ t, Walk rs x y := by
  induction rs generalizing x with
  | nil => simp [backward, Walk]
  | cons r rs ih =>
    simp only [backward, Finset.mem_filter, Finset.mem_univ, true_and, ih, Walk]
    exact ⟨fun ⟨z, ⟨y, hy, hw⟩, hz⟩ ↦ ⟨y, hy, z, hz, hw⟩,
      fun ⟨y, hy, z, hz, hw⟩ ↦ ⟨z, ⟨y, hy, hw⟩, hz⟩⟩

theorem splice [DecidableEq A] (l r : List (Rule A)) (s t : Finset A) :
    (∃ x ∈ s, ∃ y ∈ t, Walk (l ++ r) x y) ↔ (forward l s ∩ backward r t).Nonempty := by
  simp only [Finset.Nonempty, Finset.mem_inter, mem_forward, mem_backward, walk_append]
  exact ⟨fun ⟨x, hx, y, hy, z, hz, hw⟩ ↦ ⟨z, ⟨x, hx, hz⟩, y, hy, hw⟩,
    fun ⟨z, ⟨x, hx, hz⟩, y, hy, hw⟩ ↦ ⟨x, hx, y, hy, z, hz, hw⟩⟩

end Finite

abbrev Triple (A : Type) := A → A → A → Bool

def shift [DecidableEq A] (r : Triple A) : Rule (A × A) :=
  fun x y ↦ decide (x.2 = y.1) && r x.1 x.2 y.2

def Continue : List (Triple A) → A × A → List A → Prop
  | [], _, xs => xs = []
  | _ :: _, _, [] => False
  | r :: rs, (a, b), c :: cs => r a b c = true ∧ Continue rs (b, c) cs

theorem last_pair [DecidableEq A] (rs : List (Triple A)) (x : A × A) :
    (∃ cs, Continue rs x cs) ↔ ∃ y, Walk (rs.map shift) x y := by
  induction rs generalizing x with
  | nil => exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ ⟨[], rfl⟩⟩
  | cons r rs ih =>
    obtain ⟨a, b⟩ := x
    constructor
    · rintro ⟨_ | ⟨c, cs⟩, h⟩
      · exact False.elim h
      obtain ⟨ok, rest⟩ := h
      obtain ⟨y, hy⟩ := (ih (b, c)).mp ⟨cs, rest⟩
      exact ⟨y, (b, c), by simp [shift, ok], hy⟩
    rintro ⟨y, ⟨u, c⟩, ok, hy⟩
    simp only [shift, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, hc⟩ := ok
    obtain ⟨cs, rest⟩ := (ih _).mpr ⟨y, hy⟩
    exact ⟨c :: cs, hc, rest⟩

theorem summary_iff {B : Type} (rs : List (Triple A)) (q : A × A → B) :
    (∃! f, Factors q (Continue rs) f) ↔
      ∀ x y, q x = q y → ∀ cs, Continue rs x cs ↔ Continue rs y cs := by
  rw [unique_factor_iff]
  exact ⟨fun h x y e cs ↦ iff_of_eq (congrFun (h x y e) cs),
    fun h x y e ↦ funext fun cs ↦ propext (h x y e cs)⟩

open Musiclib.Core

def returns : Triple PitchClass12 := fun a _ c ↦ decide (a = c)

theorem last_note_fails : ¬ ∃! f, Factors Prod.snd (Continue [returns]) f := by
  rw [summary_iff]
  intro h
  have eq := h (0, 1) (1, 1) rfl [0]
  simp [Continue, returns] at eq
  exact (by decide : (1 : PitchClass12) ≠ 0) eq

end Musiclib.Syntax.Polyphony.JointChoice.Windows
