import Math.Transformational.KNet

namespace Musiclib.Transformational.KNet
open Musiclib.Math.SetTheory Musiclib.Core

structure Labels (V G : Type) [Quiver V] where
  edge : {u v : V} → (u ⟶ v) → G

namespace Labels

variable {V G X : Type} [Quiver V] [Group G] [MulAction G X]

inductive Route (L : Labels V G) (root : V) : V → G → Prop
  | nil : Route L root root 1
  | forward {u v : V} {p : G} (path : Route L root u p) (e : u ⟶ v) :
      Route L root v (L.edge e * p)
  | backward {u v : V} {p : G} (path : Route L root v p) (e : u ⟶ v) :
      Route L root u ((L.edge e)⁻¹ * p)

structure Routes (L : Labels V G) (root : V) where
  transport : V → G
  unit : transport root = 1
  connected : ∀ v, L.Route root v (transport v)

def Solves (L : Labels V G) (pitch : V → X) :=
  ∀ {u v : V} (e : u ⟶ v), L.edge e • pitch u = pitch v

variable {L : Labels V G} {root : V}

theorem Route.sound {v : V} {p : G} (route : L.Route root v p) {a : V → X} (h : L.Solves a) :
    p • a root = a v := by
  induction route with
  | nil => exact one_smul _ _
  | forward _ e ih => rw [mul_smul, ih, h e]
  | backward _ e ih => rw [mul_smul, ih, ← h e, inv_smul_smul]

namespace Routes

variable (P : L.Routes root)

def loop {u v : V} (e : u ⟶ v) : G := (P.transport v)⁻¹ * (L.edge e * P.transport u)

def Fixed (b : X) := ∀ {u v : V} (e : u ⟶ v), P.loop e • b = b

theorem fixed_iff (b : X) : P.Fixed b ↔ L.Solves (fun v ↦ P.transport v • b) := by
  unfold Fixed Solves loop
  simp only [mul_smul, inv_smul_eq_iff]

theorem fundamental (tree : {u v : V} → (u ⟶ v) → Prop)
    (coherent : ∀ {u v : V} (e : u ⟶ v), tree e → L.edge e * P.transport u = P.transport v)
    (b : X) : P.Fixed b ↔ ∀ {u v : V} (e : u ⟶ v), ¬ tree e → P.loop e • b = b := by
  refine ⟨fun h _ _ e _ ↦ h e, ?_⟩
  intro h u v e
  by_cases he : tree e
  · rw [loop, coherent e he, inv_mul_cancel, one_smul]
  · exact h e he

def solutions : {a : V → X // L.Solves a} ≃ {b : X // P.Fixed b} where
  toFun a := ⟨a.val root, by
    apply (P.fixed_iff _).mpr
    have eq : (fun v ↦ P.transport v • a.val root) = a.val :=
      funext fun v ↦ (P.connected v).sound a.property
    rw [eq]
    intro u v e
    exact a.property e⟩
  invFun b := ⟨_, (P.fixed_iff _).mp b.property⟩
  left_inv a := Subtype.ext (funext fun v ↦ (P.connected v).sound a.property)
  right_inv b := Subtype.ext (show P.transport root • b.val = b.val by rw [P.unit, one_smul])

theorem solvable : (∃ a : V → X, L.Solves a) ↔ ∃ b : X, P.Fixed b := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (P.solutions ⟨a, ha⟩).property⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, (P.fixed_iff b).mp hb⟩

end Routes

def realize (L : Labels V TI) (a : V → PitchClass12) (h : L.Solves a) : KNet V :=
  ⟨a, L.edge, h⟩

theorem self_loops :
    (∀ p : PitchClass12, I 0 • p = p ↔ p = 0 ∨ p = 6) ∧ I 0 ≠ 1 ∧
    ∀ p : PitchClass12, T 1 • p ≠ p := by decide +kernel

end Labels
end Musiclib.Transformational.KNet
