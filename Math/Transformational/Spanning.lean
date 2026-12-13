import Math.Transformational.Holonomy
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

namespace Musiclib.Transformational.KNet.Labels
open scoped Classical

variable {V G X : Type} [Quiver V] [Group G] [MulAction G X]

abbrev Weak (V : Type) [Quiver V] := Quiver.IsStronglyConnected (Quiver.Symmetrify V)
abbrev Walk (r v : V) := @Quiver.Path (Quiver.Symmetrify V) _ r v
abbrev Twin (u v : V) := (u ⟶ v) ⊕ (v ⟶ u)
abbrev Incoming (v : V) := Σ u : V, Twin u v

namespace Shortest

variable (h : Weak V) (r : V)

theorem available (hc : Weak V) (a v : V) : ∃ n : ℕ, ∃ p : Walk a v, p.length = n := by
  obtain ⟨p⟩ := hc a v
  exact ⟨_,p,rfl⟩

noncomputable def depth (hc : Weak V) (a v : V) := Nat.find (available hc a v)

theorem min (v : V) (p : Walk r v) : depth h r v ≤ p.length :=
  Nat.find_min' (available h r v) ⟨p,rfl⟩

theorem zero : depth h r r = 0 := Nat.eq_zero_of_le_zero (min h r r .nil)

theorem incoming (v : V) (ne : v ≠ r) :
    ∃ e : Incoming v, depth h r e.1 + 1 = depth h r v := by
  obtain ⟨p,hp⟩ : ∃ p : Walk r v, p.length = depth h r v := Nat.find_spec (available h r v)
  cases p with
  | nil => exact (ne rfl).elim
  | @cons u v p e =>
    refine ⟨⟨u,e⟩, ?_⟩
    change depth h r u + 1 = depth h r v
    have lo := min h r u p
    obtain ⟨q,hq⟩ : ∃ q : Walk r u, q.length = depth h r u := Nat.find_spec (available h r u)
    have hi := min h r v (q.cons e)
    change p.length + 1 = depth h r v at hp
    change depth h r v ≤ q.length + 1 at hi
    omega

end Shortest

structure Tree (r : V) where
  level : V → ℕ
  zero : level r = 0
  parent : ∀ v, v ≠ r → Incoming v
  lower : ∀ v h, level (parent v h).1 + 1 = level v

noncomputable def spanning (h : Weak V) (r : V) : Tree r where
  level := Shortest.depth h r
  zero := Shortest.zero h r
  parent v ne := (Shortest.incoming h r v ne).choose
  lower v ne := (Shortest.incoming h r v ne).choose_spec

variable {r u v : V}

def along (L : Labels V G) : Twin u v → G
  | .inl e => L.edge e
  | .inr e => (L.edge e)⁻¹

theorem extend (L : Labels V G) {p : G} (e : Twin u v) (a : L.Route r u p) :
    L.Route r v (L.along e * p) := by
  cases e with
  | inl f => exact .forward a f
  | inr f => exact .backward a f

namespace Tree

variable (T : Tree r)

def Chooses (v : V) (e : Incoming v) := ∃ h : v ≠ r, T.parent v h = e

theorem unique (v : V) (ne : v ≠ r) : ∃! e, T.Chooses v e := by
  refine ⟨T.parent v ne, ⟨ne,rfl⟩, ?_⟩
  rintro e ⟨h,eq⟩
  exact eq.symm

def Parent (u v : V) := ∃ e : Twin u v, T.Chooses v ⟨u,e⟩

theorem level_step {u v : V} (h : T.Parent u v) : T.level u + 1 = T.level v := by
  obtain ⟨e,ne,eq⟩ := h
  have p := T.lower v ne
  rw [eq] at p
  exact p

theorem acyclic (v : V) : ¬Relation.TransGen T.Parent v v := by
  have strict {a b : V} (h : Relation.TransGen T.Parent a b) : T.level a < T.level b := by
    induction h with
    | single h => exact Nat.lt_of_succ_le (T.level_step h).le
    | tail _ h ih => exact lt_trans ih (Nat.lt_of_succ_le (T.level_step h).le)
  exact fun h ↦ (lt_irrefl _) (strict h)

theorem rooted (v : V) : Relation.ReflTransGen T.Parent r v := by
  induction v using (measure T.level).wf.induction with
  | h v ih =>
    by_cases ne : v = r
    · subst v
      exact .refl
    exact (ih (T.parent v ne).1 (Nat.lt_of_succ_le (T.lower v ne).le)).tail
      ⟨(T.parent v ne).2,ne,rfl⟩

def Selected (e : u ⟶ v) := T.Chooses v ⟨u,.inl e⟩ ∨ T.Chooses u ⟨v,.inr e⟩

theorem parallel (e f : u ⟶ v) (he : T.Selected e) (hf : T.Selected f) : e = f := by
  rcases he with ⟨h,a⟩ | ⟨h,a⟩ <;> rcases hf with ⟨k,b⟩ | ⟨k,b⟩
  · exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj (a.symm.trans b)).2)
  · have l := T.level_step (u := u) (v := v) ⟨_,h,a⟩
    have m := T.level_step (u := v) (v := u) ⟨_,k,b⟩
    omega
  · have l := T.level_step (u := v) (v := u) ⟨_,h,a⟩
    have m := T.level_step (u := u) (v := v) ⟨_,k,b⟩
    omega
  exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj (a.symm.trans b)).2)

variable (L : Labels V G)

noncomputable def product : ℕ → V → G
  | 0, _ => 1
  | n+1, v => if h : v = r then 1 else
    L.along (T.parent v h).2 * product n (T.parent v h).1

noncomputable def weight (v : V) := T.product L (T.level v) v

theorem unit : T.weight L r = 1 := by rw [weight,T.zero,product]

theorem follows (e : Incoming v) (h : T.Chooses v e) :
    T.weight L v = L.along e.2 * T.weight L e.1 := by
  obtain ⟨ne,rfl⟩ := h
  unfold weight
  rw [← T.lower v ne, product, dite_eq_right ne]

theorem route (v : V) : L.Route r v (T.weight L v) := by
  induction v using (measure T.level).wf.induction with
  | h v ih =>
    by_cases ne : v = r
    · subst v
      rw [T.unit]
      exact .nil
    rw [T.follows L (T.parent v ne) ⟨ne,rfl⟩]
    exact L.extend (T.parent v ne).2 (ih _ (Nat.lt_of_succ_le (T.lower v ne).le))

noncomputable def routes : L.Routes r := ⟨T.weight L,T.unit L,T.route L⟩

theorem coherent (e : u ⟶ v) (h : T.Selected e) :
    L.edge e * T.weight L u = T.weight L v := by
  rcases h with h | h
  · exact (T.follows L ⟨u,.inl e⟩ h).symm
  have back : T.weight L u = (L.edge e)⁻¹ * T.weight L v := T.follows L ⟨v,.inr e⟩ h
  rw [back, ← mul_assoc, mul_inv_cancel, one_mul]

def Common (b : X) := ∀ {i j : V} (e : i ⟶ j), ¬T.Selected e → (T.routes L).loop e • b = b

theorem loops (b : X) : (T.routes L).Fixed b ↔ T.Common L b :=
  (T.routes L).fundamental (fun e ↦ T.Selected e) (fun e h ↦ T.coherent L e h) b

noncomputable def assignment : {a : V → X // L.Solves a} ≃ {b : X // T.Common L b} :=
  (T.routes L).solutions.trans (Equiv.subtypeEquivRight (T.loops L))

theorem exists_iff : (∃ a : V → X, L.Solves a) ↔ ∃ b : X, T.Common L b := by
  rw [(T.routes L).solvable]
  exact exists_congr (T.loops L)

end Tree

noncomputable def soundings (h : Weak V) (root : V) (L : Labels V G) :
    {a : V → X // L.Solves a} ≃ {b : X // (spanning h root).Common L b} :=
  (spanning h root).assignment L

theorem weak_iff (h : Weak V) (root : V) (L : Labels V G) :
    (∃ a : V → X, L.Solves a) ↔ ∃ b : X, (spanning h root).Common L b :=
  (spanning h root).exists_iff L

end Musiclib.Transformational.KNet.Labels
