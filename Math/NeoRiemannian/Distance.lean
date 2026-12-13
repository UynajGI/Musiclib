import Math.NeoRiemannian.Lattice
import Math.NeoRiemannian.Duality
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Musiclib.Math.NeoRiemannian.Tonnetz
open Triad Musiclib.Math.SetTheory

def graph : SimpleGraph Triad where
  Adj c d := (commonEdge c d).card = 2
  symm := ⟨by intro c d h; simpa only [commonEdge, Finset.inter_comm] using h⟩
  loopless := ⟨by decide +kernel⟩

def move : Flip → Equiv.Perm Triad
  | .P => P
  | .L => L
  | .R => R

theorem adjacent (c d : Triad) : graph.Adj c d ↔ ∃ f, move f c = d := by
  rw [show graph.Adj c d ↔ d = P c ∨ d = L c ∨ d = R c from edge_neighbors c d]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.P,rfl⟩
    · exact ⟨.L,rfl⟩
    exact ⟨.R,rfl⟩
  rintro ⟨f,rfl⟩
  cases f <;> simp [move]

theorem step (c : Triad) (f : Flip) : graph.Adj c (move f c) :=
  (adjacent ..).mpr ⟨f,rfl⟩

private def reachablePerms : Subgroup (Equiv.Perm Triad) where
  carrier := {p | ∀ c, graph.Reachable c (p c)}
  one_mem' := fun _ ↦ .rfl
  mul_mem' {p q} hp hq c := (hq c).trans (hp (q c))
  inv_mem' {p} hp c := by
    change graph.Reachable c (p.symm c)
    simpa using (hp (p.symm c)).symm

theorem reachable (c d : Triad) : graph.Reachable c d := by
  have sub : PLR ≤ reachablePerms := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl | rfl | h)
    · exact fun a ↦ ⟨(step a .P).toWalk⟩
    · exact fun a ↦ ⟨(step a .L).toWalk⟩
    obtain rfl := Set.mem_singleton_iff.mp h
    exact fun a ↦ ⟨(step a .R).toWalk⟩
  obtain ⟨p,rfl,_⟩ := plr_simplyTransitive c d
  exact sub p.property c

def perform (c : Triad) : List Flip → Triad
  | [] => c
  | f :: fs => perform (move f c) fs

def walk (c : Triad) : (fs : List Flip) → graph.Walk c (perform c fs)
  | [] => .nil
  | f :: fs => .cons (step c f) (walk (move f c) fs)

theorem length_walk (c : Triad) (fs : List Flip) : (walk c fs).length = fs.length := by
  induction fs generalizing c with
  | nil => rfl
  | cons f fs ih => simp only [walk, SimpleGraph.Walk.length_cons, ih, List.length_cons]

theorem word_of_walk {c d : Triad} (p : graph.Walk c d) :
    ∃ fs, perform c fs = d ∧ fs.length = p.length := by
  induction p with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons a b d e p ih =>
    obtain ⟨f,hf⟩ := (adjacent a b).mp e
    obtain ⟨fs,he,hl⟩ := ih
    exact ⟨f :: fs,by rw [perform,hf,he],congrArg Nat.succ hl⟩

theorem length_iff (c d : Triad) (n : ℕ) :
    (∃ fs, perform c fs = d ∧ fs.length = n) ↔ ∃ p : graph.Walk c d, p.length = n := by
  constructor
  · rintro ⟨fs,rfl,rfl⟩
    exact ⟨walk c fs,length_walk c fs⟩
  rintro ⟨p,rfl⟩
  exact word_of_walk p

theorem shortest (c d : Triad) :
    IsLeast {n : ℕ | ∃ fs, perform c fs = d ∧ fs.length = n} (graph.dist c d) := by
  refine ⟨(length_iff ..).mpr (reachable c d).exists_walk_length_eq_dist, ?_⟩
  intro n hn
  obtain ⟨p,rfl⟩ := (length_iff c d n).mp hn
  exact SimpleGraph.dist_le p

theorem shortest_path (c : Triad) (fs : List Flip)
    (h : ∀ gs, perform c gs = perform c fs → fs.length ≤ gs.length) : (walk c fs).IsPath := by
  apply SimpleGraph.Walk.isPath_of_length_eq_dist
  rw [length_walk]
  have best := shortest c (perform c fs)
  obtain ⟨gs,hg,hl⟩ := best.1
  exact le_antisymm ((h gs hg).trans hl.le) (best.2 ⟨fs,rfl,rfl⟩)

theorem two_steps : perform (.major 0) [.L,.P] = .major 4 ∧
    graph.dist (.major 0) (.major 4) = 2 := by
  have e : perform (.major 0) [.L,.P] = .major 4 := by decide +kernel
  have far := (reachable (.major 0) (.major 4)).one_lt_dist_of_ne_of_not_adj (by decide)
    (show (commonEdge (.major 0) (.major 4)).card ≠ 2 by decide +kernel)
  exact ⟨e,le_antisymm ((shortest _ _).2 ⟨[.L,.P],e,rfl⟩) far⟩

end Musiclib.Math.NeoRiemannian.Tonnetz
