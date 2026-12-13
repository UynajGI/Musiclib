import Math.NeoRiemannian.Duality
import Math.NeoRiemannian.Tonnetz

namespace Musiclib.Math.NeoRiemannian.Triad
open Musiclib.Core Musiclib.Math.SetTheory Tonnetz
open scoped Pointwise

variable {H J : Subgroup (Equiv.Perm Triad)}

theorem full_vocabulary (h : SimplyTransitive H) (s : Set Triad) (hs : s.Nonempty) :
    (∀ p : H, ∀ c ∈ s, p.val c ∈ s) ↔ s = Set.univ := by
  obtain ⟨a, ha⟩ := hs
  constructor
  · intro closed
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨p, rfl, _⟩ := h a b
    exact closed p a ha
  rintro rfl _ _ _
  exact Set.mem_univ _

theorem transitive_iff (h : SimplyTransitive H) (sub : J ≤ H) :
    (∀ a b : Triad, ∃ p : J, p.val a = b) ↔ J = H := by
  constructor
  · intro reach
    apply le_antisymm sub
    intro p hp
    obtain ⟨q,hq⟩ := reach (.major 0) (p (.major 0))
    have eq : (⟨p,hp⟩ : H) = ⟨q.val,sub q.property⟩ :=
      (h (.major 0) (p (.major 0))).unique rfl hq
    have he : p = q.val := congrArg (fun x : H ↦ x.val) eq
    rw [he]
    exact q.property
  rintro rfl a b
  exact (h a b).exists

def exchange (d : PitchClass12) := contextualPerm (.sr (5 - d))

def axis (d : PitchClass12) : Triad → PitchClass12
  | .major r => r + r + 7 + d
  | .minor r => r + r + 7 - d

theorem exchange_voices : ∀ d r : PitchClass12,
    exchange d (.major r) = .minor (r + d) ∧ exchange d (.minor r) = .major (r - d) := by
  decide +kernel

theorem exchange_axis : ∀ (d : PitchClass12) (c : Triad),
    exchange d c = tiPerm (I (axis d c)) c := by decide +kernel

theorem exchange_plr : exchange 0 = P ∧ exchange 4 = L ∧ exchange (-3) = R := by
  refine ⟨?_,?_,?_⟩ <;> ext c <;> revert c <;> decide +kernel

theorem exchange_member (d : PitchClass12) : exchange d ∈ PLR := by
  rw [plr_eq_range]
  exact ⟨.sr (5 - d), rfl⟩

theorem augmented_stabilizer :
    let s : PcSet := {0,4,8}
    T 4 • s = s ∧ T 4 ≠ 1 ∧ ¬∃! g : TI, g • s = s := by
  dsimp only
  have fixed : T 4 • ({0,4,8} : PcSet) = {0,4,8} := by decide +kernel
  have ne : T 4 ≠ 1 := by decide
  refine ⟨fixed,ne,fun unique ↦ ne (unique.unique fixed (one_smul TI _))⟩

def PreservesCommon (p : Equiv.Perm Triad) :=
  ∀ c d : Triad, (commonEdge (p c) (p d)).card = (commonEdge c d).card

theorem global_common (g : TI) : PreservesCommon (tiPerm g) := by
  intro c d
  unfold commonEdge
  rw [pitches_tiPerm, pitches_tiPerm, ← Finset.smul_finset_inter, Finset.card_smul_finset]

private theorem two_pairs : ∀ g : TI,
    (commonEdge (contextualPerm g (.major 0)) (contextualPerm g (.minor 0))).card = 2 →
    (commonEdge (contextualPerm g (.major 0)) (contextualPerm g (.minor 3))).card = 0 →
    g = 1 ∨ g = T 6 := by decide +kernel

theorem contextual_common (g : TI) :
    PreservesCommon (contextualPerm g) ↔ g = 1 ∨ g = T 6 := by
  constructor
  · intro h
    exact two_pairs g ((h (.major 0) (.minor 0)).trans (by decide +kernel))
      ((h (.major 0) (.minor 3)).trans (by decide +kernel))
  rintro (rfl | rfl)
  · rw [map_one]
    exact fun _ _ ↦ rfl
  have eq : contextualPerm (T 6) = tiPerm (T 6) := by ext c; revert c; decide +kernel
  rw [eq]
  exact global_common _

theorem plr_common (p : Equiv.Perm Triad) (h : p ∈ PLR) :
    PreservesCommon p ↔ p = 1 ∨ p = tiPerm (T 6) := by
  constructor
  · rw [plr_eq_range] at h
    obtain ⟨g,rfl⟩ := h
    intro hp
    rcases (contextual_common g).mp hp with rfl | rfl
    · exact .inl (map_one _)
    right
    ext c
    revert c
    decide +kernel
  rintro (rfl | rfl)
  · exact fun _ _ ↦ rfl
  exact global_common _

theorem common_loss :
    (commonEdge (.major 0) (.minor 1)).card = 1 ∧
    (commonEdge (P (.major 0)) (P (.minor 1))).card = 0 ∧
    (commonEdge (.major 0) (.minor 0)).card = 2 ∧
    (commonEdge (L (.major 0)) (L (.minor 0))).card = 0 ∧
    (commonEdge (R (.major 0)) (R (.minor 0))).card = 0 := by decide +kernel

theorem reflection_twice (a x : PitchClass12) : I a • (I a • x) = x := by simp

theorem reflections (a b x : PitchClass12) : I b • (I a • x) = T (b - a) • x := by
  rw [I_smul, I_smul, T_smul]
  abel

end Musiclib.Math.NeoRiemannian.Triad
