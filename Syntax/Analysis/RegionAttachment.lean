import Syntax.Analysis.ProlongationalRoles

namespace Musiclib.Syntax.Analysis.GTTM.RegionAttachment
open Musiclib.Core

abbrev Separates (t : Tree) (a k b : Attack) :=
  ∃ u ∈ spans t, a ∈ u.surface ∧ k ∈ u.surface ∧ b ∉ u.surface

def witnesses (t : Tree) (a k b : Attack) :=
  (spans t).filter fun u ↦ decide (a ∈ u.surface ∧ k ∈ u.surface ∧ b ∉ u.surface)

theorem witnesses_iff (t : Tree) (a k b : Attack) :
    witnesses t a k b ≠ [] ↔ Separates t a k b := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨u, by simpa only [witnesses, List.mem_filter, decide_eq_true_eq] using hu⟩
  rintro ⟨u, hu, ha, hk, hb⟩
  apply List.ne_nil_of_mem (a := u)
  simpa only [witnesses, List.mem_filter, decide_eq_true_eq] using And.intro hu ⟨ha, hk, hb⟩

private theorem inside {t u : Tree} (h : u ∈ spans t) {a : Attack}
    (ha : a ∈ u.surface) : a ∈ t.surface := by
  induction t with
  | event x => simp [spans] at h; subst u; exact ha
  | join s l r hl hr =>
    rw [spans, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ha
    · exact List.mem_append_left _ (hl h)
    · exact List.mem_append_right _ (hr h)

theorem exclusive {t : Tree} (nd : t.surface.Nodup) (a k b : Attack) :
    Separates t a k b → ¬ Separates t b k a := by
  induction t with
  | event x =>
    simp only [Separates, spans, List.mem_singleton, exists_eq_left]
    exact fun h j ↦ h.2.2 j.1
  | join s l r hl hr =>
    obtain ⟨nl, nr, apart⟩ := List.pairwise_append.mp nd
    rintro ⟨u, hu, ua, uk, ub⟩ ⟨v, hv, vb, vk, va⟩
    have ha := inside hu ua
    have hb := inside hv vb
    rw [spans, List.mem_cons, List.mem_append] at hu hv
    rcases hu with rfl | hu | hu
    · exact ub hb
    · rcases hv with rfl | hv | hv
      · exact va ha
      · exact hl nl ⟨u, hu, ua, uk, ub⟩ ⟨v, hv, vb, vk, va⟩
      · exact apart k (inside hu uk) k (inside hv vk) rfl
    · rcases hv with rfl | hv | hv
      · exact va ha
      · exact apart k (inside hv vk) k (inside hu uk) rfl
      · exact hr nr ⟨u, hu, ua, uk, ub⟩ ⟨v, hv, vb, vk, va⟩

def Follows (t p : Tree) (a k b : Attack) :=
  (Separates t a k b → a ≠ k ∧ Depends (branches p) a k) ∧
  (Separates t b k a → b ≠ k ∧ Depends (branches p) b k)

def check (t p : Tree) (a k b : Attack) : Bool :=
  decide ((witnesses t a k b ≠ [] → a ≠ k ∧ k ∈ Roles.reachable (branches p) a) ∧
    (witnesses t b k a ≠ [] → b ≠ k ∧ k ∈ Roles.reachable (branches p) b))

theorem check_iff (t p : Tree) (a k b : Attack) :
    check t p a k b = true ↔ Follows t p a k b := by
  simp only [check, decide_eq_true_eq, witnesses_iff, Roles.mem_reachable, Follows]

theorem one_side {t : Tree} (nd : t.surface.Nodup) {a k b : Attack}
    (h : Separates t a k b) (p : Tree) :
    Follows t p a k b ↔ a ≠ k ∧ Depends (branches p) a k := by
  exact ⟨fun e ↦ e.1 h, fun e ↦ ⟨fun _ ↦ e, fun h2 ↦ (exclusive nd a k b h h2).elim⟩⟩

def preferred (t : Tree) (a k b : Attack) (ps : List Tree) :=
  let good := ps.filter fun p ↦ check t p a k b
  if good.isEmpty then ps else good

theorem preferred_iff (t : Tree) (a k b : Attack) (ps : List Tree) (p : Tree) :
    p ∈ preferred t a k b ps ↔ p ∈ ps ∧ ((∃ q ∈ ps, Follows t q a k b) →
      Follows t p a k b) := by
  unfold preferred
  dsimp only
  split
  · rename_i h
    have none : ¬ ∃ q ∈ ps, Follows t q a k b := by
      rintro ⟨q, hq, ok⟩
      have mem : q ∈ ps.filter (fun r ↦ check t r a k b) :=
        List.mem_filter.mpr ⟨hq, (check_iff _ _ _ _ _).mpr ok⟩
      rw [List.isEmpty_iff.mp h] at mem
      cases mem
    simp [none]
  · rename_i h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr h)
    have ok : ∃ q ∈ ps, Follows t q a k b :=
      ⟨q, (List.mem_filter.mp hq).1, (check_iff _ _ _ _ _).mp (List.mem_filter.mp hq).2⟩
    simp [ok, check_iff]

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example

def dominantHead : Tree := .join .left firstSpan (.join .left (.event dominant) (.event closing))

theorem phrase_sides :
    Separates timeTree opening inversion closing ∧ Separates timeTree closing dominant opening ∧
    check timeTree prolongTree opening inversion closing = true ∧
    check timeTree firstRoot opening dominant closing = true ∧
    check timeTree prolongTree opening dominant closing = true ∧
    check timeTree dominantHead opening dominant closing = false ∧
    preferred timeTree opening dominant closing [dominantHead, firstRoot] = [firstRoot] := by
  decide +kernel

theorem repeated :
    let t : Tree := .join .right firstSpan (.join .left (.event inversion) (.event closing))
    Separates t opening inversion closing ∧ Separates t closing inversion opening ∧
      ¬ t.surface.Nodup := by decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.RegionAttachment
