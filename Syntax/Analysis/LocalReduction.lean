import Syntax.Analysis.CadentialRetention

namespace Musiclib.Syntax.Analysis.GTTM
open Musiclib.Core

namespace Retention

def Direct (edges : List Branch) (h : Attack) (p : Pair) : Prop :=
  (⟨h, p.last⟩ : Branch) ∈ edges ∧ (⟨p.last, p.first⟩ : Branch) ∈ edges

def checkDirect (edges : List Branch) (claims : List (Attack × Pair)) : Bool :=
  claims.all fun (h, p) ↦ edges.contains ⟨h, p.last⟩ && edges.contains ⟨p.last, p.first⟩

theorem checkDirect_iff (edges : List Branch) (claims : List (Attack × Pair)) :
    checkDirect edges claims = true ↔ ∀ c ∈ claims, Direct edges c.1 c.2 := by
  simp [checkDirect, List.all_eq_true, Direct]

theorem attach_iff (h : Attack) (s : HeadSide) (l r : Tree)
    (distinct : l.head ≠ r.head) (outside : h ≠ l.head)
    (fresh : (⟨h, r.head⟩ : Branch) ∉ branches l ++ branches r) :
    Direct (branches (.join .left (.event h) (.join s l r))) h (retain l r) ↔ s = .right := by
  cases s with
  | left =>
    refine iff_of_false (fun hc ↦ ?_) (by decide)
    have upper := hc.1
    simp only [branches, retain, MusicTree.head, List.nil_append, List.mem_cons] at upper
    rcases upper with eq | eq | rest
    · exact distinct (congrArg Branch.child eq).symm
    · exact outside (congrArg Branch.parent eq)
    · exact fresh rest
  | right => simp [Direct, branches, retain, MusicTree.head]

open Musiclib.Syntax.Analysis.GTTM.Example

theorem different_rules :
    let a := MusicTree.join .left (.event opening) cadence
    let b := MusicTree.join .right (.event opening) cadence
    let p := retain (.event dominant) (.event closing)
    Yamakawa.TSRWFR4 a ∧ Yamakawa.TSRWFR4 b ∧
      checkDirect (branches a) [(opening, p)] = true ∧
      checkDirect (branches b) [(opening, p)] = false := by
  decide +kernel

theorem unconstrained_pair (h : Attack) :
    let t := MusicTree.join .left (.event h) (.event h)
    checkDirect (branches t) [] = true ∧ ¬ Yamakawa.TSRWFR4 t := by
  dsimp only
  rw [Yamakawa.two_leaves]
  exact ⟨rfl, by decide⟩

end Retention

namespace Interaction

def UpperTwo (xs : List Branch) (level : Attack → ℕ) (e : Branch) : Prop :=
  ∀ b ∈ xs, ∀ c ∈ xs, level e.child < level b.child → level e.child < level c.child →
    level b.child = level c.child

def shortlist (t : Tree) (l r : Attack) (level : Attack → ℕ) : List Branch :=
  let xs := links t l r
  xs.filter fun e ↦ decide (∀ b ∈ xs, ∀ c ∈ xs,
    level b.child < level c.child → level b.child ≤ level e.child)

theorem upper_iff (xs : List Branch) (level : Attack → ℕ) (e : Branch) :
    UpperTwo xs level e ↔ ∀ b ∈ xs, ∀ c ∈ xs,
      level b.child < level c.child → level b.child ≤ level e.child := by
  constructor
  · intro h b hb c hc lt
    by_contra! gt
    exact lt.ne (h b hb c hc gt (gt.trans lt))
  · intro h b hb c hc h₁ h₂
    rcases lt_trichotomy (level b.child) (level c.child) with lt | eq | gt
    · exact (h₁.not_ge (h b hb c hc lt)).elim
    · exact eq
    · exact (h₂.not_ge (h c hc b hb gt)).elim

theorem shortlist_iff (t : Tree) (l r : Attack) (level : Attack → ℕ) (e : Branch) :
    e ∈ shortlist t l r level ↔ e.child ∈ t.surface ∧ l.tick < e.child.tick ∧
      e.child.tick < r.tick ∧ (e.parent = l ∨ e.parent = r) ∧ UpperTwo (links t l r) level e := by
  simp only [shortlist, List.mem_filter, decide_eq_true_eq, upper_iff, mem_links, and_assoc]

theorem relabel (t : Tree) (l r : Attack) (level f) (hf : StrictMono (f : ℕ → ℕ)) :
    shortlist t l r (f ∘ level) = shortlist t l r level := by
  simp only [shortlist, Function.comp_apply, hf.lt_iff_lt, hf.le_iff_le]

theorem maximal_survives (t : Tree) (l r : Attack) (level : Attack → ℕ) (e : Branch)
    (he : e ∈ maxima (links t l r) (fun b ↦ level b.child)) : e ∈ shortlist t l r level := by
  obtain ⟨mem, best⟩ := mem_maxima.mp he
  obtain ⟨hs, hl, hr, hp⟩ := (mem_links t l r e).mp mem
  exact (shortlist_iff t l r level e).mpr ⟨hs, hl, hr, hp,
    fun b hb _ _ gt _ ↦ (gt.not_ge (best b hb)).elim⟩

open Example

theorem tied_levels :
    let stop := { closing with tick := 5 }
    let other := MusicTree.join .right (.join .right (.event opening) (.event inversion)) cadence
    let edge : Branch := ⟨opening, dominant⟩
    links timeTree opening stop = links other opening stop ∧
      edge ∈ shortlist timeTree opening stop (importance timeTree) ∧
      edge ∉ shortlist other opening stop (importance other) ∧
      shortlist timeTree opening dominant (importance timeTree) = links timeTree opening dominant := by
  decide +kernel

end Interaction
end Musiclib.Syntax.Analysis.GTTM
