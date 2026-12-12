import Mathlib.Data.List.Basic

namespace Musiclib.Syntax.Phrase.Coverage

structure Origin where
  source : String
  line : ℕ
  column : ℕ
  deriving DecidableEq

inductive Tree where
  | segment (role : Option String) (first : Origin) (rest : List Origin)
  | join (left right : Tree)

def Tree.surface : Tree → List Origin
  | .segment _ x xs => x :: xs
  | .join a b => a.surface ++ b.surface

def Tree.index : Tree → List (Option String × Origin)
  | .segment role x xs => (x :: xs).map (fun y ↦ (role,y))
  | .join a b => a.index ++ b.index

theorem Tree.forget (t : Tree) : t.index.map Prod.snd = t.surface := by
  induction t with
  | segment => simp [index, surface, Function.comp_def]
  | join a b ha hb => simp [index, surface, ha, hb]

theorem Tree.locate {t : Tree} {score : List Origin} (h : t.surface = score) (e : Origin) :
    e ∈ score ↔ ∃ role, (role,e) ∈ t.index := by
  rw [← h, ← t.forget, List.mem_map]
  constructor
  · rintro ⟨⟨role,x⟩, hx, rfl⟩
    exact ⟨role,hx⟩
  · rintro ⟨role,hx⟩
    exact ⟨(role,e),hx,rfl⟩

theorem Tree.same_origins {t u : Tree} (h : t.surface = u.surface) :
    t.index.map Prod.snd = u.index.map Prod.snd := by rw [t.forget, u.forget, h]

def firstBar : Origin := ⟨"n01op18-1_01.notes.tsv",2,0⟩

theorem omitted :
    let a : Tree := .segment (some "theme") firstBar []
    let b : Tree := .segment none firstBar []
    a.surface = b.surface ∧ a.index ≠ b.index ∧ (Tree.join a b).surface ≠ a.surface := by
  decide +kernel

end Musiclib.Syntax.Phrase.Coverage
