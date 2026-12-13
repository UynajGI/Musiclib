import Core.Pitch

namespace Musiclib.Syntax.Chant
open Musiclib.Core

inductive Final where
  | D | E | F | G
  deriving DecidableEq

def letter : Final → Letter
  | .D => .D | .E => .E | .F => .F | .G => .G

theorem final_injective : Function.Injective letter := by
  intro a b
  cases a <;> cases b <;> decide

inductive Form where
  | authentic | plagal
  deriving DecidableEq

structure Edition where
  descend : ℕ
  ascend : ℕ
  tenor : Final → Form → ℤ
  soft : Bool

structure Reading where
  body : List SpelledPitch
  ending : SpelledPitch
  reciting : Option ℤ

def spelling (v : Edition) (p : SpelledPitch) :=
  p.alter = 0 ∨ (v.soft = true ∧ p.letter = .B ∧ p.alter = -1)

def common (v : Edition) (x : Reading) (f : Final) :=
  x.ending.letter = letter f ∧ x.ending.alter = 0 ∧ ∀ p ∈ x.body, spelling v p

def bounds (v : Edition) : Form → ℤ × ℤ
  | .authentic => (-(v.descend : ℤ),7)
  | .plagal => (-3,4 + (v.ascend : ℤ))

def fits (v : Edition) (x : Reading) (f : Final) (k : Form) :=
  common v x f ∧ (x.reciting = none ∨ x.reciting = some (v.tenor f k)) ∧
    ∀ p ∈ x.body, (bounds v k).1 ≤ p.diatonic - x.ending.diatonic ∧
      p.diatonic - x.ending.diatonic ≤ (bounds v k).2

theorem same_final {v : Edition} {x : Reading} {f g : Final} {k l : Form}
    (h : fits v x f k) (j : fits v x g l) : f = g :=
  final_injective (h.1.1.symm.trans j.1.1)

theorem both (v : Edition) (x : Reading) (f : Final) :
    fits v x f .authentic ∧ fits v x f .plagal ↔
    common v x f ∧ (x.reciting = none ∨
      x.reciting = some (v.tenor f .authentic) ∧ v.tenor f .authentic = v.tenor f .plagal) ∧
    ∀ p ∈ x.body, max (-(v.descend : ℤ)) (-3) ≤ p.diatonic - x.ending.diatonic ∧
      p.diatonic - x.ending.diatonic ≤ min 7 (4 + (v.ascend : ℤ)) := by
  constructor
  · rintro ⟨⟨hc,ha,ra⟩,_,hp,rp⟩
    refine ⟨hc,?_,?_⟩
    · rcases ha with h | h
      · exact Or.inl h
      rcases hp with g | g
      · exact Or.inl g
      exact Or.inr ⟨h,Option.some.inj (h.symm.trans g)⟩
    intro p h
    exact ⟨max_le (ra p h).1 (rp p h).1, le_min (ra p h).2 (rp p h).2⟩
  rintro ⟨hc,ht,hr⟩
  refine ⟨⟨hc,?_,?_⟩,hc,?_,?_⟩
  · exact ht.imp_right And.left
  · intro p hp
    exact ⟨(max_le_iff.mp (hr p hp).1).1,(le_min_iff.mp (hr p hp).2).1⟩
  · exact ht.imp_right (fun h ↦ h.1.trans (congrArg some h.2))
  intro p hp
  exact ⟨(max_le_iff.mp (hr p hp).1).2,(le_min_iff.mp (hr p hp).2).2⟩

def basic (soft : Bool) : Edition := ⟨0,0,fun _ k ↦ if k = .authentic then 4 else 2,soft⟩

theorem basic_iff (soft : Bool) (x : Reading) (f : Final) :
    fits (basic soft) x f .authentic ∧ fits (basic soft) x f .plagal ↔
    common (basic soft) x f ∧ x.reciting = none ∧
    ∀ p ∈ x.body, 0 ≤ p.diatonic - x.ending.diatonic ∧ p.diatonic - x.ending.diatonic ≤ 4 := by
  rw [both]
  norm_num [basic]

def melody : Reading := ⟨[⟨.A,0,4⟩,⟨.B,-1,4⟩,⟨.G,0,4⟩],⟨.F,0,4⟩,none⟩

theorem overlap : fits (basic true) melody .F .authentic ∧ fits (basic true) melody .F .plagal ∧
    ¬ fits (basic false) melody .F .authentic ∧
    ¬ fits (basic true) {melody with reciting := some 4} .F .plagal ∧
    fits (basic true) {melody with reciting := some 4} .F .authentic := by
  simp only [fits,common,spelling,bounds,basic,melody,List.forall_mem_cons,List.forall_mem_nil]
  decide +kernel

def lower : Reading := ⟨[⟨.C,0,4⟩,⟨.E,0,4⟩],⟨.D,0,4⟩,none⟩

theorem extension : ¬ fits (basic true) lower .D .authentic ∧
    fits {basic true with descend := 1} lower .D .authentic ∧
    fits (basic true) lower .D .plagal := by
  simp only [fits,common,spelling,bounds,basic,lower,List.forall_mem_cons,List.forall_mem_nil]
  decide +kernel

end Musiclib.Syntax.Chant
