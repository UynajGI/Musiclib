import Math.Topos.CoordinationImage
import Math.Topos.Power
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

namespace Musiclib.Math.Topos.Diagram
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section

universe u

inductive Edition where
  | original
  | postscript

abbrev FormName := {s : String // s ≠ ""}

structure Graph (C : Type u) [SmallCategory C] (I : Type) where
  J : Type u
  [category : SmallCategory J]
  [finite : Finite J]
  label : J → I
  diagram : J ⥤ FormSpace C

attribute [instance] Graph.category Graph.finite

variable {C : Type u} [SmallCategory C] {I : Type} {v : Edition}

def single (i : I) (F : FormSpace C) : Graph C I where
  J := Discrete PUnit.{u+1}
  label _ := i
  diagram := (Functor.const (Discrete PUnit.{u+1})).obj F

def Graph.relabel {K : Type} (D : Graph C I) (f : I → K) : Graph C K where
  J := D.J
  label := f ∘ D.label
  diagram := D.diagram

inductive Body (v : Edition) (C : Type u) [SmallCategory C] (I : Type) where
  | simple (M : C)
  | syn (original : v = .original) (i : I) (F : FormSpace C)
  | power (i : I) (F : FormSpace C)
  | limit (D : Graph C I)
  | colimit (D : Graph C I)

def Body.graph : Body v C I → Graph C (Option I)
  | .simple M => single none (yoneda.obj M)
  | .syn _ i F | .power i F => single (some i) F
  | .limit D | .colimit D => D.relabel some

def Body.frame : Body v C I → FormSpace C
  | .simple M => yoneda.obj M
  | .syn _ _ F => F
  | .power _ F => internalPower F
  | .limit D => Limits.limit D.diagram
  | .colimit D => Limits.colimit D.diagram

def Body.vertexName (b : Body v C I) (name : I ↪ FormName) (j : b.graph.J) : String :=
  match b.graph.label j with
  | none => ""
  | some i => (name i).val

theorem Body.empty_iff (b : Body v C I) (name : I ↪ FormName) (j : b.graph.J) :
    b.vertexName name j = "" ↔ ∃ M, b = .simple M := by
  cases b with
  | simple M => exact ⟨fun _ ↦ ⟨M, rfl⟩, fun _ ↦ rfl⟩
  | syn h i F => exact ⟨fun e ↦ ((name i).property e).elim, by rintro ⟨_, h⟩; cases h⟩
  | power i F => exact ⟨fun e ↦ ((name i).property e).elim, by rintro ⟨_, h⟩; cases h⟩
  | limit D =>
    exact ⟨fun e ↦ ((name (D.label j)).property e).elim, by rintro ⟨_, h⟩; cases h⟩
  | colimit D =>
    exact ⟨fun e ↦ ((name (D.label j)).property e).elim, by rintro ⟨_, h⟩; cases h⟩

structure Entry (v : Edition) (C : Type u) [SmallCategory C] (I : Type) where
  body : Body v C I
  space : FormSpace C
  identifier : Identifier space body.frame

theorem identifier_iff (b : Body v C I) (F : FormSpace C) (η : F ⟶ b.frame) :
    (∃ e : Identifier F b.frame, e.embed = η) ↔ Mono η := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.mono
  · intro h
    exact ⟨⟨η, (Identifier.mono_iff η).mp h⟩, rfl⟩

def full (b : Body v C I) : Entry v C I :=
  ⟨b, b.frame, 𝟙 _, fun _ _ _ h ↦ h⟩

def limitPresentation (n : FormName) (D : Graph C I) {F : FormSpace C}
    (e : Identifier F (limit D.diagram)) : Presentation F (limit D.diagram) D.diagram where
  formName := n.val
  identifier := e
  leg := limit.π D.diagram
  compatible {_j k} f A x :=
    congrArg (fun m : limit D.diagram ⟶ D.diagram.obj k ↦ m.app (op A) x) (limit.w D.diagram f)

def singleIso (i : I) (F : FormSpace C) : limit (single i F).diagram ≅ F :=
  (limit.isLimit (single i F).diagram).conePointUniqueUpToIso
    (isLimitConstCone (Discrete PUnit.{u+1}) F)

def asSingle (i : I) {F G : FormSpace C} (e : Identifier F G) :
    Identifier F (limit (single i G).diagram) where
  embed := e.embed ≫ (singleIso i G).inv
  faithful := by
    let _ := e.mono
    exact (Identifier.mono_iff _).mp inferInstance

theorem asSingle_recovers (i : I) {F G : FormSpace C} (e : Identifier F G) :
    (asSingle i e).embed ≫ (singleIso i G).hom = e.embed := by
  simp [asSingle]

def rename (i : I) (F : FormSpace C) : Entry .postscript C I :=
  ⟨.limit (single i F), F, asSingle i ⟨𝟙 F, fun _ _ _ h ↦ h⟩⟩

theorem rename_coordinate (i : I) (F : FormSpace C) (A : C) (d : Denotator F A) :
    (singleIso i F).hom.app (op A)
      ((rename i F).identifier.embed.app (op A) d.coordinate) = d.coordinate :=
  congrArg (fun m : F ⟶ F ↦ m.app (op A) d.coordinate)
    (asSingle_recovers i (show Identifier F F from ⟨𝟙 F, fun _ _ _ h ↦ h⟩))

theorem rename_iff {F G : FormSpace C} (e : Identifier F G) :
    (∀ A : C, ∀ y : Coordinate G A, ∃! x : Coordinate F A, e.embed.app (op A) x = y) ↔
      ∀ A : C, Function.Surjective (fun x : Coordinate F A ↦ e.embed.app (op A) x) := by
  exact ⟨fun h A y ↦ (e.lift_iff y).mp (h A y), fun h A y ↦ (e.lift_iff y).mpr (h A y)⟩

def Acyclic (r : I → I → Prop) : Prop := ∀ i, ¬ Relation.TransGen r i i

structure Schedule (r : I → I → Prop) where
  rank : I → ℕ
  distinct : Function.Injective rank
  earlier : ∀ {i j}, r i j → rank i < rank j

variable {r : I → I → Prop}

theorem Schedule.acyclic (s : Schedule r) : Acyclic r := by
  have path : ∀ {i j}, Relation.TransGen r i j → s.rank i < s.rank j := by
    intro i j h
    induction h with
    | single e => exact s.earlier e
    | tail _ e ih => exact lt_trans ih (s.earlier e)
  exact fun i h ↦ (lt_irrefl (s.rank i)) (path h)

theorem schedule_iff [Finite I] : Nonempty (Schedule r) ↔ Acyclic r := by
  classical
  let _ := Fintype.ofFinite I
  refine ⟨fun ⟨s⟩ ↦ s.acyclic, fun h ↦ ?_⟩
  let pred (i : I) := Finset.univ.filter (fun j ↦ Relation.TransGen r j i)
  have mem (i j : I) : j ∈ pred i ↔ Relation.TransGen r j i := by simp [pred]
  have fewer {i j : I} (e : r i j) : (pred i).card < (pred j).card := by
    apply Finset.card_lt_card
    refine ⟨fun k hk ↦ (mem j k).mpr (.tail ((mem i k).mp hk) e), ?_⟩
    intro sub
    exact h i ((mem i i).mp (sub ((mem j i).mpr (.single e))))
  let code := Fintype.equivFin I
  let rank (i : I) := (pred i).card * Fintype.card I + (code i).val
  have before {i j : I} (lt : (pred i).card < (pred j).card) : rank i < rank j := by
    have hmul := Nat.mul_le_mul_right (Fintype.card I)
      (show (pred i).card + 1 ≤ (pred j).card from lt)
    rw [Nat.succ_mul] at hmul
    have bound := (code i).isLt
    dsimp [rank]
    omega
  refine ⟨⟨rank, ?_, fun e ↦ before (fewer e)⟩⟩
  intro i j eq
  rcases lt_trichotomy (pred i).card (pred j).card with lt | same | gt
  · exact ((before lt).ne eq).elim
  · apply code.injective
    apply Fin.ext
    dsimp [rank] at eq
    rw [same] at eq
    exact Nat.add_left_cancel eq
  · exact ((before gt).ne eq.symm).elim

def Matches (b : Body v C I) (P : I → FormSpace C → Prop) : Prop :=
  ∀ (j : b.graph.J) (i : I), b.graph.label j = some i → P i (b.graph.diagram.obj j)

structure Program (v : Edition) (C : Type u) [SmallCategory C] (I : Type) where
  name : I ↪ FormName
  needs : I → I → Prop
  allowed : I → Entry v C I → Prop
  build : ∀ i, (∀ j, needs j i → {x // allowed j x}) → {x // allowed i x}
  checked : ∀ i input, Matches (build i input).val.body
    (fun j F ↦ ∃ e : needs j i, F = (input j e).val.space)

namespace Program
variable (p : Program v C I)

abbrev Value (i : I) := {x // p.allowed i x}

def Solution (x : ∀ i, p.Value i) : Prop :=
  ∀ i, x i = p.build i (fun j _ ↦ x j)

def evaluate (s : Schedule p.needs) : ∀ i, p.Value i :=
  (measure s.rank).wf.fix (C := p.Value) fun i previous ↦
    p.build i (fun j h ↦ previous j (s.earlier h))

theorem evaluate_solves (s : Schedule p.needs) : p.Solution (p.evaluate s) := by
  intro i
  unfold evaluate
  rw [WellFounded.fix_eq]

theorem unique (s : Schedule p.needs) {x y : ∀ i, p.Value i}
    (hx : p.Solution x) (hy : p.Solution y) : x = y := by
  funext i
  induction i using (measure s.rank).wf.induction with
  | h i ih =>
    rw [hx i, hy i]
    apply congrArg (p.build i)
    funext j e
    exact ih j (s.earlier e)

theorem existsUnique [Finite I] (h : Acyclic p.needs) : ∃! x, p.Solution x := by
  obtain ⟨s⟩ := schedule_iff.mpr h
  exact ⟨p.evaluate s, p.evaluate_solves s, fun _ hx ↦ p.unique s hx (p.evaluate_solves s)⟩

theorem independent (s t : Schedule p.needs) : p.evaluate s = p.evaluate t :=
  p.unique s (p.evaluate_solves s) (p.evaluate_solves t)

theorem resolves (s : Schedule p.needs) (i : I) :
    Matches (p.evaluate s i).val.body
      (fun j F ↦ p.needs j i ∧ F = (p.evaluate s j).val.space) := by
  rw [p.evaluate_solves s i]
  intro k j h
  obtain ⟨e, he⟩ := p.checked i (fun l _ ↦ p.evaluate s l) k j h
  exact ⟨e, he⟩

end Program

def Body.revise : Body .original C I → Body .postscript C I
  | .simple M => .simple M
  | .syn _ i F => .limit (single i F)
  | .power i F => .power i F
  | .limit D => .limit D
  | .colimit D => .colimit D

def Body.frameIso (b : Body .original C I) : b.revise.frame ≅ b.frame := by
  cases b with
  | syn _ i F => exact singleIso i F
  | _ => exact Iso.refl _

theorem Body.references (b : Body .original C I) (P : I → FormSpace C → Prop) :
    Matches b.revise P ↔ Matches b P := by
  cases b <;> rfl

def Entry.revise (e : Entry .original C I) : Entry .postscript C I where
  body := e.body.revise
  space := e.space
  identifier := ⟨e.identifier.embed ≫ e.body.frameIso.inv, by
    let _ := e.identifier.mono
    exact (Identifier.mono_iff _).mp inferInstance⟩

theorem Entry.recover (e : Entry .original C I) :
    e.revise.identifier.embed ≫ e.body.frameIso.hom = e.identifier.embed := by
  simp [Entry.revise]

theorem Entry.image_iff (e : Entry .original C I) (A : C) (y : Coordinate e.body.frame A) :
    (∃ x : Coordinate e.space A, e.revise.identifier.embed.app (op A) x =
      e.body.frameIso.inv.app (op A) y) ↔ ∃ x, e.identifier.embed.app (op A) x = y := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← e.recover]
    change e.body.frameIso.hom.app (op A) (e.revise.identifier.embed.app (op A) x) = y
    rw [hx]
    exact congrArg (fun g : e.body.frame ⟶ e.body.frame ↦ g.app (op A) y)
      e.body.frameIso.inv_hom_id
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

theorem Program.revise_resolves (p : Program .original C I) (s : Schedule p.needs) (i : I) :
    Matches (p.evaluate s i).val.revise.body
      (fun j F ↦ p.needs j i ∧ F = (p.evaluate s j).val.revise.space) :=
  ((p.evaluate s i).val.body.references _).mpr (p.resolves s i)

namespace PitchExample
open Musiclib.Core ModuleAddress

def pitch : Address.{0} where
  scalar := PitchClass12
  space := PitchClass12

def titles : Option Bool → FormName
  | none => ⟨"PitchClass", by decide⟩
  | some false => ⟨"Chroma", by decide⟩
  | some true => ⟨"PitchClassCollection", by decide⟩

def source : Option Bool → Option Bool → Prop
  | none, some _ => True
  | _, _ => False

def catalogue : Program .original Address.{0} (Option Bool) where
  name := ⟨titles, by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> decide⟩
  needs := source
  allowed _ _ := True
  build
    | none, _ => ⟨full (.simple pitch), trivial⟩
    | some false, x => ⟨full (.syn rfl none (x none trivial).val.space), trivial⟩
    | some true, x => ⟨full (.power none (x none trivial).val.space), trivial⟩
  checked := by
    rintro (_ | (_ | _)) x j i h
    · change (none : Option (Option Bool)) = some i at h
      cases h
    all_goals
      change some (none : Option Bool) = some i at h
      cases h
      exact ⟨trivial, rfl⟩

def order (b : Bool) : Schedule catalogue.needs where
  rank
    | none => 0
    | some i => if i = b then 1 else 2
  distinct := by cases b <;> rintro (_ | (_ | _)) (_ | (_ | _)) <;> decide
  earlier := by
    rintro (_ | i) (_ | j) h
    · exact False.elim h
    · change 0 < if j = b then 1 else 2
      split <;> decide
    · exact False.elim h
    · exact False.elim h

theorem swapped : (order false).rank (some false) < (order false).rank (some true) ∧
    (order true).rank (some true) < (order true).rank (some false) ∧
    catalogue.evaluate (order false) = catalogue.evaluate (order true) :=
  ⟨by decide, by decide, catalogue.independent _ _⟩

theorem spaces (s : Schedule catalogue.needs) :
    (catalogue.evaluate s (some false)).val.space = yoneda.obj pitch ∧
    (catalogue.evaluate s (some true)).val.space = internalPower (yoneda.obj pitch) := by
  have root : (catalogue.evaluate s none).val.space = yoneda.obj pitch := by
    rw [catalogue.evaluate_solves s none]
    rfl
  constructor
  · rw [catalogue.evaluate_solves s (some false)]
    exact root
  · rw [catalogue.evaluate_solves s (some true)]
    exact congrArg internalPower root

theorem self_reference : ¬ Nonempty (Schedule (fun i j : Unit ↦ i = j)) := by
  rintro ⟨s⟩
  exact s.acyclic () (.single rfl)

open Presentation.SingleLeg

theorem missing_coordinate :
    ¬ ∃ x : Coordinate (constantSpace 2) (Discrete.mk ()),
      model.identifier.embed.app (op (Discrete.mk ())) x = (2 : Fin 3) := by
  change ¬ ∃ x : Fin 2, x.castSucc = (2 : Fin 3)
  decide

end PitchExample
end
end Musiclib.Math.Topos.Diagram
