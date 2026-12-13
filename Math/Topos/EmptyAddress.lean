import Math.Topos.ModuleAddress
import Mathlib.CategoryTheory.WithTerminal.Basic

/-! Mazzola (2002), §E.3, p. 1091. `Indexed` retains one empty address per ring;
`Extended` compares the construction adjoining a single initial object. -/
namespace Musiclib.Math.Topos.ModuleAddress.EmptyAddress
open CategoryTheory Opposite

universe u v

namespace Indexed

structure Base where
  carrier : Type u
  [ring : Ring carrier]

attribute [instance] Base.ring

inductive Mod where
  | empty (R : Base.{u})
  | usual (A : Address.{u})

def Mod.base : Mod.{u} → Base.{u}
  | .empty R => R
  | .usual A => { carrier := A.scalar, ring := A.ring }

def Mod.points : Mod.{u} → Type u
  | .empty _ => PEmpty
  | .usual A => A.space

def Arrow : Mod.{u} → Mod.{u} → Type (u + 1)
  | .empty R, Y => ULift.{u+1} (R.carrier →+* Y.base.carrier)
  | .usual _, .empty _ => PEmpty
  | .usual A, .usual B => A ⟶ B

def scalar : {X Y : Mod.{u}} → Arrow X Y → (X.base.carrier →+* Y.base.carrier)
  | .empty _, _, f => f.down
  | .usual _, .empty _, f => nomatch f
  | .usual A, .usual B, f => (show A ⟶ B from f).down.scalars

def act : {X Y : Mod.{u}} → Arrow X Y → X.points → Y.points
  | .empty _, _, _, x => nomatch x
  | .usual _, .empty _, f, _ => nomatch f
  | .usual A, .usual B, f, x => (show A ⟶ B from f).down.atPoint x

def ident : (X : Mod.{u}) → Arrow X X
  | .empty R => ⟨RingHom.id R.carrier⟩
  | .usual A => 𝟙 A

def compose : {X Y Z : Mod.{u}} → Arrow X Y → Arrow Y Z → Arrow X Z
  | .empty _, _, _, f, g => ⟨(scalar g).comp f.down⟩
  | .usual _, .empty _, _, f, _ => nomatch f
  | .usual _, .usual _, .empty _, _, g => nomatch g
  | .usual A, .usual B, .usual C, f, g => (show A ⟶ B from f) ≫ (show B ⟶ C from g)

variable {X Y Z : Mod.{u}}

theorem scalar_id (A : Mod.{u}) : scalar (ident A) = RingHom.id A.base.carrier := by
  cases A <;> rfl

theorem scalar_comp (f : Arrow X Y) (g : Arrow Y Z) :
    scalar (compose f g) = (scalar g).comp (scalar f) := by
  cases X with
  | empty => rfl
  | usual =>
    cases Y with
    | empty => cases f
    | usual => cases Z with
      | empty => cases g
      | usual => rfl

instance : SmallCategory Mod.{u} where
  Hom := Arrow
  id := ident
  comp := compose
  id_comp {A B} f := by
    cases A with
    | empty => rfl
    | usual X => cases B with
      | empty => cases f
      | usual Y => exact Category.id_comp (show X ⟶ Y from f)
  comp_id {A B} f := by
    cases A with
    | empty =>
      change ULift.up ((scalar (ident B)).comp f.down) = f
      rw [scalar_id]
      rfl
    | usual X => cases B with
      | empty => cases f
      | usual Y => exact Category.comp_id (show X ⟶ Y from f)
  assoc {A B C D} f g h := by
    cases A with
    | empty =>
      change ULift.up ((scalar h).comp ((scalar g).comp f.down)) =
        ULift.up ((scalar (compose g h)).comp f.down)
      rw [scalar_comp]
      rfl
    | usual X => cases B with
      | empty => cases f
      | usual Y => cases C with
        | empty => cases g
        | usual Z => cases D with
          | empty => cases h
          | usual W =>
            exact Category.assoc (show X ⟶ Y from f) (show Y ⟶ Z from g) (show Z ⟶ W from h)

def fromEmpty (R : Base.{u}) (Y : Mod.{u}) :
    (Mod.empty R ⟶ Y) ≃ (R.carrier →+* Y.base.carrier) := Equiv.ulift

theorem fromEmpty_comp (R : Base.{u}) (f : Mod.empty R ⟶ Y) (g : Y ⟶ Z) :
    fromEmpty R Z (f ≫ g) = (scalar g).comp (fromEmpty R Y f) := rfl

theorem no_incoming (A : Address.{u}) (R : Base.{u}) :
    IsEmpty (Mod.usual A ⟶ Mod.empty R) := ⟨fun f ↦ nomatch f⟩

def integers : Base := { carrier := ℤ }

theorem initial (Y : Mod.{0}) : ∃! _ : Mod.empty integers ⟶ Y, True := by
  let e := fromEmpty integers Y
  refine ⟨e.symm (Int.castRingHom _), trivial, fun g _ ↦ e.injective ?_⟩
  exact Subsingleton.elim (α := ℤ →+* Y.base.carrier) _ _

def productBase : Base := { carrier := ℤ × ℤ }

def integerModule : Address where
  scalar := ℤ
  space := ℤ

theorem distinct : ∃ f g : Mod.empty productBase ⟶ Mod.usual integerModule,
    act f = act g ∧ f ≠ g := by
  let e := fromEmpty productBase (.usual integerModule)
  refine ⟨e.symm (RingHom.fst ℤ ℤ), e.symm (RingHom.snd ℤ ℤ), funext (fun x ↦ nomatch x), ?_⟩
  intro h
  exact one_ne_zero (α := ℤ) (congrArg (fun k : ℤ × ℤ →+* ℤ ↦ k (1, 0)) (e.symm.injective h))

theorem act_id (x : X.points) : act (𝟙 X) x = x := by
  cases X with
  | empty => cases x
  | usual A => exact add_zero (show A.space from x)

theorem act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.points) : act (f ≫ g) x = act g (act f x) := by
  cases X with
  | empty => cases x
  | usual A => cases Y with
    | empty => cases f
    | usual B => cases Z with
      | empty => cases g
      | usual C => exact composition (show A ⟶ B from f).down (show B ⟶ C from g).down x

def sections (β : Type (u + 1)) : FormSpace Mod.{u} where
  obj X := Named X.unop.points β
  map f := ↾fun d ↦ ⟨d.name, d.value ∘ act f.unop⟩
  map_id X := by
    ext d
    exact congrArg (Named.mk d.name) (funext fun x ↦ congrArg d.value (act_id x))
  map_comp f g := by
    ext d
    exact congrArg (Named.mk d.name) (funext fun x ↦ congrArg d.value (act_comp g.unop f.unop x))

def namedEquiv (β : Type (u + 1)) (X : Mod.{u}) :
    (yoneda.obj X ⟶ sections β) ≃ Named X.points β := coordinateEquiv _ _

theorem named_pull {β : Type (u + 1)} (d : Named Y.points β) (f : X ⟶ Y) :
    (namedEquiv β X).symm ⟨d.name, d.value ∘ act f⟩ =
      yoneda.map f ≫ (namedEquiv β Y).symm d :=
  (yonedaEquiv_symm_naturality_left f (sections β) d).symm

theorem forget {β : Type (u + 1)} (R : Base.{u}) (f g : Mod.empty R ⟶ Y)
    (d : Named Y.points β) : (sections β).map f.op d = (sections β).map g.op d :=
  congrArg (Named.mk d.name) (funext fun x ↦ nomatch x)

end Indexed

theorem unique_iff {E X H : Type*} [IsEmpty E] (point : H → E → X) :
    (∃! _ : H, True) ↔ Function.Bijective point := by
  constructor
  · rintro ⟨h, _, hu⟩
    exact ⟨fun a b _ ↦ (hu a trivial).trans (hu b trivial).symm,
      fun _ ↦ ⟨h, funext fun e ↦ isEmptyElim e⟩⟩
  · intro h
    obtain ⟨a, _⟩ := h.2 (fun e ↦ isEmptyElim e)
    exact ⟨a, trivial, fun b _ ↦ h.1 (funext fun e ↦ isEmptyElim e)⟩

theorem no_return (A : Address.{u}) {E H : Type*} [IsEmpty E] (point : H → A.space → E) :
    IsEmpty H := ⟨fun h ↦ isEmptyElim (point h 0)⟩

theorem labels : ¬ Function.Injective (fun _ : Bool ↦ (Empty.elim : Empty → ℤ)) := by
  intro h
  exact Bool.false_ne_true (@h false true rfl)

abbrev Extended := WithInitial Address.{u}

def points : Extended.{u} → Type u
  | .star => PEmpty
  | .of A => A.space

def act : {X Y : Extended.{u}} → (X ⟶ Y) → points X → points Y
  | .star, _, _, x => nomatch x
  | .of _, .star, f, _ => nomatch f
  | .of A, .of B, f, x => (show A ⟶ B from f).down.atPoint x

theorem act_id (X : Extended.{u}) (x : points X) : act (𝟙 X) x = x := by
  cases X with
  | star => cases x
  | of A => exact add_zero (show A.space from x)

theorem act_comp {X Y Z : Extended.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : points X) :
    act (f ≫ g) x = act g (act f x) := by
  cases X with
  | star => cases x
  | of A =>
    cases Y with
    | star => cases f
    | of B =>
      cases Z with
      | star => cases g
      | of C => exact composition (show A ⟶ B from f).down (show B ⟶ C from g).down x

theorem from_star {X Y : Extended.{u}} (f : WithInitial.star ⟶ X) (g : X ⟶ Y) :
    f ≫ g = default := Subsingleton.elim _ _

theorem outgoing (X : Extended.{u}) : ∃! _ : WithInitial.star ⟶ X, True :=
  ⟨default, trivial, fun _ _ ↦ Subsingleton.elim _ _⟩

theorem incoming (X : Extended.{u}) : Nonempty (X ⟶ WithInitial.star) ↔ X = .star := by
  constructor
  · rintro ⟨g⟩
    cases X with
    | star => rfl
    | of A => cases g
  · rintro rfl
    exact ⟨𝟙 _⟩

theorem endomorphism (f : (WithInitial.star : Extended.{u}) ⟶ WithInitial.star) :
    f = 𝟙 _ := Subsingleton.elim _ _

theorem point_classification (X : Extended.{u}) :
    Function.Bijective (act (X := .star) (Y := X)) := by
  let _ : IsEmpty (points (WithInitial.star : Extended.{u})) := ⟨fun x ↦ nomatch x⟩
  exact (unique_iff _).mp (outgoing X)

abbrev Boundary (F : FormSpace Address.{u}) (E : Type (u + 1)) :=
  ∀ A : Address.{u}, Coordinate F A → E

def Coherent {F : FormSpace Address.{u}} {E : Type (u + 1)} (b : Boundary F E) : Prop :=
  ∀ {A B : Address.{u}} (f : A ⟶ B) (x : Coordinate F B), b A (F.map f.op x) = b B x

def fiber (F : FormSpace Address.{u}) (E : Type (u + 1)) : Extended.{u} → Type (u + 1)
  | .star => E
  | .of A => Coordinate F A

variable {F : FormSpace Address.{u}} {E : Type (u + 1)} (b : Boundary F E)

def restrict : {X Y : Extended.{u}} → (X ⟶ Y) → fiber F E Y → fiber F E X
  | .star, .star, _, x => x
  | .star, .of B, _, x => b B x
  | .of _, .star, g, _ => nomatch g
  | .of A, .of B, g, x => F.map (show A ⟶ B from g).op x

theorem functorial_iff : Coherent b ↔
    ∀ {X Y Z : Extended.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : fiber F E Z),
      restrict b f (restrict b g x) = restrict b (f ≫ g) x := by
  constructor
  · intro h X Y Z f g x
    cases X <;> cases Y <;> cases Z
    · rename_i A B C
      let i : A ⟶ B := f
      let j : B ⟶ C := g
      exact congrArg (fun k ↦ k x) (F.map_comp j.op i.op).symm
    · cases g
    · cases f
    · cases f
    · rename_i A B
      exact h (show A ⟶ B from g) x
    · cases g
    · rfl
    · rfl
  · intro h A B f x
    exact h (default : WithInitial.star ⟶ WithInitial.of A) (show WithInitial.of A ⟶
      WithInitial.of B from f) x

def extend (h : Coherent b) : FormSpace Extended.{u} where
  obj X := fiber F E X.unop
  map f := ↾(restrict b f.unop)
  map_id X := by
    ext x
    obtain ⟨X⟩ := X
    cases X with
    | star => rfl
    | of A => exact congrArg (fun k ↦ k x) (F.map_id (op A))
  map_comp f g := by
    ext x
    exact ((functorial_iff b).mp h g.unop f.unop x).symm

def sections (β : Type (u + 1)) : FormSpace Extended.{u} where
  obj X := Named (points X.unop) β
  map f := ↾fun d ↦ ⟨d.name, d.value ∘ act f.unop⟩
  map_id X := by
    ext d
    exact congrArg (Named.mk d.name) (funext fun x ↦ congrArg d.value (act_id X.unop x))
  map_comp f g := by
    ext d
    exact congrArg (Named.mk d.name) (funext fun x ↦ congrArg d.value (act_comp g.unop f.unop x))

def onlyName (β : Type (u + 1)) : (sections β).obj (op .star) ≃ String where
  toFun d := d.name
  invFun n := ⟨n, fun x ↦ nomatch x⟩
  left_inv d := congrArg (Named.mk d.name) (funext fun x ↦ nomatch x)
  right_inv _ := rfl

theorem forget {β : Type (u + 1)} {X : Extended.{u}} (f : WithInitial.star ⟶ X)
    (d : Named (points X) β) : onlyName β ((sections β).map f.op d) = d.name := rfl

theorem zero_selects {R M Z : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup Z] [Module R Z] [Subsingleton Z] (p : M) :
    ∃ f : Change R R Z M, ∀ x, f.atPoint x = p := by
  refine ⟨⟨RingHom.id R, fun _ ↦ 0, by intros; simp, by intros; simp, p⟩, ?_⟩
  intro x
  rw [Subsingleton.elim x 0]
  exact zero_add p

def zeroData (R S : Type u) (Z M : Type v) [Ring R] [Ring S] [AddCommGroup Z]
    [Subsingleton Z] [Module R Z] [AddCommGroup M] [Module S M] :
    Change R S Z M ≃ (R →+* S) × M where
  toFun f := (f.scalars, f.atPoint 0)
  invFun p := ⟨p.1, fun _ ↦ 0, by intros; simp, by intros; simp, p.2⟩
  left_inv f := by
    apply Change.ext
    · rfl
    funext z
    rw [Subsingleton.elim z 0]
    exact zero_add (f.atPoint 0)
  right_inv p := Prod.ext rfl (zero_add p.2)

def zeroEquiv (S : Type) (Z M : Type v) [AddCommGroup Z] [Subsingleton Z] [Ring S]
    [AddCommGroup M] [Module S M] : Change ℤ S Z M ≃ M :=
  (zeroData ℤ S Z M).trans
    ⟨Prod.snd, fun p ↦ (Int.castRingHom S, p), fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
      fun _ ↦ rfl⟩

def spelling (base delta : ℤ) : Change ℤ ℤ ℤ ℤ where
  scalars := RingHom.id _
  linear n := n * delta
  add x y := add_mul x y delta
  smul r x := by simp [mul_assoc]
  offset := base

theorem enharmonic :
    (spelling 65 1).atPoint 0 = 65 ∧ (spelling 67 (-1)).atPoint 0 = 67 ∧
    (spelling 65 1).atPoint 1 = 66 ∧ (spelling 67 (-1)).atPoint 1 = 66 ∧
    spelling 65 1 ≠ spelling 67 (-1) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  exact (by decide : (65 : ℤ) ≠ 67) (congrArg Change.offset h)

end Musiclib.Math.Topos.ModuleAddress.EmptyAddress
