import Math.Topos.ModuleAddress
import Mathlib.CategoryTheory.WithTerminal.Basic

/-! 2001 稿 §2.2 脚注 4 另列空模。专著箭头规则待核；初对象是本节附加约定。 -/
namespace Musiclib.Math.Topos.ModuleAddress.EmptyAddress
open CategoryTheory Opposite

universe u v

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
  exact Bool.false_ne_true (h (a := false) (b := true) rfl)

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

end Musiclib.Math.Topos.ModuleAddress.EmptyAddress
