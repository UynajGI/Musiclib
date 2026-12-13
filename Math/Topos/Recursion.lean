import Math.Topos.Diagram
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Pi.Basic

noncomputable section
namespace Musiclib.Math.Topos
open CategoryTheory CategoryTheory.Limits Opposite

universe u v

private theorem uniqueFix {I : Type} (V : I → Type u) {r : I → I → Prop} (w : WellFounded r)
    (step : ∀ i, (∀ j, r j i → V j) → V i) :
    ∃! x : ∀ i, V i, ∀ i, x i = step i (fun j _ ↦ x j) := by
  refine ⟨w.fix (C := V) step, fun i ↦ WellFounded.fix_eq w step i, ?_⟩
  intro y hy
  funext i
  induction i using w.induction with
  | h i ih =>
    rw [hy i, WellFounded.fix_eq]
    apply congrArg (step i)
    funext j e
    exact ih j e

namespace Diagram.Program
variable {C : Type u} [SmallCategory C] {I : Type} {e : Edition} (p : Program e C I)

def solve (w : WellFounded p.needs) : ∀ i, p.Value i :=
  w.fix (C := p.Value) p.build

theorem solves (w : WellFounded p.needs) : p.Solution (p.solve w) := by
  intro i
  unfold solve
  rw [WellFounded.fix_eq]

theorem wellFounded_unique (w : WellFounded p.needs) : ∃! x, p.Solution x :=
  uniqueFix p.Value w p.build

abbrev ObjectAt (w : WellFounded p.needs) (A : C) (i : I) :=
  Denotator (p.solve w i).val.space A

theorem objects_unique (w : WellFounded p.needs) (A : C)
    (make : ∀ i, (∀ j, p.needs j i → p.ObjectAt w A j) → p.ObjectAt w A i) :
    ∃! d : ∀ i, p.ObjectAt w A i, ∀ i, d i = make i (fun j _ ↦ d j) :=
  uniqueFix (p.ObjectAt w A) w make

theorem solve_resolves (w : WellFounded p.needs) (i : I) :
    Matches (p.solve w i).val.body
      (fun j F ↦ p.needs j i ∧ F = (p.solve w j).val.space) := by
  rw [p.solves w i]
  intro k j hk
  obtain ⟨edge, eq⟩ := p.checked i (fun l _ ↦ p.solve w l) k j hk
  exact ⟨edge, eq⟩

end Diagram.Program

namespace Recursion
open CategoryTheory.Endofunctor

variable {C : Type u} [Category.{v} C]

def stage (F : C ⥤ C) (X : C) : ℕ → C
  | 0 => X
  | n + 1 => F.obj (stage F X n)

variable (F : C ⥤ C) {X : C} (h : IsInitial X)

def step : ∀ n, stage F X n ⟶ stage F X (n + 1)
  | 0 => h.to _
  | n + 1 => F.map (step n)

def chain : ℕ ⥤ C := Functor.ofSequence (X := stage F X) (step F h)

theorem chain_step (n : ℕ) :
    (chain F h).map (homOfLE (n.le_add_right 1)) = step F h n :=
  Functor.ofSequence_map_homOfLE_succ (step F h) n

variable (c : Cocone (chain F h))

theorem step_leg (n : ℕ) : step F h n ≫ c.ι.app (n + 1) = c.ι.app n := by
  rw [← chain_step F h]
  exact c.w _

def shifted : Cocone (chain F h ⋙ F) where
  pt := c.pt
  ι := NatTrans.ofSequence (fun n ↦ c.ι.app (n + 1)) (by
    intro n
    erw [Functor.comp_map, chain_step, Functor.const_obj_map, Category.comp_id]
    exact step_leg F h c (n + 1))

def foldLeg (A : Algebra F) : ∀ n, stage F X n ⟶ A.a
  | 0 => h.to _
  | n + 1 => F.map (foldLeg A n) ≫ A.str

theorem fold_step (A : Algebra F) (n : ℕ) :
    step F h n ≫ foldLeg F h A (n + 1) = foldLeg F h A n := by
  induction n with
  | zero => exact h.hom_ext _ _
  | succ n ih =>
    change F.map (step F h n) ≫ F.map (foldLeg F h A (n + 1)) ≫ A.str =
      F.map (foldLeg F h A n) ≫ A.str
    rw [← Functor.map_comp_assoc, ih]

def foldCocone (A : Algebra F) : Cocone (chain F h) where
  pt := A.a
  ι := NatTrans.ofSequence (foldLeg F h A) (by
    intro n
    erw [chain_step, Functor.const_obj_map, Category.comp_id]
    exact fold_step F h A n)

variable (hc : IsColimit c) [PreservesColimit (chain F h) F]

def algebra : Algebra F where
  a := c.pt
  str := (isColimitOfPreserves F hc).desc (shifted F h c)

theorem unfold_leg (n : ℕ) :
    F.map (c.ι.app n) ≫ (algebra F h c hc).str = c.ι.app (n + 1) :=
  (isColimitOfPreserves F hc).fac (shifted F h c) n

def foldHom (A : Algebra F) : algebra F h c hc ⟶ A where
  f := hc.desc (foldCocone F h A)
  h := by
    apply (isColimitOfPreserves F hc).hom_ext
    intro n
    change F.map (c.ι.app n) ≫ F.map (hc.desc (foldCocone F h A)) ≫ A.str =
      F.map (c.ι.app n) ≫ (algebra F h c hc).str ≫ hc.desc (foldCocone F h A)
    erw [← Functor.map_comp_assoc, hc.fac, ← Category.assoc, unfold_leg, hc.fac]
    rfl

def initialAlgebra : IsInitial (algebra F h c hc) := by
  apply IsInitial.ofUniqueHom (foldHom F h c hc)
  intro A m
  apply Algebra.ext
  apply hc.uniq (foldCocone F h A)
  intro n
  change c.ι.app n ≫ m.f = foldLeg F h A n
  induction n with
  | zero => exact h.hom_ext _ _
  | succ n ih =>
    erw [← unfold_leg F h c hc, Category.assoc, ← m.h, ← Functor.map_comp_assoc, ih]
    rfl

def initialIso {A B : Algebra F} (ha : IsInitial A) (hb : IsInitial B) : A ≅ B :=
  ha.uniqueUpToIso hb

theorem algebra_fixed {A : Algebra F} (ha : IsInitial A) : IsIso A.str :=
  Algebra.Initial.str_isIso ha

def opAlgebra (A : Coalgebra F) : Algebra F.op := ⟨op A.V, A.str.op⟩

def unopCoalgebra (A : Algebra F.op) : Coalgebra F := ⟨A.a.unop, A.str.unop⟩

def dualTerminal {A : Algebra F.op} (ha : IsInitial A) : IsTerminal (unopCoalgebra F A) := by
  refine IsTerminal.ofUniqueHom (fun B ↦
    ⟨(ha.to (opAlgebra F B)).f.unop, Quiver.Hom.op_inj (ha.to (opAlgebra F B)).h⟩) ?_
  intro B m
  let dual : A ⟶ opAlgebra F B := ⟨m.f.op, Quiver.Hom.unop_inj m.h⟩
  apply Coalgebra.ext
  exact congrArg (fun a : A ⟶ opAlgebra F B ↦ a.f.unop)
    (ha.hom_ext dual (ha.to (opAlgebra F B)))

def terminalCoalgebra (t : IsTerminal X) (s : Cocone (chain F.op t.op))
    (hs : IsColimit s) [PreservesColimit (chain F.op t.op) F.op] :
    IsTerminal (unopCoalgebra F (algebra F.op t.op s hs)) :=
  dualTerminal F (initialAlgebra F.op t.op s hs)

def terminalIso {A B : Coalgebra F} (ha : IsTerminal A) (hb : IsTerminal B) : A ≅ B :=
  ha.uniqueUpToIso hb

theorem coalgebra_fixed {A : Coalgebra F} (ha : IsTerminal A) : IsIso A.str :=
  Coalgebra.Terminal.str_isIso ha

namespace Named

variable {D : Type u} [SmallCategory D]

abbrev Value (S : String → FormSpace D) (A : String → D) (s : String) :=
  {d : Denotator (S s) (A s) // d.name = s}

theorem wellFounded_unique (S : String → FormSpace D) (A : String → D)
    {r : String → String → Prop} (w : WellFounded r)
    (build : ∀ s, (∀ t, r t s → Value S A t) → Value S A s) :
    ∃! x : ∀ s, Value S A s, ∀ s, x s = build s (fun t _ ↦ x t) :=
  uniqueFix (Value S A) w build

abbrev Element (S : String → FormSpace D) (A : D) := Σ s, Coordinate (S s) A

variable {S T : String → FormSpace D} {A B : D}

def readdress (x : Element S A) (f : B ⟶ A) : Element S B :=
  ⟨x.1, (S x.1).map f.op x.2⟩

def transport (η : S ⟶ T) (x : Element S A) : Element T A :=
  ⟨x.1, (η x.1).app (op A) x.2⟩

theorem transport_name (η : S ⟶ T) (x : Element S A) : (transport η x).1 = x.1 := rfl

theorem transport_natural (η : S ⟶ T) (x : Element S A) (f : B ⟶ A) :
    transport η (readdress x f) = readdress (transport η x) f :=
  congrArg (fun y : Coordinate (T x.1) B ↦ (⟨x.1, y⟩ : Element T B))
    (restrict_naturality (η x.1) f x.2)

def constantEquiv (P : FormSpace D) (A : D) :
    Element (fun _ ↦ P) A ≃ Denotator P A where
  toFun x := ⟨x.1, x.2⟩
  invFun d := ⟨d.name, d.coordinate⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem constant_name (P : FormSpace D) (x : Element (fun _ ↦ P) A) :
    (constantEquiv P A x).name = x.1 := rfl

theorem constant_readdress (P : FormSpace D) (x : Element (fun _ ↦ P) A) (f : B ⟶ A) :
    constantEquiv P B (readdress x f) = (constantEquiv P A x).readdress f := rfl

variable (G : String → FormSpace D ⥤ FormSpace D)

def byName : (String → FormSpace D) ⥤ (String → FormSpace D) :=
  Functor.pi (C := fun _ : String ↦ FormSpace D) (D := fun _ ↦ FormSpace D) G

def collect (B : ∀ s, Algebra (G s)) : Algebra (byName G) :=
  ⟨fun s ↦ (B s).a, fun s ↦ (B s).str⟩

def atName (B : Algebra (byName G)) (s : String) : Algebra (G s) :=
  ⟨B.a s, B.str s⟩

def initial (B : ∀ s, Algebra (G s)) (hb : ∀ s, IsInitial (B s)) :
    IsInitial (collect G B) := by
  refine IsInitial.ofUniqueHom (fun A ↦
    ⟨fun s ↦ ((hb s).to (atName G A s)).f,
      funext fun s ↦ ((hb s).to (atName G A s)).h⟩) ?_
  intro A m
  apply Algebra.ext
  funext s
  let f : B s ⟶ atName G A s := ⟨m.f s, congrFun m.h s⟩
  exact congrArg (fun g : B s ⟶ atName G A s ↦ g.f)
    ((hb s).hom_ext f ((hb s).to (atName G A s)))

def collectCo (B : ∀ s, Coalgebra (G s)) : Coalgebra (byName G) :=
  ⟨fun s ↦ (B s).V, fun s ↦ (B s).str⟩

def coAtName (B : Coalgebra (byName G)) (s : String) : Coalgebra (G s) :=
  ⟨B.V s, B.str s⟩

def terminal (B : ∀ s, Coalgebra (G s)) (hb : ∀ s, IsTerminal (B s)) :
    IsTerminal (collectCo G B) := by
  refine IsTerminal.ofUniqueHom (fun A ↦
    ⟨fun s ↦ ((hb s).from (coAtName G A s)).f,
      funext fun s ↦ ((hb s).from (coAtName G A s)).h⟩) ?_
  intro A m
  apply Coalgebra.ext
  funext s
  let f : coAtName G A s ⟶ B s := ⟨m.f s, congrFun m.h s⟩
  exact congrArg (fun g : coAtName G A s ⟶ B s ↦ g.f)
    ((hb s).hom_ext f ((hb s).from (coAtName G A s)))

end Named

namespace Sequence

variable {D : Type u} [SmallCategory D] {I : Type} (P : I → FormSpace D) (next : I → I)

def pair (L R : FormSpace D) : FormSpace D where
  obj A := L.obj A × R.obj A
  map f := ↾(Prod.map (L.map f) (R.map f))
  map_id A := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def shift : (I → FormSpace D) ⥤ (I → FormSpace D) where
  obj S i := pair (P i) (S (next i))
  map {S T} η i :=
    { app := fun A ↦ ↾(Prod.map id ((η (next i)).app A))
      naturality := by
        intro A B f
        ext x
        apply Prod.ext
        · rfl
        · exact congrArg (fun g ↦ g x.2) ((η (next i)).naturality f) }
  map_id S := by funext i; ext A x; rfl
  map_comp f g := by funext i; ext A x; rfl

def route (i : I) : ℕ → I
  | 0 => i
  | n + 1 => route (next i) n

def stream (i : I) : FormSpace D where
  obj A := ∀ n, (P (route next i n)).obj A
  map f := ↾fun x n ↦ (P (route next i n)).map f (x n)
  map_id A := by ext x n; simp
  map_comp f g := by ext x n; simp

def streams : Coalgebra (shift P next) where
  V := stream P next
  str i := { app := fun _ ↦ ↾fun x ↦ (x 0, fun n ↦ x (n + 1)), naturality := by intros; rfl }

variable (B : Coalgebra (shift P next))

def trace (i : I) {A : Dᵒᵖ} (x : (B.V i).obj A) : ∀ n, (P (route next i n)).obj A
  | 0 => ((B.str i).app A x).1
  | n + 1 => trace (next i) ((B.str i).app A x).2 n

theorem trace_natural {A H : Dᵒᵖ} (f : A ⟶ H) (i : I) (x : (B.V i).obj A) (n : ℕ) :
    trace P next B i ((B.V i).map f x) n =
      (P (route next i n)).map f (trace P next B i x n) := by
  induction n generalizing i with
  | zero => exact congrArg Prod.fst (congrArg (fun g ↦ g x) ((B.str i).naturality f))
  | succ n ih =>
    have h : ((B.str i).app H ((B.V i).map f x)).2 =
        (B.V (next i)).map f ((B.str i).app A x).2 :=
      congrArg Prod.snd (congrArg (fun g ↦ g x) ((B.str i).naturality f))
    rw [trace, h]
    exact ih _ _

def unfoldStream : B ⟶ streams P next where
  f i :=
    { app := fun _ ↦ ↾fun x ↦ trace P next B i x
      naturality := by
        intro A H f
        ext x
        funext n
        exact trace_natural P next B f i x n }
  h := by funext i; ext A x; rfl

def terminal : IsTerminal (streams P next) := by
  apply IsTerminal.ofUniqueHom (unfoldStream P next)
  intro B m
  apply Coalgebra.ext
  funext i
  ext A x
  funext n
  change (m.f i).app A x n = trace P next B i x n
  induction n generalizing i with
  | zero =>
    have e := congrArg (fun η ↦ η.app A x) (congrFun m.h i)
    exact congrArg Prod.fst e.symm
  | succ n ih =>
    have e := congrArg (fun η ↦ η.app A x) (congrFun m.h i)
    exact (congrArg (fun y ↦ y.2 n) e.symm).trans (ih _ _)

namespace Duet
open Musiclib.Core Presentation.SingleLeg

def notes : Bool → FormSpace Point := fun _ ↦ (Functor.const _).obj PitchClass12

def seed : Coalgebra (shift notes Bool.not) where
  V _ := (Functor.const _).obj Unit
  str i :=
    { app := fun _ ↦ ↾fun _ ↦ (if i then (4 : PitchClass12) else (0 : PitchClass12), ())
      naturality := by intros; rfl }

def melody (A : Point) (i : Bool) (n : ℕ) : PitchClass12 :=
  trace notes Bool.not seed i (A := op A) () n

theorem period (A : Point) (i : Bool) (n : ℕ) : melody A i (n + 2) = melody A i n := by
  cases i <;> rfl

theorem notes_read (A : Point) : melody A false 0 = 0 ∧ melody A false 1 = 4 ∧
    melody A true 0 = 4 ∧ melody A true 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

end Duet
end Sequence

namespace SelfReference
open Presentation.SingleLeg

def exchange (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

def swap : constantSpace 2 ⟶ constantSpace 2 where
  app _ := ↾exchange
  naturality := by intros; rfl

def Fixed {A : Point} (f : constantSpace 2 ⟶ constantSpace 2) (name : String)
    (d : Denotator (constantSpace 2) A) : Prop :=
  d.name = name ∧ f.app (op A) d.coordinate = d.coordinate

theorem no_solution (A : Point) (name : String) :
    ¬ ∃ d : Denotator (constantSpace 2) A, Fixed swap name d := by
  rintro ⟨d, _, h⟩
  exact (by decide : ∀ x : Fin 2, exchange x ≠ x) d.coordinate h

theorem multiple_solutions (A : Point) (name : String) :
    ∃ d e : Denotator (constantSpace 2) A,
      Fixed (𝟙 _) name d ∧ Fixed (𝟙 _) name e ∧ d ≠ e := by
  refine ⟨⟨name, (0 : Fin 2)⟩, ⟨name, (1 : Fin 2)⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Denotator.coordinate h)

end SelfReference

end Recursion
end Musiclib.Math.Topos
