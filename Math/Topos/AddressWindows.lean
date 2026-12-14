import Math.Topos.Diagram
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

noncomputable section
namespace Musiclib.Math.Topos.AddressWindows
open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type} [SmallCategory C] (X : TopCat.{0}) (A : C)

def interpret : FormSpace C ⥤ TimeSheaf X where
  obj F := TopCat.sheafToType X (Coordinate F A)
  map f := ⟨{
    app _ := ↾fun s t ↦ f.app (op A) (s t)
    naturality _ _ _ := rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {F G H K : FormSpace C}

def identifier (e : Identifier F G) :
    Identifier ((interpret X A).obj F).obj ((interpret X A).obj G).obj where
  embed := ((interpret X A).map e.embed).hom
  faithful _ _ _ h := funext fun t ↦ e.faithful A (congrFun h t)

def pairAt (x : Coordinate F A) (y : Coordinate G A) : Coordinate (F ⨯ G) A :=
  yonedaEquiv (prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y))

@[simp] theorem pairAt_fst (x : Coordinate F A) (y : Coordinate G A) :
    (prod.fst : F ⨯ G ⟶ F).app (op A) (pairAt A x y) = x := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right, pairAt, Equiv.symm_apply_apply, prod.lift_fst]

@[simp] theorem pairAt_snd (x : Coordinate F A) (y : Coordinate G A) :
    (prod.snd : F ⨯ G ⟶ G).app (op A) (pairAt A x y) = y := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right, pairAt, Equiv.symm_apply_apply, prod.lift_snd]

theorem pairAt_eta (z : Coordinate (F ⨯ G) A) :
    pairAt A ((prod.fst : F ⨯ G ⟶ F).app (op A) z)
      ((prod.snd : F ⨯ G ⟶ G).app (op A) z) = z := by
  apply yonedaEquiv.symm.injective
  rw [pairAt, Equiv.symm_apply_apply, ← yonedaEquiv_symm_naturality_right,
    ← yonedaEquiv_symm_naturality_right]
  apply prod.hom_ext <;> simp

variable {S : TimeSheaf X}

def combine (p : S ⟶ (interpret X A).obj F) (q : S ⟶ (interpret X A).obj G) :
    S ⟶ (interpret X A).obj (F ⨯ G) :=
  ⟨{
    app U := ↾fun x t ↦ pairAt A (p.hom.app U x t) (q.hom.app U x t)
    naturality := by
      intro U V i
      ext x
      funext t
      exact congrArg₂ (pairAt A) (congrFun (p.hom.naturality_apply i x) t)
        (congrFun (q.hom.naturality_apply i x) t) }⟩

theorem combine_fst (p : S ⟶ (interpret X A).obj F) (q : S ⟶ (interpret X A).obj G) :
    combine X A p q ≫ (interpret X A).map prod.fst = p := by
  apply Sheaf.hom_ext
  ext U x
  funext t
  exact pairAt_fst A (p.hom.app U x t) (q.hom.app U x t)

theorem combine_snd (p : S ⟶ (interpret X A).obj F) (q : S ⟶ (interpret X A).obj G) :
    combine X A p q ≫ (interpret X A).map prod.snd = q := by
  apply Sheaf.hom_ext
  ext U x
  funext t
  exact pairAt_snd A (p.hom.app U x t) (q.hom.app U x t)

theorem comparison_iso (F G : FormSpace C) : IsIso (prodComparison (interpret X A) F G) := by
  let P := (interpret X A).obj F
  let Q := (interpret X A).obj G
  let p : P ⨯ Q ⟶ P := prod.fst
  let q : P ⨯ Q ⟶ Q := prod.snd
  let c := prodComparison (interpret X A) F G
  refine ⟨⟨combine X A (F := F) (G := G) p q, ?_, ?_⟩⟩
  · have join : c ≫ combine X A (F := F) (G := G) p q = combine X A (c ≫ p) (c ≫ q) := rfl
    unfold c p q at join
    rw [join, prodComparison_fst, prodComparison_snd]
    apply Sheaf.hom_ext
    ext U x
    funext t
    exact pairAt_eta A (F := F) (G := G) (x t)
  · apply prod.hom_ext
    · rw [Category.assoc, prodComparison_fst, combine_fst, Category.id_comp]
    · rw [Category.assoc, prodComparison_snd, combine_snd, Category.id_comp]

theorem identifier_pair (e : Identifier F H) (d : Identifier G K) :
    (interpret X A).map (prod.map e.embed d.embed) ≫ prodComparison (interpret X A) H K =
    prodComparison (interpret X A) F G ≫
      prod.map ((interpret X A).map e.embed) ((interpret X A).map d.embed) :=
  prodComparison_natural _ _ _

theorem projections (e : Identifier H (F ⨯ G)) :
    let m := (interpret X A).map e.embed ≫ prodComparison (interpret X A) F G
    m ≫ prod.fst = (interpret X A).map (e.embed ≫ prod.fst) ∧
    m ≫ prod.snd = (interpret X A).map (e.embed ≫ prod.snd) := by
  simp [prodComparison_fst, prodComparison_snd]

def simple (C : Type) [SmallCategory C] (B : Type) : FormSpace C :=
  (Functor.const Cᵒᵖ).obj B

theorem simple_pair (B D : Type) :
    (interpret X A).obj (simple C B) = (Form.simple B).interpret X ∧
    (interpret X A).obj (simple C D) = (Form.simple D).interpret X ∧
    IsIso (prodComparison (interpret X A) (simple C B) (simple C D)) :=
  ⟨rfl, rfl, comparison_iso X A _ _⟩

end Musiclib.Math.Topos.AddressWindows
