import Math.Topos.Forms
import Math.Topos.ModuleAddress
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Limits

namespace Musiclib.Math.Topos
open CategoryTheory Opposite CategoryTheory.Limits
open Musiclib.Core

universe u
variable {C : Type u} [SmallCategory C] {A B E : C}

theorem restrict_naturality {F G : FormSpace C} (η : F ⟶ G) (f : B ⟶ A)
    (x : Coordinate F A) : η.app (op B) (F.map f.op x) = G.map f.op (η.app (op A) x) :=
  congrArg (fun k : F.obj (op A) ⟶ G.obj (op B) ↦ k x) (η.naturality f.op)

structure Identifier (F G : FormSpace C) where
  embed : F ⟶ G
  faithful : ∀ A : C, Function.Injective (fun x : Coordinate F A ↦ embed.app (op A) x)

variable {F G : FormSpace C}

theorem Identifier.lift_iff (e : Identifier F G) (y : Coordinate G A) :
    (∃! x : Coordinate F A, e.embed.app (op A) x = y) ↔
      y ∈ Set.range (fun x : Coordinate F A ↦ e.embed.app (op A) x) := by
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx, fun z hz ↦ e.faithful A (hz.trans hx.symm)⟩

theorem Identifier.restrict (e : Identifier F G) (f : B ⟶ A) {x : Coordinate F A}
    {y : Coordinate G A} (h : e.embed.app (op A) x = y) :
    e.embed.app (op B) (F.map f.op x) = G.map f.op y := by
  rw [restrict_naturality, h]

variable {J : Type u} [SmallCategory J]

structure Family (D : J ⥤ FormSpace C) (A : C) where
  name : String
  coord : ∀ j, Coordinate (D.obj j) A
  agrees : ∀ {j k} (e : j ⟶ k), (D.map e).app (op A) (coord j) = coord k

namespace Family
variable {D : J ⥤ FormSpace C}

def restrict (s : Family D A) (f : B ⟶ A) : Family D B where
  name := s.name
  coord j := (D.obj j).map f.op (s.coord j)
  agrees e := (restrict_naturality (D.map e) f _).trans (congrArg _ (s.agrees e))

@[ext] theorem ext {s t : Family D A} (hn : s.name = t.name)
    (hc : ∀ j, s.coord j = t.coord j) : s = t := by
  cases s
  cases t
  cases hn
  cases funext hc
  rfl

theorem restrict_id (s : Family D A) : s.restrict (𝟙 A) = s := by
  apply Family.ext
  · rfl
  intro j
  simp [restrict]

theorem restrict_comp (s : Family D A) (f : B ⟶ A) (g : E ⟶ B) :
    (s.restrict f).restrict g = s.restrict (g ≫ f) := by
  apply Family.ext
  · rfl
  intro j
  simp [restrict]

abbrev evaluated (D : J ⥤ FormSpace C) (A : C) : J ⥤ Type u :=
  D ⋙ (evaluation Cᵒᵖ (Type u)).obj (op A)

def sectionsEquiv (D : J ⥤ FormSpace C) (A : C) :
    Family D A ≃ String × (evaluated D A).sections where
  toFun s := ⟨s.name, ⟨s.coord, fun e ↦ s.agrees e⟩⟩
  invFun p := ⟨p.1, p.2.val, fun e ↦ p.2.property e⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def limitEquiv (D : J ⥤ FormSpace C) (A : C) :
    Family D A ≃ String × limit (evaluated D A) :=
  (sectionsEquiv D A).trans (Equiv.prodCongr (Equiv.refl String)
    (Types.limitEquivSections (evaluated D A)).symm)

theorem limitEquiv_π (s : Family D A) (j : J) :
    limit.π (evaluated D A) j (limitEquiv D A s).2 = s.coord j :=
  Types.limitEquivSections_symm_apply (evaluated D A) (sectionsEquiv D A s).2 j

theorem restrict_limitEquiv_π (s : Family D A) (f : B ⟶ A) (j : J) :
    limit.π (evaluated D B) j (limitEquiv D B (s.restrict f)).2 =
      (D.obj j).map f.op (limit.π (evaluated D A) j (limitEquiv D A s).2) :=
  (limitEquiv_π (s.restrict f) j).trans
    (congrArg (fun x : Coordinate (D.obj j) A ↦ (D.obj j).map f.op x) (limitEquiv_π s j).symm)

end Family

structure Presentation (F G : FormSpace C) (D : J ⥤ FormSpace C) where
  formName : String
  identifier : Identifier F G
  leg : ∀ j, G ⟶ D.obj j
  compatible : ∀ {j k} (e : j ⟶ k) (A : C) (x : Coordinate G A),
    (D.map e).app (op A) ((leg j).app (op A) x) = (leg k).app (op A) x

namespace Presentation
variable {D : J ⥤ FormSpace C}

def observe (p : Presentation F G D) (d : Denotator F A) : Family D A where
  name := d.name
  coord j := (p.leg j).app (op A) (p.identifier.embed.app (op A) d.coordinate)
  agrees e := p.compatible e A _

theorem natural (p : Presentation F G D) (d : Denotator F A) (f : B ⟶ A) :
    p.observe (d.readdress f) = (p.observe d).restrict f := by
  apply Family.ext
  · rfl
  intro j
  change (p.leg j).app (op B) (p.identifier.embed.app (op B) (F.map f.op d.coordinate)) =
    (D.obj j).map f.op ((p.leg j).app (op A) (p.identifier.embed.app (op A) d.coordinate))
  rw [restrict_naturality p.identifier.embed, restrict_naturality (p.leg j)]

theorem unique (p : Presentation F G D) {a b : Denotator F A}
    (joint : ∀ x y : Coordinate G A,
      (∀ j, (p.leg j).app (op A) x = (p.leg j).app (op A) y) → x = y)
    (h : p.observe a = p.observe b) : a = b := by
  have hn : a.name = b.name := congrArg Family.name h
  have hc : a.coordinate = b.coordinate := p.identifier.faithful A (joint _ _
    (fun j ↦ congrArg (fun v : Family D A ↦ v.coord j) h))
  cases a
  cases b
  cases hn
  cases hc
  rfl

def Realizable (p : Presentation F G D) (s : Family D A) : Prop :=
  ∃ y : Coordinate G A,
    y ∈ Set.range (fun x : Coordinate F A ↦ p.identifier.embed.app (op A) x) ∧
    ∀ j, (p.leg j).app (op A) y = s.coord j

theorem exists_iff (p : Presentation F G D) (s : Family D A) :
    (∃ d : Denotator F A, p.observe d = s) ↔ p.Realizable s := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨p.identifier.embed.app (op A) d.coordinate, ⟨d.coordinate, rfl⟩, fun _ ↦ rfl⟩
  · rintro ⟨y, ⟨x, hx⟩, h⟩
    subst y
    exact ⟨⟨s.name, x⟩, Family.ext rfl h⟩

theorem realizable_restrict (p : Presentation F G D) {s : Family D A}
    (h : p.Realizable s) (f : B ⟶ A) : p.Realizable (s.restrict f) := by
  obtain ⟨d, rfl⟩ := (p.exists_iff s).mpr h
  exact (p.exists_iff _).mp ⟨d.readdress f, p.natural d f⟩

theorem existsUnique_iff (p : Presentation F G D) (s : Family D A)
    (joint : ∀ x y : Coordinate G A,
      (∀ j, (p.leg j).app (op A) x = (p.leg j).app (op A) y) → x = y) :
    (∃! d : Denotator F A, p.observe d = s) ↔ p.Realizable s := by
  constructor
  · rintro ⟨d, hd, _⟩
    exact (p.exists_iff s).mp ⟨d, hd⟩
  · intro h
    obtain ⟨d, hd⟩ := (p.exists_iff s).mpr h
    exact ⟨d, hd, fun _ he ↦ p.unique joint (he.trans hd.symm)⟩

end Presentation

section Windows
variable {X : TopCat.{0}} {U V : TimeWindow X}

theorem project_left (P Q : TimeSheaf X) (f : V ⟶ U)
    (x : Coordinate (P ⨯ Q).obj U) :
    (prod.fst : P ⨯ Q ⟶ P).hom.app (op V) ((P ⨯ Q).obj.map f.op x) =
      P.obj.map f.op ((prod.fst : P ⨯ Q ⟶ P).hom.app (op U) x) :=
  restrict_naturality (prod.fst : P ⨯ Q ⟶ P).hom f x

theorem inject_left (P Q : TimeSheaf X) (f : V ⟶ U) (x : Coordinate P.obj U) :
    (coprod.inl : P ⟶ P ⨿ Q).hom.app (op V) (P.obj.map f.op x) =
      (P ⨿ Q).obj.map f.op ((coprod.inl : P ⟶ P ⨿ Q).hom.app (op U) x) :=
  restrict_naturality (coprod.inl : P ⟶ P ⨿ Q).hom f x

theorem project_right (P Q : TimeSheaf X) (f : V ⟶ U)
    (x : Coordinate (P ⨯ Q).obj U) :
    (prod.snd : P ⨯ Q ⟶ Q).hom.app (op V) ((P ⨯ Q).obj.map f.op x) =
      Q.obj.map f.op ((prod.snd : P ⨯ Q ⟶ Q).hom.app (op U) x) :=
  restrict_naturality (prod.snd : P ⨯ Q ⟶ Q).hom f x

theorem inject_right (P Q : TimeSheaf X) (f : V ⟶ U) (x : Coordinate Q.obj U) :
    (coprod.inr : Q ⟶ P ⨿ Q).hom.app (op V) (Q.obj.map f.op x) =
      (P ⨿ Q).obj.map f.op ((coprod.inr : Q ⟶ P ⨿ Q).hom.app (op U) x) :=
  restrict_naturality (coprod.inr : Q ⟶ P ⨿ Q).hom f x

noncomputable def choices (P : TimeSheaf X) :=
  (sheafificationAdjunction (timeTopology X) (Type 0)).unit.app (rawPower P.obj)

theorem restrict_choices (P : TimeSheaf X) (f : V ⟶ U) (s : Set (Coordinate P.obj U)) :
    (choices P).app (op V) (P.obj.map f.op '' s) =
      ((presheafToSheaf (timeTopology X) (Type 0)).obj (rawPower P.obj)).obj.map f.op
        ((choices P).app (op U) s) :=
  restrict_naturality (choices P) f s

end Windows

namespace ModuleAddress
variable {R S M N : Type} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N]

theorem sample {U V α : Type} (f : Change R S M N) (i : V → U) (u : U → N) (v : V → M)
    (square : u ∘ i = f.atPoint ∘ v) (d : Named N α) :
    (d.value ∘ u) ∘ i = (pull f d).value ∘ v := by
  funext t
  exact congrArg d.value (congrFun square t)

open ThreeBeats

def tones : Named PitchClass12 PitchClass12 := ⟨"C-E-G", id⟩

def whole (t : time) : PitchClass12 := if t.val = 0 then 0 else if t.val = 1 then 4 else 7

theorem opening : (tones.value ∘ whole) ∘ (fun t : window false ↦ t.val) =
    (pull raiseTwo tones).value ∘ (fun t : window false ↦ phrase false t - 2) := by
  apply sample
  funext t
  have ht : t.val.val ≤ 1 := t.property
  change (if t.val.val = 0 then 0 else if t.val.val = 1 then 4 else 7) =
    ((if t.val.val = 0 then 0 else 4) - 2 + 2 : PitchClass12)
  rw [sub_add_cancel]
  by_cases h : t.val.val = 0
  · simp [h]
  · simp [show t.val.val = 1 by omega]

theorem overlap_conflict : ¬ ∃ m : Fin 3 → PitchClass12,
    (m 0, m 1) = (0, 4) ∧ (m 1, m 2) = (5, 7) := by
  rintro ⟨m, h, k⟩
  have bad : (4 : PitchClass12) = 5 := (congrArg Prod.snd h).symm.trans (congrArg Prod.fst k)
  exact (by decide +kernel : (4 : PitchClass12) ≠ 5) bad

end ModuleAddress

theorem Identifier.mono_iff (η : F ⟶ G) :
    Mono η ↔ ∀ A : C, Function.Injective (fun x : Coordinate F A ↦ η.app (op A) x) := by
  rw [NatTrans.mono_iff_mono_app]
  exact ⟨fun h A ↦ (mono_iff_injective (η.app (op A))).mp (h (op A)),
    fun h A ↦ (mono_iff_injective (η.app A)).mpr (h A.unop)⟩

theorem Identifier.mono (e : Identifier F G) : Mono e.embed :=
  (Identifier.mono_iff e.embed).mpr e.faithful

end Musiclib.Math.Topos
