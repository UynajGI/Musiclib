import Math.Topos.Coordination

namespace Musiclib.Math.Topos.Presentation
open CategoryTheory Opposite

universe u
variable {C J : Type u} [SmallCategory C] [SmallCategory J]
variable {F G : FormSpace C} {D : J ⥤ FormSpace C}

def coordinatesAt (p : Presentation F G D) (A : C) (x : Coordinate G A) :
    ∀ j, Coordinate (D.obj j) A := fun j ↦ (p.leg j).app (op A) x

def imageAt (p : Presentation F G D) (A : C) : Set (Coordinate G A) :=
  Set.range (fun x : Coordinate F A ↦ p.identifier.embed.app (op A) x)

theorem injective_iff (p : Presentation F G D) (A : C) :
    Function.Injective (p.observe (A := A)) ↔ Set.InjOn (p.coordinatesAt A) (p.imageAt A) := by
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
    have hd : (⟨"", x⟩ : Denotator F A) = ⟨"", y⟩ :=
      h (Family.ext rfl (congrFun eq))
    exact congrArg (fun d : Denotator F A ↦ p.identifier.embed.app (op A) d.coordinate) hd
  · intro h a b eq
    have hn : a.name = b.name := congrArg Family.name eq
    have hc : a.coordinate = b.coordinate := p.identifier.faithful A <|
      h ⟨a.coordinate, rfl⟩ ⟨b.coordinate, rfl⟩ <| funext fun j ↦
        congrArg (fun s : Family D A ↦ s.coord j) eq
    cases a
    cases b
    cases hn
    cases hc
    rfl

theorem surjective_iff (p : Presentation F G D) (A : C) :
    Function.Surjective (p.observe (A := A)) ↔ ∀ s : Family D A, p.Realizable s :=
  forall_congr' (fun s ↦ p.exists_iff s)

theorem unique_on_image (p : Presentation F G D) (A : C)
    (h : Set.InjOn (p.coordinatesAt A) (p.imageAt A)) (s : Family D A) :
    (∃! d, p.observe d = s) ↔ p.Realizable s := by
  refine ⟨fun e ↦ (p.exists_iff s).mp e.exists, fun hs ↦ ?_⟩
  obtain ⟨d, hd⟩ := (p.exists_iff s).mpr hs
  exact ⟨d, hd, fun _ he ↦ (p.injective_iff A).mpr h (he.trans hd.symm)⟩

namespace SingleLeg

abbrev Point := Discrete Unit
abbrev constantSpace (n : ℕ) : FormSpace Point := (Functor.const _).obj (Fin n)
abbrev diagram : Point ⥤ FormSpace Point := (Functor.const _).obj (constantSpace 2)

def reduce (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

def model : Presentation (constantSpace 2) (constantSpace 3) diagram where
  formName := "single"
  identifier := {
    embed := { app := fun _ ↦ ↾(Fin.castSucc : Fin 2 → Fin 3), naturality := by intros; rfl }
    faithful := fun _ ↦ Fin.castSucc_injective _ }
  leg _ := { app := fun _ ↦ ↾reduce, naturality := by intros; rfl }
  compatible := by intros; rfl

theorem strict (A : Point) :
    Function.Bijective (model.observe (A := A)) ∧ ¬ Function.Injective (model.coordinatesAt A) := by
  have section_eq : ∀ i : Fin 2, reduce i.castSucc = i := by decide
  refine ⟨⟨(model.injective_iff A).mpr ?_, (model.surjective_iff A).mpr ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have he : reduce (Fin.castSucc x) = reduce (Fin.castSucc y) := congrFun h (Discrete.mk ())
    rw [section_eq, section_eq] at he
    rw [he]
  · intro s
    let i : Point := Discrete.mk ()
    refine ⟨Fin.castSucc (s.coord i), ⟨s.coord i, rfl⟩, ?_⟩
    intro j
    have hj : j = i := Subsingleton.elim _ _
    subst j
    exact section_eq (s.coord i)
  · intro h
    have he : (1 : Fin 3) = 2 := h (a₁ := (1 : Fin 3)) (a₂ := (2 : Fin 3)) (by funext j; rfl)
    exact absurd he (by decide)

end SingleLeg
end Musiclib.Math.Topos.Presentation
