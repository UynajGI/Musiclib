import Math.Topos.TimeSite
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Products

/-! # Named local works for simple, limit, colimit and power forms on time windows -/

namespace Musiclib.Math.Topos
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Musiclib.Core

abbrev TimeSheaf (X : TopCat.{0}) := Sheaf (timeTopology X) (Type 0)

/-- Pointwise choices of a whole section. Restriction sends each choice to its direct image. -/
def rawPower {X : TopCat.{0}} (F : FormSpace (TimeWindow X)) : FormSpace (TimeWindow X) where
  obj U := Set (F.obj U)
  map f := ↾fun s => F.map f '' s
  map_id U := by ext s x; simp
  map_comp f g := by ext s x; simp [Set.image_image]

/-- Pointwise disjoint union. Its single tag must be shared across the entire window. -/
def rawSum {X : TopCat.{0}} (F G : FormSpace (TimeWindow X)) : FormSpace (TimeWindow X) where
  obj U := Sum (F.obj U) (G.obj U)
  map f := ↾(Sum.map (F.map f) (G.map f))
  map_id U := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

/-- Section types on the empty window of a sheaf are subsingletons. -/
private theorem empty_subsingleton {X : TopCat.{0}} (F : TimeSheaf X) :
    Subsingleton (F.obj.obj (op ⊥)) := by
  letI : Unique (F.obj.obj (op ⊥)) := Types.isTerminalEquivUnique _ (TopCat.Sheaf.isTerminalOfEmpty F)
  infer_instance

theorem rawSum_not_sheaf (X : TopCat.{0}) :
    ¬ Presheaf.IsSheaf (timeTopology X) (rawSum (pitchForm X) (pitchForm X)) := by
  intro h
  haveI := empty_subsingleton ⟨_, h⟩
  let p : (pitchForm X).obj (op ⊥) := fun _ => 0
  have e := @Subsingleton.elim ((rawSum (pitchForm X) (pitchForm X)).obj (op ⊥)) _ (.inl p) (.inr p)
  cases e

theorem rawPower_not_sheaf (X : TopCat.{0}) :
    ¬ Presheaf.IsSheaf (timeTopology X) (rawPower (pitchForm X)) := by
  intro h
  haveI := empty_subsingleton ⟨_, h⟩
  let p : (pitchForm X).obj (op ⊥) := fun _ => 0
  have e := @Subsingleton.elim ((rawPower (pitchForm X)).obj (op ⊥)) _
    (∅ : Set ((pitchForm X).obj (op ⊥))) ({p} : Set ((pitchForm X).obj (op ⊥)))
  exact (Set.notMem_empty p) (e ▸ Set.mem_singleton p)

/-- The four form constructors interpret in the category of sheaves on the chosen time space. -/
inductive Form where
  | simple (values : Type)
  | limit (left right : Form)
  | colimit (left right : Form)
  | power (child : Form)

noncomputable def Form.interpret (X : TopCat.{0}) : Form → TimeSheaf X
  | .simple A => TopCat.sheafToType X A
  | .limit a b => Limits.prod (interpret X a) (interpret X b)
  | .colimit a b => Limits.coprod (interpret X a) (interpret X b)
  | .power a => (presheafToSheaf (timeTopology X) (Type 0)).obj (rawPower (interpret X a).obj)

/-- Arbitrary diagrams can likewise be interpreted by their categorical limits and colimits. -/
noncomputable def limitForm {X : TopCat.{0}} {J : Type} [SmallCategory J] (D : J ⥤ TimeSheaf X) :=
  Limits.limit D

noncomputable def colimitForm {X : TopCat.{0}} {J : Type} [SmallCategory J] (D : J ⥤ TimeSheaf X) :=
  Limits.colimit D

abbrev LocalWork {X : TopCat.{0}} (f : Form) (U : TimeWindow X) := Denotator (f.interpret X).obj U

/-- Compatible local coordinates glue uniquely under the supplied work name. -/
theorem unique_work {X : TopCat.{0}} (f : Form) (name : String) {ι : Type} (V : TimeWindow X)
    (U : ι → TimeWindow X) (inc : ∀ i, U i ≤ V) (cover : V ≤ iSup U) (p : ∀ i, LocalWork f (U i))
    (agree : TopCat.Presheaf.IsCompatible (f.interpret X).obj U (fun i => (p i).coordinate)) :
    ∃! work : LocalWork f V, work.name = name ∧ ∀ i,
      (work.readdress (homOfLE (inc i))).coordinate = (p i).coordinate := by
  obtain ⟨s, hs, hu⟩ := TopCat.Sheaf.existsUnique_gluing' (f.interpret X) U V (fun i => homOfLE (inc i)) cover
    (fun i => (p i).coordinate) agree
  refine ⟨⟨name, s⟩, ⟨rfl, hs⟩, ?_⟩
  rintro ⟨nm, c⟩ ⟨rfl, h⟩
  exact congrArg (Denotator.mk nm) (hu c h)

namespace ThreeBeats

/-- A doubled local part in the binary limit, followed by a tagged entry in a colimit. -/
private abbrev pc : Form := .simple PitchClass12
private abbrev doubled : Form := .limit pc pc

def phraseWork (i : Bool) : LocalWork pc (window i) :=
  ⟨if i then "closing" else "opening", phrase i⟩

/-- The named opening and closing glue to the unique three-beat work with the given title. -/
theorem gluedPhrase : ∃! d : LocalWork pc (⊤ : TimeWindow time), d.name = "C-E-G" ∧
    ∀ i, (d.readdress (homOfLE (show window i ≤ ⊤ from le_top))).coordinate = (phraseWork i).coordinate := by
  apply unique_work pc "C-E-G" ⊤ window (fun _ => le_top) cover phraseWork
  intro i j
  funext p
  exact agree i j p.val p.property.1 p.property.2

noncomputable def doubledWork (i : Bool) : LocalWork doubled (window i) :=
  ⟨"unison duet", (Limits.prod.lift (𝟙 (pc.interpret time)) (𝟙 (pc.interpret time))).hom.app
    (op (window i)) (phraseWork i).coordinate⟩

noncomputable def choiceWork (i : Bool) : LocalWork (.colimit doubled pc) (window i) :=
  ⟨"duet variation", (Limits.coprod.inl : doubled.interpret time ⟶ _ ⨿ pc.interpret time).hom.app
    (op (window i)) (doubledWork i).coordinate⟩

noncomputable def powerWork (i : Bool) : LocalWork (.power pc) (window i) :=
  ⟨"available melodies", ((sheafificationAdjunction (timeTopology time) (Type 0)).unit.app (rawPower (pc.interpret time).obj)).app
    (op (window i)) ({(phraseWork i).coordinate} : Set (Coordinate (pc.interpret time).obj (window i)))⟩

end ThreeBeats
end Musiclib.Math.Topos
