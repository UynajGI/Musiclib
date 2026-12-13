import Math.Topos.Forms
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective

namespace Musiclib.Math.Topos
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section

variable {X : TopCat.{0}}

abbrev terminalForm (X : TopCat.{0}) : TimeSheaf X :=
  Sheaf.terminal (timeTopology X) Types.isTerminalPUnit

abbrev openTruth (X : TopCat.{0}) : TimeSheaf X := Sheaf.Ω (timeTopology X)

abbrev rawTruth (X : TopCat.{0}) : TimeSheaf X :=
  (presheafToSheaf (timeTopology X) (Type 0)).obj (rawPower (terminalForm X).obj)

private def below (U : TimeWindow X) : Sieve (⊤ : TimeWindow X) where
  arrows V _ := V ≤ U
  downward_closed h g := (leOfHom g).trans h

private theorem closed_below (U : TimeWindow X) : (timeTopology X).IsClosed (below U) := by
  intro V f h
  rw [GrothendieckTopology.covers_iff, time_cover_iff] at h
  change V ≤ U
  intro x hx
  obtain ⟨W, g, hw, hxw⟩ := h x hx
  exact (show W ≤ U from hw) hxw

private def domainUnion (S : Sieve (⊤ : TimeWindow X)) : TimeWindow X :=
  ⟨{x | ∃ (V : TimeWindow X) (f : V ⟶ ⊤), S f ∧ x ∈ V}, by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨V, f, hf, hx⟩
    exact Filter.mem_of_superset (V.isOpen.mem_nhds hx) fun y hy ↦ ⟨V, f, hf, hy⟩⟩

private theorem domains_closed (S : Sieve (⊤ : TimeWindow X)) (h : (timeTopology X).IsClosed S) :
    below (domainUnion S) = S := by
  apply Sieve.ext
  intro V f
  constructor
  · intro hV
    apply h f
    rw [GrothendieckTopology.covers_iff, time_cover_iff]
    intro x hx
    obtain ⟨W, g, hg, hw⟩ := (show V ≤ domainUnion S from hV) hx
    refine ⟨V ⊓ W, homOfLE inf_le_left, ?_, ⟨hx, hw⟩⟩
    have eq : homOfLE (inf_le_left : V ⊓ W ≤ V) ≫ f = homOfLE inf_le_right ≫ g :=
      Subsingleton.elim _ _
    change S (homOfLE (inf_le_left : V ⊓ W ≤ V) ≫ f)
    rw [eq]
    exact S.downward_closed hg _
  · intro hf
    change V ≤ domainUnion S
    exact fun _ hx ↦ ⟨V, f, hf, hx⟩

def truthOpens (X : TopCat.{0}) : Coordinate (openTruth X).obj ⊤ ≃ TimeWindow X where
  toFun s := domainUnion s.val
  invFun U := ⟨below U, closed_below U⟩
  left_inv s := Subtype.ext (domains_closed s.val s.property)
  right_inv U := by
    apply le_antisymm
    · rintro x ⟨V, f, hv, hx⟩
      exact (show V ≤ U from hv) hx
    · exact fun _ hx ↦ ⟨U, homOfLE le_top, le_rfl, hx⟩

theorem sheafify_at_point (F : FormSpace (TimeWindow X)) (U : TimeWindow X)
    (x : X) (hx : x ∈ U) (h : ∀ V : TimeWindow X, x ∈ V → U ≤ V) :
    Function.Bijective ((toSheafify (timeTopology X) F).app (op U)) := by
  let η := toSheafify (timeTopology X) F
  have cover (S : Sieve U) (hs : S ∈ timeTopology X U) : S (𝟙 U) := by
    obtain ⟨V, f, hf, hv⟩ := (time_cover_iff S).mp hs x hx
    have eq : homOfLE (h V hv) ≫ f = 𝟙 U := Subsingleton.elim _ _
    rw [← eq]
    exact S.downward_closed hf _
  constructor
  · intro a b eq
    have le := cover _ (Presheaf.equalizerSieve_mem (timeTopology X) η (X := op U) a b eq)
    change F.map (𝟙 U).op a = F.map (𝟙 U).op b at le
    simpa using le
  · intro a
    have mem := cover _ (Presheaf.imageSieve_mem (timeTopology X) η (U := op U) a)
    obtain ⟨b, hb⟩ := mem
    refine ⟨b, ?_⟩
    change η.app (op U) b = (sheafify (timeTopology X) F).map (𝟙 U).op a at hb
    simpa using hb

abbrev sierpinski := TopCat.of Prop

private theorem false_full (U : TimeWindow sierpinski) (h : False ∈ U) : ⊤ ≤ U := by
  have m := U.isOpen.mem_nhds h
  change (U : Set Prop) ∈ nhds False at m
  rw [nhds_false, Filter.mem_top_iff_forall] at m
  exact fun x _ ↦ m x

private def truthWindow : TimeWindow sierpinski := ⟨{True}, isOpen_singleton_true⟩

def threeWindows : TimeWindow sierpinski ≃ Fin 3 := by
  classical
  refine ⟨fun U ↦ if False ∈ U then 2 else if True ∈ U then 1 else 0,
    fun i ↦ if i = 2 then ⊤ else if i = 1 then truthWindow else ⊥, ?_, ?_⟩
  · intro U
    by_cases hf : False ∈ U
    · have hu : U = ⊤ := le_antisymm le_top (false_full U hf)
      simp [hu]
    by_cases ht : True ∈ U
    · simp only [ite_eq_right hf, ite_eq_left ht]
      have hU : truthWindow = U := by
        ext x
        change x = True ↔ x ∈ U
        rcases Classical.propDecidable x with hx | hx
        · rw [eq_false hx]
          simp [hf]
        · rw [eq_true hx]
          simp [ht]
      simpa using hU
    · have hU : (⊥ : TimeWindow sierpinski) = U := by
        ext x
        change False ↔ x ∈ U
        by_cases hx : x
        · rw [eq_true hx]; simp [ht]
        · rw [eq_false hx]; simp [hf]
      simpa [hf, ht] using hU
  · intro i
    fin_cases i <;> simp [truthWindow]

def internalThree : Coordinate (openTruth sierpinski).obj ⊤ ≃ Fin 3 :=
  (truthOpens _).trans threeWindows

private def setUnitBool : Set PUnit.{1} ≃ Bool := by
  classical
  refine ⟨fun s ↦ decide (PUnit.unit ∈ s), fun b ↦ {_x | b = true}, ?_, ?_⟩
  · intro s
    ext x
    cases x
    simp
  · intro b
    cases b <;> simp

def rawTwo : Coordinate (rawTruth sierpinski).obj ⊤ ≃ Bool :=
  (Equiv.ofBijective _ (sheafify_at_point (rawPower (terminalForm sierpinski).obj) ⊤ False
    (by simp) false_full)).symm.trans setUnitBool

section Discrete

variable [DiscreteTopology X]

def atom (x : X) : TimeWindow X := ⟨{x}, isOpen_discrete _⟩

private theorem atom_le {x : X} {V : TimeWindow X} (h : x ∈ V) : atom x ≤ V := by
  intro y hy
  exact (show y = x from hy).symm ▸ h

private theorem compatible_atoms (F : TimeSheaf X) (U : TimeWindow X)
    (sf : ∀ x : U, Coordinate F.obj (atom x.val)) :
    TopCat.Presheaf.IsCompatible F.obj (fun x : U ↦ atom x.val) sf := by
  intro i j
  by_cases h : i = j
  · subst j
    have eq : Opens.infLELeft (atom i.val) (atom i.val) =
        Opens.infLERight (atom i.val) (atom i.val) := Subsingleton.elim _ _
    rw [eq]
  · have dis : atom i.val ⊓ atom j.val = ⊥ := by
      apply le_antisymm _ bot_le
      intro y hy
      have a : y = i.val := hy.1
      have b : y = j.val := hy.2
      exact (h (Subtype.ext (a.symm.trans b))).elim
    have empty (V : TimeWindow X) (e : V = ⊥) : Subsingleton (Coordinate F.obj V) := by
      subst V
      let : Unique (F.obj.obj (op ⊥)) :=
        Types.isTerminalEquivUnique _ (TopCat.Sheaf.isTerminalOfEmpty F)
      infer_instance
    exact (empty _ dis).elim _ _

def discreteSections (F : TimeSheaf X) (U : TimeWindow X) :
    Coordinate F.obj U ≃ (∀ x : U, Coordinate F.obj (atom x.val)) := by
  let single := fun x : U ↦ atom x.val
  let incl (x : U) : single x ⟶ U := homOfLE (atom_le x.property)
  have cover : U ≤ iSup single := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, rfl⟩
  let restrict (s : Coordinate F.obj U) (x : U) := F.obj.map (incl x).op s
  refine Equiv.ofBijective restrict ⟨?_, ?_⟩
  · intro a b he
    obtain ⟨s, _, uniq⟩ := TopCat.Sheaf.existsUnique_gluing' F single U incl cover (restrict b)
      (compatible_atoms F U (restrict b))
    exact (uniq a (congrFun he)).trans (uniq b (fun _ ↦ rfl)).symm
  · intro sf
    obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' F single U incl cover sf
      (compatible_atoms F U sf)
    exact ⟨s, funext hs⟩

def discreteRaw (F : FormSpace (TimeWindow X)) (U : TimeWindow X) :
    Coordinate (sheafify (timeTopology X) (rawPower F)) U ≃
      (∀ x : U, Set (Coordinate F (atom x.val))) :=
  (discreteSections ((presheafToSheaf (timeTopology X) (Type 0)).obj (rawPower F)) U).trans
    (Equiv.piCongrRight fun x ↦ (Equiv.ofBijective _
      (sheafify_at_point (rawPower F) (atom x.val) x.val rfl fun _ h ↦ atom_le h)).symm)

private def opensBool (X : TopCat.{0}) [DiscreteTopology X] :
    TimeWindow X ≃ ((⊤ : TimeWindow X) → Bool) := by
  classical
  refine ⟨fun V x ↦ decide (x.val ∈ V), fun f ↦
    ⟨{x | f ⟨x, Opens.mem_top x⟩ = true}, isOpen_discrete _⟩, ?_, ?_⟩
  · intro V
    ext x
    exact decide_eq_true_iff
  · intro f
    funext x
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff

def discreteTruth (X : TopCat.{0}) [DiscreteTopology X] :
    Coordinate (openTruth X).obj ⊤ ≃ Coordinate (rawTruth X).obj ⊤ :=
  ((truthOpens X).trans (opensBool X)).trans
    (((discreteRaw (terminalForm X).obj ⊤).trans (Equiv.piCongrRight fun _ ↦ setUnitBool)).symm)

end Discrete
end
end Musiclib.Math.Topos
