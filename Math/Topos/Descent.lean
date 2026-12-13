import Math.Topos.Forms
import Mathlib.Logic.Equiv.Basic

namespace Musiclib.Math.Topos.Descent
open CategoryTheory Opposite TopologicalSpace

variable {X : TopCat.{0}} {ι : Type} {V W Z : TimeWindow X}

abbrev Section (f : Form) (U : TimeWindow X) := Coordinate (f.interpret X).obj U

noncomputable def cut {f : Form} (h : W ≤ V) (x : Section f V) : Section f W :=
  (f.interpret X).obj.map (homOfLE h).op x

variable {f : Form}

theorem cut_cut (h : W ≤ V) (g : Z ≤ W) (x : Section f V) :
    cut g (cut h x) = cut (g.trans h) x := by
  let d : LocalWork f V := ⟨"", x⟩
  exact congrArg Denotator.coordinate (d.readdress_comp (homOfLE h) (homOfLE g))

structure Chart (f : Form) (U : TimeWindow X) where
  decode : ∀ {W : TimeWindow X}, W ≤ U → Equiv.Perm (Section f W)
  natural : ∀ {W Z : TimeWindow X} (h : W ≤ U) (g : Z ≤ W) (x : Section f W),
    cut g (decode h x) = decode (g.trans h) (cut g x)

def standard (f : Form) (U : TimeWindow X) : Chart f U where
  decode _ := Equiv.refl _
  natural _ _ _ := rfl

variable {U : ι → TimeWindow X} (c : ∀ i, Chart f (U i))

def changeAt {i j : ι} (hi : W ≤ U i) (hj : W ≤ U j) : Equiv.Perm (Section f W) :=
  ((c i).decode hi).trans ((c j).decode hj).symm

theorem cocycle {i j k : ι} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k)
    (x : Section f W) : changeAt c hj hk (changeAt c hi hj x) = changeAt c hi hk x := by
  simp [changeAt]

theorem change_cut {i j : ι} (hi : W ≤ U i) (hj : W ≤ U j) (g : Z ≤ W) (x : Section f W) :
    cut g (changeAt c hi hj x) = changeAt c (g.trans hi) (g.trans hj) (cut g x) := by
  apply ((c j).decode (g.trans hj)).injective
  rw [← (c j).natural hj g]
  simp [changeAt, (c i).natural]

variable (p : ∀ i, LocalWork f (U i))

def decoded (i : ι) : LocalWork f (U i) :=
  ⟨(p i).name, (c i).decode le_rfl (p i).coordinate⟩

def Overlaps : Prop := ∀ i j,
  changeAt c (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
    (cut inf_le_left (p i).coordinate) = cut inf_le_right (p j).coordinate

theorem compatible_iff : Overlaps c p ↔
    TopCat.Presheaf.IsCompatible (f.interpret X).obj U (fun i ↦ (decoded c p i).coordinate) := by
  unfold Overlaps TopCat.Presheaf.IsCompatible
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  change _ ↔ cut (inf_le_left : U i ⊓ U j ≤ U i) ((c i).decode le_rfl (p i).coordinate) =
    cut inf_le_right ((c j).decode le_rfl (p j).coordinate)
  rw [(c i).natural, (c j).natural]
  exact ((c j).decode (inf_le_right : U i ⊓ U j ≤ U j)).symm_apply_eq

variable (inc : ∀ i, U i ≤ V)

def Fits (d : LocalWork f V) : Prop :=
  ∀ i, cut (inc i) d.coordinate = (decoded c p i).coordinate

theorem necessary {d : LocalWork f V} (hd : Fits c p inc d) : Overlaps c p := by
  apply (compatible_iff c p).mpr
  intro i j
  change cut (inf_le_left : U i ⊓ U j ≤ U i) (decoded c p i).coordinate =
    cut inf_le_right (decoded c p j).coordinate
  rw [← hd i, ← hd j, cut_cut, cut_cut]

theorem descent (cover : V ≤ iSup U) (name : String) : Overlaps c p ↔
    ∃! d : LocalWork f V, d.name = name ∧ Fits c p inc d := by
  constructor
  · intro h
    exact unique_work f name V U inc cover (decoded c p) ((compatible_iff c p).mp h)
  · rintro ⟨d, ⟨_, hd⟩, _⟩
    exact necessary c p inc hd

theorem exact_names (cover : V ≤ iSup U) (name : String) :
    (∃ d : LocalWork f V, d.name = name ∧ ∀ i,
      d.readdress (homOfLE (inc i)) = decoded c p i) ↔
      Overlaps c p ∧ ∀ i, (p i).name = name := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨necessary c p inc (d := d) (fun i ↦ congrArg Denotator.coordinate (h i)),
      fun i ↦ (congrArg Denotator.name (h i)).symm.trans hd⟩
  · rintro ⟨h, hn⟩
    obtain ⟨d, ⟨hd, he⟩, _⟩ := (descent c p inc cover name).mp h
    refine ⟨d, hd, fun i ↦ ?_⟩
    exact congrArg₂ Denotator.mk (hd.trans (hn i).symm) (he i)

def sameCoordinate (f : Form) (V : TimeWindow X) : Setoid (LocalWork f V) where
  r d e := d.coordinate = e.coordinate
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun a b ↦ a.trans b⟩

def retitle (σ : Equiv.Perm String) (d : LocalWork f V) : LocalWork f V :=
  ⟨σ d.name, d.coordinate⟩

theorem retitle_readdress (σ : Equiv.Perm String) (d : LocalWork f V) (h : W ≤ V) :
    (retitle σ d).readdress (homOfLE h) = retitle σ (d.readdress (homOfLE h)) := rfl

theorem retitle_iff (d e : LocalWork f V) :
    d.coordinate = e.coordinate ↔ ∃ σ : Equiv.Perm String, retitle σ d = e := by
  constructor
  · intro h
    exact ⟨Equiv.swap d.name e.name,
      congrArg₂ Denotator.mk (Equiv.swap_apply_left d.name e.name) h⟩
  · rintro ⟨σ, rfl⟩
    rfl

theorem fits_iff_retitle (d : LocalWork f V) : Fits c p inc d ↔
    ∀ i, ∃ σ : Equiv.Perm String,
      retitle σ (d.readdress (homOfLE (inc i))) = decoded c p i := by
  exact forall_congr' fun i ↦ retitle_iff (d.readdress (homOfLE (inc i))) (decoded c p i)

theorem unique_class (cover : V ≤ iSup U) (h : Overlaps c p) :
    ∃! q : Quotient (sameCoordinate f V),
      ∃ d, Fits c p inc d ∧ Quotient.mk (sameCoordinate f V) d = q := by
  obtain ⟨d, ⟨hd, hf⟩, hu⟩ := (descent c p inc cover "").mp h
  refine ⟨Quotient.mk _ d, ⟨d, hf, rfl⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  apply Quotient.sound
  change e.coordinate = d.coordinate
  have t := congrArg Denotator.coordinate (hu ⟨"", e.coordinate⟩ ⟨rfl, he⟩)
  exact t

theorem distinct_names (cover : V ≤ iSup U) (h : Overlaps c p) :
    ∃ d e, Fits c p inc d ∧ Fits c p inc e ∧ d ≠ e ∧ d.coordinate = e.coordinate := by
  obtain ⟨d, ⟨hd, hf⟩, _⟩ := (descent c p inc cover "A").mp h
  exact ⟨d, ⟨"B", d.coordinate⟩, hf, hf, fun e ↦ by
    have t : "A" = "B" := hd.symm.trans (congrArg Denotator.name e)
    contradiction, rfl⟩

structure Transition (f : Form) (U : ι → TimeWindow X) where
  move : ∀ {W : TimeWindow X} {i j : ι}, W ≤ U i → W ≤ U j → Equiv.Perm (Section f W)
  natural : ∀ {W Z : TimeWindow X} {i j : ι} (a : W ≤ U i) (b : W ≤ U j) (g : Z ≤ W)
    (x : Section f W), cut g (move a b x) = move (g.trans a) (g.trans b) (cut g x)

def transition : Transition f U where
  move a b := changeAt c a b
  natural a b g x := change_cut c a b g x

namespace Transition

variable (t : Transition f U)

def Cocycle : Prop := ∀ {W : TimeWindow X} {i j k : ι}
  (a : W ≤ U i) (b : W ≤ U j) (d : W ≤ U k) (x : Section f W),
    t.move b d (t.move a b x) = t.move a d x

theorem diagonal (h : t.Cocycle) {i : ι} (a : W ≤ U i) (x : Section f W) :
    t.move a a x = x := (t.move a a).injective (h a a a x)

structure Family (V : TimeWindow X) where
  read : ∀ {W : TimeWindow X} {i : ι}, W ≤ V → W ≤ U i → Section f W
  stable : ∀ {W Z : TimeWindow X} {i : ι} (w : W ≤ V) (a : W ≤ U i) (g : Z ≤ W),
    cut g (read w a) = read (g.trans w) (g.trans a)
  cross : ∀ {W : TimeWindow X} {i j : ι} (w : W ≤ V) (a : W ≤ U i) (b : W ≤ U j),
    t.move a b (read w a) = read w b

theorem Family.ext {s r : t.Family V} (h : ∀ {W : TimeWindow X} {i : ι}
    (w : W ≤ V) (a : W ≤ U i), s.read w a = r.read w a) : s = r := by
  have e : @s.read = @r.read := by funext W i w a; exact h w a
  cases s
  cases r
  cases e
  rfl

noncomputable def localEquiv (h : t.Cocycle) {i : ι} (a : V ≤ U i) :
    t.Family V ≃ Section f V where
  toFun s := s.read le_rfl a
  invFun x :=
    { read := fun w b ↦ t.move (w.trans a) b (cut w x)
      stable := by intros; rw [t.natural, cut_cut]
      cross := fun w b d ↦ h (w.trans a) b d _ }
  left_inv s := by
    apply Family.ext
    intro W j w b
    exact (congrArg (t.move (w.trans a) b) (s.stable le_rfl a w)).trans (s.cross w _ b)
  right_inv x := by
    change t.move a a (cut le_rfl x) = x
    rw [t.diagonal h]
    exact congrArg Denotator.coordinate (Denotator.readdress_id (⟨"", x⟩ : LocalWork f V))

theorem cocycle_iff : t.Cocycle ↔ ∀ {W : TimeWindow X} {i : ι} (a : W ≤ U i),
    Function.Surjective (fun s : t.Family W ↦ s.read le_rfl a) := by
  constructor
  · intro h W i a
    exact (t.localEquiv h a).surjective
  · intro h W i j k a b d x
    obtain ⟨s, rfl⟩ := h a x
    rw [s.cross, s.cross, s.cross]

def Agree : Prop := ∀ i j, t.move (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
  (cut inf_le_left (p i).coordinate) = cut inf_le_right (p j).coordinate

theorem global_iff : t.Agree p ↔
    ∃! s : t.Family V, ∀ i, s.read (inc i) le_rfl = (p i).coordinate := by
  have restrict_eq {s : t.Family V} (hs : ∀ i, s.read (inc i) le_rfl = (p i).coordinate)
      {W : TimeWindow X} {i : ι} (w : W ≤ V) (a : W ≤ U i) :
      s.read w a = cut a (p i).coordinate := by
    rw [← hs i, s.stable]
  constructor
  · intro h
    refine ⟨{ read := fun _ a ↦ cut a (p _).coordinate
              stable := fun _ a g ↦ cut_cut a g _
              cross := ?_ }, ?_, ?_⟩
    · intro W i j w a b
      have e := congrArg (cut (le_inf a b)) (h i j)
      rw [t.natural, cut_cut, cut_cut] at e
      exact e
    · intro i
      exact congrArg Denotator.coordinate (p i).readdress_id
    · intro s hs
      apply Family.ext
      intro W i w a
      exact restrict_eq hs w a
  · rintro ⟨s, hs, _⟩ i j
    have e := s.cross (V := V) (inf_le_left.trans (inc i))
      (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
    rw [restrict_eq hs, restrict_eq hs] at e
    exact e

end Transition

theorem transition_cocycle : (transition c).Cocycle := fun a b d x ↦ cocycle c a b d x

theorem realize (cover : V ≤ iSup U) (name : String) :
    (∃! s : (transition c).Family V, ∀ i, s.read (inc i) le_rfl = (p i).coordinate) ↔
      ∃! d : LocalWork f V, d.name = name ∧ Fits c p inc d :=
  ((transition c).global_iff p inc).symm.trans (descent c p inc cover name)

namespace ThreeBeatExample

abbrev pitch : Form := .simple Musiclib.Core.PitchClass12

def charts : ∀ i : Bool, Chart pitch (ThreeBeats.window i) :=
  fun i ↦ standard pitch (ThreeBeats.window i)

def works : ∀ i : Bool, LocalWork pitch (ThreeBeats.window i) :=
  ThreeBeats.phraseWork

theorem compatible : Overlaps charts works := by
  apply (compatible_iff charts works).mpr
  intro i j
  funext t
  exact ThreeBeats.agree i j t.val t.property.1 t.property.2

theorem glued : ∃! d : LocalWork pitch (⊤ : TimeWindow ThreeBeats.time),
    d.name = "C-E-G" ∧ Fits charts works (fun _ ↦ le_top) d := by
  exact (descent charts works (fun _ ↦ le_top) ThreeBeats.cover "C-E-G").mp compatible

theorem name_conflict : ∃ d e : LocalWork pitch (⊤ : TimeWindow ThreeBeats.time),
    Fits charts works (fun _ ↦ le_top) d ∧ Fits charts works (fun _ ↦ le_top) e ∧
    d ≠ e ∧ d.coordinate = e.coordinate :=
  distinct_names charts works (fun _ ↦ le_top) ThreeBeats.cover compatible

theorem inconsistent_titles : ¬ ∃ d : LocalWork pitch (⊤ : TimeWindow ThreeBeats.time),
    ∀ i, d.readdress (homOfLE (show ThreeBeats.window i ≤ ⊤ from le_top)) =
      decoded charts works i := by
  rintro ⟨d, h⟩
  have titles := ((exact_names charts works (fun _ ↦ le_top) ThreeBeats.cover d.name).mp
    ⟨d, rfl, h⟩).2
  exact (by decide : "opening" ≠ "closing") ((titles false).trans (titles true).symm)

open Musiclib.Core

def semitone (U : TimeWindow ThreeBeats.time) : Chart pitch U where
  decode _ :=
    { toFun := fun x b ↦ x b - (1 : PitchClass12)
      invFun := fun x b ↦ x b + (1 : PitchClass12)
      left_inv := by intro x; funext b; exact sub_add_cancel (x b) 1
      right_inv := by intro x; funext b; exact add_sub_cancel_right (x b) 1 }
  natural _ _ _ := rfl

def shifted : ∀ i : Bool, LocalWork pitch (ThreeBeats.window i)
  | false => works false
  | true => ⟨"closing", fun b ↦ ThreeBeats.phrase true b + 1⟩

def correction : ∀ i : Bool, Chart pitch (ThreeBeats.window i)
  | false => charts false
  | true => semitone _

theorem corrected : ∃! d : LocalWork pitch (⊤ : TimeWindow ThreeBeats.time),
    d.name = "C-E-G" ∧ Fits correction shifted (fun _ ↦ le_top) d := by
  have h : decoded correction shifted = decoded charts works := by
    funext i
    cases i with
    | false => rfl
    | true =>
      apply congrArg (Denotator.mk "closing")
      exact funext fun b ↦ add_sub_cancel_right (ThreeBeats.phrase true b) 1
  unfold Fits
  rw [h]
  exact glued

theorem wrong_key : ¬ ∃ d : LocalWork pitch (⊤ : TimeWindow ThreeBeats.time),
    Fits charts shifted (fun _ ↦ le_top) d := by
  rintro ⟨d, hd⟩
  have e := necessary charts shifted (fun _ ↦ le_top) (d := d) hd false true
  let b : ↥(ThreeBeats.window false ⊓ ThreeBeats.window true) :=
    ⟨1, show (1 : ℕ) ≤ 1 from le_rfl, show (1 : ℕ) ≤ 1 from le_rfl⟩
  exact (by decide +kernel : (4 : PitchClass12) ≠ 4 + 1) (congrFun e b)

end ThreeBeatExample

end Musiclib.Math.Topos.Descent
