import Syntax.Traditions.Persian
import Syntax.Traditions.Turkish

namespace Musiclib.Syntax.Traditions.ModalPaths

open Musiclib.Global.Maqam Modal

structure Rules (g : Grid) (R C : Type) where
  segment : R → Phrase g → Bool
  cadence : C → Phrase g → Bool

inductive License (R C : Type) where
  | close (ending : C)
  | step (role : R) (rest : License R C)
  | choice (left right : License R C)

variable {g : Grid} {R C : Type}

inductive Generates (rules : Rules g R C) (cad : Phrase g) :
    License R C → List (Phrase g) → List R × C → Prop where
  | close {c} : rules.cadence c cad = true → Generates rules cad (.close c) [] ([], c)
  | step {r l p ps rs c} : rules.segment r p = true → Generates rules cad l ps (rs, c) →
      Generates rules cad (.step r l) (p :: ps) (r :: rs, c)
  | left {l m ps t} : Generates rules cad l ps t → Generates rules cad (.choice l m) ps t
  | right {l m ps t} : Generates rules cad m ps t → Generates rules cad (.choice l m) ps t

theorem Generates.alignment {rules : Rules g R C} {cad : Phrase g} {l : License R C}
    {ps : List (Phrase g)} {t : List R × C} (h : Generates rules cad l ps t) :
    List.Forall₂ (fun r p ↦ rules.segment r p = true) t.1 ps ∧ rules.cadence t.2 cad = true := by
  induction h with
  | close ok => exact ⟨.nil, ok⟩
  | step ok _ ih => exact ⟨.cons ok ih.1, ih.2⟩
  | left _ ih | right _ ih => exact ih

variable (rules : Rules g R C) (cad : Phrase g)

def readings : License R C → List (Phrase g) → List (List R × C)
  | .close c, [] => if rules.cadence c cad then [([], c)] else []
  | .step r l, p :: ps =>
    if rules.segment r p then (readings l ps).map fun t ↦ (r :: t.1, t.2) else []
  | .choice l m, ps => readings l ps ++ readings m ps
  | _, _ => []

theorem mem_readings_iff (l : License R C) (ps : List (Phrase g)) (t : List R × C) :
    t ∈ readings rules cad l ps ↔ Generates rules cad l ps t := by
  induction l generalizing ps t with
  | close c =>
    constructor
    · cases ps with
      | nil =>
        rw [readings]
        split
        · rename_i ok
          intro h
          rw [List.mem_singleton.mp h]
          exact .close ok
        · simp
      | cons => simp [readings]
    · intro h
      cases h with
      | close ok => simp [readings, ok]
  | step r l ih =>
    constructor
    · cases ps with
      | nil => simp [readings]
      | cons p ps =>
        rw [readings]
        split
        · rename_i ok
          intro h
          obtain ⟨⟨rs, c⟩, ht, rfl⟩ := List.mem_map.mp h
          exact .step ok ((ih _ _).mp ht)
        · simp
    · intro h
      cases h with
      | step ok tail =>
        simp only [readings, ok, ↓reduceIte]
        exact List.mem_map.mpr ⟨_, (ih _ _).mpr tail, rfl⟩
  | choice l m il im =>
    rw [readings, List.mem_append, il, im]
    constructor
    · exact fun h ↦ h.elim Generates.left Generates.right
    · intro h
      cases h with
      | left a => exact .inl a
      | right b => exact .inr b

def recognize (l : License R C) (ps : List (Phrase g)) : Bool :=
  (readings rules cad l ps).any fun _ ↦ true

theorem recognize_iff (l : License R C) (ps : List (Phrase g)) :
    recognize rules cad l ps = true ↔ ∃ t, Generates rules cad l ps t := by
  simp only [recognize, List.any_eq_true, mem_readings_iff, and_true]

@[simp] theorem recognize_close (c : C) :
    recognize rules cad (.close c) [] = rules.cadence c cad := by
  cases h : rules.cadence c cad <;> simp [recognize, readings, h]

@[simp] theorem recognize_step (r : R) (l : License R C) (p : Phrase g) (ps : List (Phrase g)) :
    recognize rules cad (.step r l) (p :: ps) =
      (rules.segment r p && recognize rules cad l ps) := by
  cases h : rules.segment r p <;> simp [recognize, readings, h, List.any_map, Function.comp_def]

@[simp] theorem recognize_choice (l m : License R C) (ps : List (Phrase g)) :
    recognize rules cad (.choice l m) ps =
      (recognize rules cad l ps || recognize rules cad m ps) := by
  simp [recognize, readings]

namespace Chahargah

open Persian

def checks (tonic : ℤ) : Rules .quarter Gusheh Unit :=
  ⟨realizes tonic, fun _ ↦ forud tonic⟩

theorem reading_follows {tonic : ℤ} {l : License Gusheh Unit} {ps : List Melody}
    {cad : Melody} {rs : Radif} (h : (rs, ()) ∈ readings (checks tonic) cad l ps) :
    follows tonic rs ps = true ∧ forud tonic cad = true := by
  have ok := ((mem_readings_iff _ _ _ _ _).mp h).alignment
  refine ⟨?_, ok.2⟩
  have aligned : List.Forall₂ (fun r p ↦ realizes tonic r p = true) rs ps := ok.1
  clear ok h
  induction aligned with
  | nil => rfl
  | cons head _ ih => rw [follows, Bool.and_eq_true]; exact ⟨head, ih⟩

def fixed : Radif → License Gusheh Unit
  | [] => .close ()
  | r :: rs => .step r (fixed rs)

theorem fixed_iff (tonic : ℤ) (rs : Radif) (ps : List Melody) (cad : Melody) :
    recognize (checks tonic) cad (fixed rs) ps = true ↔
      follows tonic rs ps = true ∧ forud tonic cad = true := by
  induction rs generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [fixed, checks, follows]
    | cons => simp [fixed, follows, recognize, readings]
  | cons r rs ih =>
    cases ps with
    | nil => simp [fixed, follows, recognize, readings]
    | cons p ps =>
      rw [fixed, recognize_step, Bool.and_eq_true, ih, follows, Bool.and_eq_true, and_assoc]
      rfl

theorem core_iff_path (tonic : ℤ) (ps : List Melody) (cad : Melody) :
    recognize (checks tonic) cad (fixed coreRoute) ps = true ↔ path tonic ps cad = true := by
  rw [fixed_iff, path, Bool.and_eq_true]

-- 练习另许 Zābol 后直接收束。
def optionalMokhalef : License Gusheh Unit :=
  .step .daramad (.step .zabol (.choice (.close ()) (.step .mokhalef (.close ()))))

theorem optional_iff (tonic : ℤ) (ps : List Melody) (cad : Melody) :
    recognize (checks tonic) cad optionalMokhalef ps = true ↔
      path tonic ps cad = true ∨
        (follows tonic [.daramad, .zabol] ps = true ∧ forud tonic cad = true) := by
  rw [← core_iff_path, ← fixed_iff]
  match ps with
  | [] | [_] => simp [optionalMokhalef, coreRoute, fixed, recognize, readings]
  | _ :: _ :: _ =>
    simp only [optionalMokhalef, coreRoute, fixed, recognize_step, recognize_choice,
      Bool.and_eq_true, Bool.or_eq_true]
    tauto

private def openingPhrase : Melody :=
  [⟨17, 1⟩, ⟨14, 1⟩, ⟨17, 1⟩, ⟨14, 1⟩, ⟨17, 1⟩, ⟨14, 1⟩, ⟨17, 1⟩, ⟨0, 1⟩, ⟨17, 1⟩, ⟨0, 1⟩]
private def third : Melody := [⟨3, 1⟩, ⟨8, 2⟩, ⟨10, 1⟩]
private def sixth : Melody := [⟨14, 1⟩, ⟨17, 2⟩]
private def closing : Melody := [⟨8, 1⟩, ⟨3, 1⟩, ⟨0, 2⟩]

theorem branches :
    recognize (checks 0) closing optionalMokhalef [openingPhrase, third, sixth] = true ∧
    recognize (checks 0) closing optionalMokhalef [openingPhrase, third] = true ∧
    path 0 [openingPhrase, third] closing = false := by decide +kernel

theorem failures :
    recognize (checks 0) closing optionalMokhalef
      [openingPhrase, [⟨3, 2⟩, ⟨8, 2⟩, ⟨10, 1⟩]] = false ∧
    recognize (checks 0) [⟨8, 1⟩, ⟨3, 1⟩] optionalMokhalef [openingPhrase, third] = false := by
  decide +kernel

end Chahargah

namespace Rast

open Turkish

inductive Ascent where
  | lower | upper
  deriving DecidableEq

inductive Descent where
  | rast | acemli
  deriving DecidableEq

def ascend : Ascent → Melody → Bool
  | .lower => rises 0 31 17
  | .upper => rises 31 53 48

def descend (d : Descent) (p : Melody) : Bool :=
  let anchor : ℤ := match d with | .rast => 48 | .acemli => 44
  returns p && decide (anchor ∈ heights p)

theorem descend_iff (p : Melody) :
    (descend .rast p = true ∨ descend .acemli p = true) ↔ returns p = true := by
  simp only [descend, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ h.elim And.left And.left, fun ok ↦ ?_⟩
  have h := ok
  simp only [returns, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.elim (fun a ↦ .inl ⟨ok, a.2⟩) (fun a ↦ .inr ⟨ok, a.2⟩)

theorem disjoint (p : Melody) (hr : descend .rast p = true) (ha : descend .acemli p = true) :
    False := by
  simp only [descend, Bool.and_eq_true, decide_eq_true_eq] at hr ha
  have h := hr.1
  simp only [returns, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h.2 with r | a
  · exact (by decide +kernel : (44 : ℤ) ∉ rast) (r.1 44 ha.2)
  · exact (by decide +kernel : (48 : ℤ) ∉ acemli) (a.1 48 hr.2)

def checks (tonic : ℤ) : Rules .comma Ascent Descent :=
  ⟨fun r p ↦ ascend r (relative tonic p), fun d p ↦ descend d (relative tonic p)⟩

def both : License Ascent Descent :=
  .step .lower (.step .upper (.choice (.close .rast) (.close .acemli)))

theorem both_iff_seyir (tonic : ℤ) (a b cad : Melody) :
    recognize (checks tonic) cad both [a, b] = true ↔ seyir tonic a b cad = true := by
  simp only [both, recognize_step, recognize_choice, recognize_close, checks, ascend,
    Bool.and_eq_true, Bool.or_eq_true, descend_iff, seyir, and_assoc]

theorem both_iff (tonic : ℤ) (ps : List Melody) (cad : Melody) :
    recognize (checks tonic) cad both ps = true ↔
      ∃ a b, ps = [a, b] ∧ seyir tonic a b cad = true := by
  match ps with
  | [a, b] => simp [both_iff_seyir]
  | [] | [_] | _ :: _ :: _ :: _ => simp [both, recognize, readings]

private def upToNeva : Melody := [⟨0, 1⟩, ⟨17, 1⟩, ⟨31, 2⟩]
private def upToOctave : Melody := [⟨31, 1⟩, ⟨48, 1⟩, ⟨53, 2⟩]
private def downVia (anchor : ℤ) : Melody := [⟨53, 1⟩, ⟨anchor, 1⟩, ⟨31, 1⟩, ⟨0, 2⟩]

theorem branches :
    readings (checks 0) (downVia 48) both [upToNeva, upToOctave] =
      [([.lower, .upper], .rast)] ∧
    readings (checks 0) (downVia 44) both [upToNeva, upToOctave] =
      [([.lower, .upper], .acemli)] := by
  decide +kernel

theorem failures :
    recognize (checks 0) (downVia 48) both [upToNeva, [⟨31, 1⟩, ⟨44, 1⟩, ⟨53, 2⟩]] = false ∧
    recognize (checks 0) (downVia 44) both [[⟨0, 1⟩, ⟨17, 1⟩], upToOctave] = false ∧
    recognize (checks 0) (downVia 44) both [[⟨0, 1⟩, ⟨17, 0⟩, ⟨31, 2⟩], upToOctave] = false ∧
    recognize (checks 0) [⟨53, 1⟩, ⟨48, 1⟩, ⟨44, 1⟩, ⟨0, 2⟩] both
      [upToNeva, upToOctave] = false := by decide +kernel

end Rast

end Musiclib.Syntax.Traditions.ModalPaths
