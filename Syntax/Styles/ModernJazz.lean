import Syntax.Styles.Bebop

namespace Musiclib.Syntax.Jazz
open Musiclib.Core Musiclib.Math.SetTheory

inductive Direction where
  | ascending | descending
  deriving DecidableEq

def target (d : Direction) (r : PC) (i : ZMod 3) : PC :=
  center r (if d = .ascending then -i else i)

def cycle (d : Direction) (r : PC) : List Chord :=
  ([0,1,2] : List (ZMod 3)).flatMap fun i ↦ bridge (target d r i)

theorem original (r : PC) : cycle .descending r = giantSteps r := rfl

theorem direction_matters : ∀ r : PC, cycle .ascending r ≠ cycle .descending r := by
  decide +kernel

namespace WJD

abbrev Label := ℕ × ℕ × String

def source : List Label :=
  [(8,1,"F-7"),(8,3,"Bb7"),(9,1,"Ebj7"),(10,1,"A-7"),(10,3,"D7"),(11,1,"Gj7"),
   (12,1,"Db-7"),(12,3,"Gb7"),(13,1,"Cbj7")]

def root : Char → Option PC
  | 'C' => some 0 | 'D' => some 2 | 'E' => some 4 | 'F' => some 5
  | 'G' => some 7 | 'A' => some 9 | 'B' => some 11 | _ => none

def decode (s : String) : Option Chord := do
  let c :: cs := s.toList | none
  let r ← root c
  let (p,suffix) := match cs with
    | 'b' :: xs => (r - 1,xs)
    | '#' :: xs => (r + 1,xs)
    | xs => (r,xs)
  let quality ← match suffix with
    | ['-','7'] => some Quality.minor7
    | ['7'] => some Quality.dominant7
    | ['j','7'] => some Quality.major7
    | _ => none
  return ⟨p,quality⟩

def matchesCycle (d : Direction) (r : PC) (bar : ℕ) (rows : List Label) : Bool :=
  rows.map (fun x ↦ (x.1,x.2.1)) == (List.range 3).flatMap (fun i ↦
    [(bar + 2 * i,1),(bar + 2 * i,3),(bar + 2 * i + 1,1)]) &&
    decide (rows.mapM (fun x ↦ decode x.2.2) = some (cycle d r))

theorem melid222 : matchesCycle .ascending 3 8 source = true ∧
    matchesCycle .descending 3 8 source = false ∧ matchesCycle .ascending 3 9 source = false ∧
    ([0,1,2] : List (ZMod 3)).map (target .ascending 3) = [3,7,11] := by decide +kernel

end WJD

inductive Extension where
  | ninth | sharpEleven | thirteenth
  deriving DecidableEq

def Extension.degree : Extension → PC
  | .ninth => 2 | .sharpEleven => 6 | .thirteenth => 9

def voiced (r : JazzVoicingRuleSet) (c : Chord) (es : List Extension) (ns : List ℕ) : Bool :=
  accepts r c ns && es.all (fun e ↦ ns.any fun n ↦ decide ((n : PC) - c.root = e.degree))

theorem present {r : JazzVoicingRuleSet} {c : Chord} {es : List Extension} {ns : List ℕ}
    (h : voiced r c es ns = true) {e : Extension} (he : e ∈ es) :
    ∃ n ∈ ns, (n : PC) - c.root = e.degree := by
  simpa only [List.any_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he

def content (c : Chord) (es : List Extension) : List PC :=
  ([0,third c.quality,7,seventh c.quality] ++ es.map Extension.degree).map (c.root + ·)

structure Setting where
  chord : Chord
  tensions : List Extension
  notes : List ℕ

def reharmonize (r : JazzVoicingRuleSet) (a b : Setting) (line : List PC) : Bool :=
  decide (a.chord ≠ b.chord) && !line.isEmpty && voiced r a.chord a.tensions a.notes &&
    voiced r b.chord b.tensions b.notes && line.all fun p ↦
      decide (p ∈ content a.chord a.tensions ∧ p ∈ content b.chord b.tensions)

theorem common_melody {r : JazzVoicingRuleSet} {a b : Setting} {line : List PC}
    (h : reharmonize r a b line = true) {p : PC} (hp : p ∈ line) :
    p ∈ content a.chord a.tensions ∧ p ∈ content b.chord b.tensions := by
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p hp)

theorem reharmonize_iff (r : JazzVoicingRuleSet) (a b : Setting) (line : List PC)
    (diff : a.chord ≠ b.chord) (ha : voiced r a.chord a.tensions a.notes = true)
    (hb : voiced r b.chord b.tensions b.notes = true) :
    reharmonize r a b line = true ↔ line ≠ [] ∧
      ∀ p ∈ line, p ∈ content a.chord a.tensions ∧ p ∈ content b.chord b.tensions := by
  simp [reharmonize, diff, ha, hb]

def shared (r : PC) (a b : List Extension) : PcSet :=
  (content ⟨r, .dominant7⟩ a).toFinset ∩ (content ⟨r + 6, .dominant7⟩ b).toFinset

theorem mem_dominant_content (p r : PC) (a : List Extension) :
    p ∈ content ⟨r, .dominant7⟩ a ↔
      p ∈ dominant r ∨ ∃ e ∈ a, r + e.degree = p := by
  simp only [content, List.map_append, List.mem_append, List.map_map]
  apply or_congr
  · simp [third, seventh, dominant]
  · exact List.mem_map

private theorem opposite (e : Extension) : ∀ r : PC,
    (r + e.degree ∈ dominant (r + 6) ↔ e = .sharpEleven) ∧
    (r + 6 + e.degree ∈ dominant r ↔ e = .sharpEleven) := by
  cases e <;> decide +kernel

private theorem disjoint_extensions (e f : Extension) : ∀ r : PC,
    r + e.degree ≠ r + 6 + f.degree := by
  cases e <;> cases f <;> decide +kernel

theorem mem_shared (p r : PC) (a b : List Extension) :
    p ∈ shared r a b ↔ p ∈ guide r ∨ (p = r + 6 ∧ .sharpEleven ∈ a) ∨
      (p = r ∧ .sharpEleven ∈ b) := by
  have back : ∀ t : PC, t + 6 + Extension.sharpEleven.degree = t := by decide +kernel
  rw [shared, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset,
    mem_dominant_content, mem_dominant_content, ← (tritone_substitution r).2.2.2,
    Finset.mem_inter]
  constructor
  · rintro ⟨ha | ⟨e, he, rfl⟩, hb | ⟨f, hf, eq⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · rw [← eq] at ha
      obtain rfl := (opposite f r).2.mp ha
      exact Or.inr (Or.inr ⟨eq.symm.trans (back r), hf⟩)
    · obtain rfl := (opposite e r).1.mp hb
      exact Or.inr (Or.inl ⟨rfl, he⟩)
    · exact False.elim (disjoint_extensions e f r eq.symm)
  · rintro (⟨ha, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb⟩)
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr ⟨.sharpEleven, ha, rfl⟩, Or.inl (by simp [dominant])⟩
    · exact ⟨Or.inl (by simp [dominant]), Or.inr ⟨.sharpEleven, hb, back p⟩⟩

theorem tritone_line (rules : JazzVoicingRuleSet) (r : PC) (a b : List Extension)
    (u v : List ℕ) (line : List PC) :
    reharmonize rules ⟨⟨r, .dominant7⟩, a, u⟩ ⟨⟨r + 6, .dominant7⟩, b, v⟩ line = true ↔
      line ≠ [] ∧ voiced rules ⟨r, .dominant7⟩ a u = true ∧
      voiced rules ⟨r + 6, .dominant7⟩ b v = true ∧ ∀ p ∈ line,
        p ∈ guide r ∨ (p = r + 6 ∧ .sharpEleven ∈ a) ∨ (p = r ∧ .sharpEleven ∈ b) := by
  have diff : ∀ t : PC, (⟨t, .dominant7⟩ : Chord) ≠ ⟨t + 6, .dominant7⟩ := by
    decide +kernel
  simp only [← mem_shared, shared, Finset.mem_inter, List.mem_toFinset]
  simp [reharmonize, diff, and_assoc]

set_option maxHeartbeats 800000 in
theorem shared_extensions : ∀ r : PC,
    shared r [] [] = guide r ∧
    shared r [.sharpEleven] [] = insert (r + 6) (guide r) ∧
    shared r [.sharpEleven] [.sharpEleven] = insert r (insert (r + 6) (guide r)) ∧
    shared r [.ninth, .thirteenth] [.ninth, .thirteenth] = guide r := by
  decide +kernel

theorem extension_allowed {rules : JazzVoicingRuleSet} {c : Chord} {a : List Extension}
    {ns : List ℕ} (h : voiced rules c a ns = true) {e : Extension} (he : e ∈ a) :
    e.degree ∈ rules.scale c.quality ∧ e.degree ∉ rules.avoid c.quality := by
  obtain ⟨n, hn, eq⟩ := present h he
  have ok := (Bool.and_eq_true_iff.mp h).1
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  apply ok.1.2 e.degree
  apply List.mem_map.mpr
  refine ⟨(n : PC), ?_, eq⟩
  change (n : PC) ∈ ns.flatMap (fun i : ℕ ↦ [(i : PC)])
  exact List.mem_flatMap.mpr ⟨n, hn, List.mem_singleton_self _⟩

theorem voiced_subset {rules : JazzVoicingRuleSet} {c : Chord} {a b : List Extension}
    {ns : List ℕ} (h : voiced rules c b ns = true) (sub : a ⊆ b) :
    voiced rules c a ns = true := by
  simp only [voiced, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun e he ↦ h.2 e (sub he)⟩

def sharpShell : JazzVoicingRuleSet :=
  { shell with scale := fun q ↦
      if q = .dominant7 then insert 6 (shell.scale q) else shell.scale q }

theorem shell_exists (r : PC) (a : List Extension) :
    (∃ ns, voiced shell ⟨r, .dominant7⟩ a ns = true) ↔ .sharpEleven ∉ a := by
  constructor
  · rintro ⟨ns, h⟩ he
    exact (by decide : Extension.sharpEleven.degree ∉ shell.scale .dominant7)
      (extension_allowed h he).1
  · intro hn
    have all : ∀ t : PC, voiced shell ⟨t, .dominant7⟩ [.ninth, .thirteenth]
        [t.val + 50, t.val + 52, t.val + 57, t.val + 58] = true := by decide +kernel
    refine ⟨_, voiced_subset (all r) ?_⟩
    intro e he
    cases e with
    | sharpEleven => exact False.elim (hn he)
    | ninth | thirteenth => decide

theorem sharp_exists (r : PC) (a : List Extension) :
    ∃ ns, voiced sharpShell ⟨r, .dominant7⟩ a ns = true := by
  have all : ∀ t : PC, voiced sharpShell ⟨t, .dominant7⟩ [.ninth, .sharpEleven, .thirteenth]
      [t.val + 50, t.val + 52, t.val + 54, t.val + 57, t.val + 58] = true := by decide +kernel
  refine ⟨_, voiced_subset (all r) ?_⟩
  intro e _
  cases e <;> decide

theorem sharp_line :
    let c : Setting := ⟨⟨0, .dominant7⟩, [.sharpEleven], [52, 54, 58]⟩
    let gb : Setting := ⟨⟨6, .dominant7⟩, [.sharpEleven], [52, 58, 60]⟩
    reharmonize shell c gb [0, 4, 6, 10] = false ∧
    reharmonize sharpShell c gb [0, 4, 6, 10] = true ∧
    reharmonize sharpShell c gb [0, 2, 4, 6, 10] = false ∧
    reharmonize { sharpShell with requireRoot := true } c gb [4, 10] = false ∧
    reharmonize { sharpShell with requireFifth := true } c gb [4, 10] = false := by
  decide +kernel

def modalVamp (tonic : PC) (scale : PcSet) (bass : List PC) (voicings : List (List ℕ)) : Bool :=
  decide (2 ≤ bass.length ∧ bass.length = voicings.length) && bass.all (· == tonic) &&
    voicings.all (fun ns ↦ decide (3 ≤ ns.length) &&
      ns.all (fun n ↦ decide (n ≤ 127 ∧ (n : PC) - tonic ∈ scale)) &&
      (ns.zip ns.tail).all (fun x ↦ x.2 == x.1 + 5)) &&
    voicings.head? != voicings.getLast?

theorem extended_voices :
    let g : Setting := ⟨⟨7,.dominant7⟩,[.ninth],[59,65,69]⟩
    let db : Setting := ⟨⟨1,.dominant7⟩,[],[59,65]⟩
    voiced shell g.chord [.ninth] [59,65] = false ∧
    voiced shell g.chord [.ninth,.thirteenth] [53,57,59,64] = true ∧
    reharmonize shell g db [11,5] = true ∧ reharmonize shell g db [11,9] = false ∧
    modalVamp 2 (shell.scale .minor7) [2,2] [[62,67,72],[64,69,74]] = true ∧
    modalVamp 2 (shell.scale .minor7) [2,2] [[62,67,72],[64,69,73]] = false := by decide +kernel

end Musiclib.Syntax.Jazz
