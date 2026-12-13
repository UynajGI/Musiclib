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

set_option maxHeartbeats 800000 in
theorem shared_extensions : ∀ r : PC,
    shared r [] [] = guide r ∧
    shared r [.sharpEleven] [] = insert (r + 6) (guide r) ∧
    shared r [.sharpEleven] [.sharpEleven] = insert r (insert (r + 6) (guide r)) ∧
    shared r [.ninth, .thirteenth] [.ninth, .thirteenth] = guide r := by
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
