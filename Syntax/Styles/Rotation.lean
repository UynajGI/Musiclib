import Syntax.Styles.Arrangements
import Mathlib.Tactic.Abel

namespace Musiclib.Syntax.Styles.Pop.Rotation
open Musiclib.Core Musiclib.Syntax.Fugue

variable {n : ℕ} {A B : Type}

abbrev Shift (f g : ZMod n → A) (d : ZMod n) := ∀ i, f (i+d) = g i

theorem paired (f g : ZMod n → A) (a b : ZMod n → B) (d : ZMod n) :
    Shift (fun i ↦ (f i,a i)) (fun i ↦ (g i,b i)) d ↔ Shift f g d ∧ Shift a b d := by
  constructor
  · intro h
    exact ⟨fun i ↦ congrArg Prod.fst (h i), fun i ↦ congrArg Prod.snd (h i)⟩
  rintro ⟨h,k⟩ i
  exact Prod.ext (h i) (k i)

theorem displacement {f g : ZMod n → A} {k : ZMod n} (h : Shift f g k) (d : ZMod n) :
    Shift f g d ↔ Shift f f (d-k) := by
  constructor
  · intro p i
    have e := (p (i-k)).trans (h (i-k)).symm
    rwa [sub_add_cancel, show i-k+d = i+(d-k) by abel] at e
  intro p i
  have e := p (i+k)
  rw [show i+k+(d-k) = i+d by abel] at e
  exact e.trans (h i)

theorem anchor {f g : ZMod n → Bool} {i j : ZMod n}
    (hf : ∀ x, f x = true ↔ x = i) (hg : ∀ x, g x = true ↔ x = j) (d : ZMod n) :
    Shift f g d ↔ d = i-j := by
  constructor
  · intro h
    have e := (hf (j+d)).mp ((h j).trans ((hg j).mpr rfl))
    rw [← e]
    abel
  rintro rfl x
  apply Bool.eq_iff_iff.mpr
  rw [hf, hg, show x+(i-j) = i+(x-j) by abel, add_eq_left, sub_eq_zero]

inductive Role where
  | verse | chorus | bridge
  deriving DecidableEq

structure Passage (n : ℕ) where
  harmony : ZMod n → Triad
  accent : ZMod n → Bool
  lyric : ZMod n → Bool
  role : ZMod n → Role

def heard (p : Passage n) (i : ZMod n) := (p.harmony i, p.accent i, p.lyric i)

def labelled (p : Passage n) (i : ZMod n) := (heard p i, p.role i)

theorem heard_iff (p q : Passage n) (d : ZMod n) :
    Shift (heard p) (heard q) d ↔ Shift p.harmony q.harmony d ∧
      Shift p.accent q.accent d ∧ Shift p.lyric q.lyric d := by
  exact (paired p.harmony q.harmony (fun i ↦ (p.accent i,p.lyric i))
    (fun i ↦ (q.accent i,q.lyric i)) d).trans
      (and_congr Iff.rfl (paired p.accent q.accent p.lyric q.lyric d))

theorem labelled_iff {p q : Passage n} {k : ZMod n} (h : Shift (labelled p) (labelled q) k)
    (d : ZMod n) : Shift (labelled p) (labelled q) d ↔
    (Shift p.harmony p.harmony (d-k) ∧ Shift p.accent p.accent (d-k) ∧
    Shift p.lyric p.lyric (d-k)) ∧ Shift p.role p.role (d-k) := by
  exact (displacement h d).trans ((paired (heard p) (heard p) p.role p.role (d-k)).trans
    (and_congr (heard_iff p p (d-k)) Iff.rfl))

abbrev Part (song : Song) (r : Role) (s : Section) :=
  match r with
  | .verse => s = song.verse₁ ∨ s = song.verse₂
  | .chorus => s = song.chorus₁ ∨ s = song.chorus₂ ∨ s = song.reprise
  | .bridge => song.bridge = some s

namespace Example
private def unit : List Triad := [.major 0,.major 7,.minor 9,.major 5]
private def chart (r : Role) : Passage 8 where
  harmony i := match i.val % 4 with
    | 0 => .major 0 | 1 => .major 7 | 2 => .minor 9 | _ => .major 5
  accent i := decide (i = 0)
  lyric i := decide (i = 0 ∨ i = 4)
  role _ := r

private def bars (p : Passage 8) := (List.range 8).map fun i ↦ p.harmony i
private def opening : Role → Subject
  | .verse => [(⟨.C,0,4⟩,2),(⟨.E,0,4⟩,2)]
  | .chorus => [(⟨.G,0,4⟩,2),(⟨.E,0,4⟩,2)]
  | .bridge => [(⟨.E,0,4⟩,2),(⟨.G,0,4⟩,2)]
private def parts (r : Role) : List Subject :=
  let phrase := [opening r,[(⟨.D,0,4⟩,4)],[(⟨.C,0,4⟩,4)],[(⟨.A,0,3⟩,4)]]
  phrase ++ phrase
private def sectionOf (r : Role) : Section := ⟨(parts r).flatten,["月","明"],2,3⟩
private def song : Song :=
  ⟨sectionOf .verse, { sectionOf .verse with lyrics := ["夜","深"] },
   sectionOf .chorus, sectionOf .chorus, none, some (sectionOf .bridge), sectionOf .chorus⟩

theorem three_roles : VerseChorus (opening .chorus) 0 song ∧ ∀ r,
    Part song r (sectionOf r) ∧ bars (chart r) = unit ++ unit ∧
    Accompanied 0 2 unit (bars (chart r)) (parts r) (opening r) 0 (sectionOf r) := by
  refine ⟨by decide +kernel, ?_⟩
  intro r
  cases r <;> decide +kernel

theorem ambiguous :
    let p := chart .verse
    let q := chart .chorus
    Shift p.harmony q.harmony 4 ∧ Shift p.lyric q.lyric 4 ∧ ¬Shift p.accent q.accent 4 ∧
    Shift (heard p) (heard q) 0 ∧ ¬∃ d, Shift (labelled p) (labelled q) d := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem information_loss : ¬∃ decode : List Triad → Role, ∀ r, decode (bars (chart r)) = r := by
  rintro ⟨decode,h⟩
  have eq := (h .verse).symm.trans (h .bridge)
  cases eq

end Example
end Musiclib.Syntax.Styles.Pop.Rotation
