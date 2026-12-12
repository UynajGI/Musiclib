import Core.Pitch

namespace Musiclib.Syntax.EastAsia.Gongche
open Musiclib.Core

inductive Reading where
  | kunqu | yuequ
  deriving DecidableEq

def offset : Reading → Char → Option ℤ
  | _, '合' => some (-5)
  | .kunqu, '四' | .kunqu, '士' | .yuequ, '士' => some (-3)
  | .kunqu, '一' | .yuequ, '乙' => some (-1)
  | _, '上' => some 0
  | _, '尺' => some 2
  | _, '工' => some 4
  | .kunqu, '凡' | .yuequ, '反' => some 5
  | _, '六' => some 7
  | _, '五' => some 9
  | .kunqu, '乙' => some 11
  | .yuequ, '生' => some 12
  | _, _ => none

def readLine (r : Reading) (shang : ℤ) : List Char → Option (List ℤ)
  | [] => some []
  | c :: cs => do
    let d ← offset r c
    let tail ← readLine r shang cs
    pure ((shang + d) :: tail)

def classes (r : Reading) (shang : SpelledPitch) (xs : List Char) : Option (List PitchClass12) :=
  (readLine r shang.chromatic xs).map fun line ↦ line.map fun p ↦ (p : PitchClass12)

theorem readLine_transpose (r : Reading) (s t : ℤ) (xs : List Char) :
    readLine r (t + s) xs = (readLine r s xs).map (List.map fun p ↦ t + p) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [readLine, readLine, ih]
    cases offset r c <;> cases readLine r s cs <;> simp [add_assoc]

theorem reject_unknown (r : Reading) (s : ℤ) (xs ys : List Char) (c : Char)
    (h : offset r c = none) : readLine r s (xs ++ c :: ys) = none := by
  induction xs with
  | nil => simp [readLine, h]
  | cons x xs ih => cases hx : offset r x <;> simp [readLine, hx, ih]

theorem zaoluopao :
    readLine .kunqu 62 ['工', '工'] = some [66, 66] ∧
    readLine .kunqu 62 ['合', '四'] = some [57, 59] ∧
    readLine .kunqu 62 ['合', '四'] ≠ readLine .kunqu 62 ['工', '工'] := by decide

theorem regional_readings :
    readLine .yuequ 60 ['乙', '上', '反'] = some [59, 60, 65] ∧
    readLine .kunqu 60 ['乙', '上', '凡'] = some [71, 60, 65] ∧
    classes .kunqu ⟨.C, 0, 4⟩ ['乙'] = classes .yuequ ⟨.C, 0, 4⟩ ['乙'] ∧
    readLine .yuequ 60 ['上', '凡'] = none := by decide +kernel

end Musiclib.Syntax.EastAsia.Gongche
