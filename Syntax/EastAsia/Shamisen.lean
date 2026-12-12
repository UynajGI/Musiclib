import Core.Pitch

namespace Musiclib.Syntax.EastAsia.Shamisen
open Musiclib.Core

def miyako (p : ℤ) : List ℤ := [p, p + 1, p + 5]

def miyakobushi (p : ℤ) : List ℤ := miyako p ++ miyako (p + 7)

theorem two_tetrachords (p : ℤ) :
    miyakobushi p = [p, p + 1, p + 5, p + 7, p + 8, p + 12] := by
  simp [miyakobushi, miyako, add_assoc]

def inMiyako (p : ℤ) (xs : List ℤ) : Bool :=
  decide (xs ≠ [] ∧ ∀ q ∈ xs, (q - p) % 12 ∈ miyakobushi 0)

structure Tuning where
  first : ℤ
  second : ℤ
  third : ℤ
  deriving DecidableEq

def hon (p : ℤ) : Tuning := ⟨p, p + 5, p + 12⟩
def niAgari (p : ℤ) : Tuning := ⟨p, p + 7, p + 12⟩
def sanSagari (p : ℤ) : Tuning := ⟨p, p + 5, p + 10⟩

inductive Course where
  | ichi | ni | san
  deriving DecidableEq

def raiseTone (t : Tuning) : Course → Tuning
  | .ichi => {t with first := t.first + 2}
  | .ni => {t with second := t.second + 2}
  | .san => {t with third := t.third + 2}

theorem kikkawa_modulation (p : ℤ) :
    raiseTone (hon p) .ni = niAgari p ∧
    raiseTone (niAgari p) .ichi = sanSagari (p + 2) ∧
    raiseTone (sanSagari (p + 2)) .san = hon (p + 2) := by
  simp [raiseTone, hon, niAgari, sanSagari, add_assoc]

def openPitch (t : Tuning) : Course → ℤ
  | .ichi => t.first
  | .ni => t.second
  | .san => t.third

structure Stop where
  course : Course
  height : ℕ
  deriving DecidableEq

def sound (t : Tuning) (x : Stop) : ℤ := openPitch t x.course + x.height

def jiutaSlide (t : Tuning) (x y : Stop) : Option (ℤ × ℤ) :=
  if x.course = y.course ∧ 0 < x.height ∧ 0 < y.height ∧ x.height ≠ y.height then
    some (sound t x, sound t y)
  else none

theorem slide_interval (t : Tuning) (x y : Stop) (a b : ℤ)
    (h : jiutaSlide t x y = some (a, b)) : b - a = (y.height : ℤ) - x.height := by
  unfold jiutaSlide at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq, sound, hc.1] at h
    omega
  · contradiction

def base : ℤ := SpelledPitch.chromatic ⟨.E, 0, 3⟩

theorem performance_examples :
    miyakobushi base = [52, 53, 57, 59, 60, 64] ∧
    inMiyako base (([⟨.ichi, 0⟩, ⟨.ichi, 1⟩, ⟨.ni, 0⟩, ⟨.san, 0⟩] : List Stop).map
      (sound (hon base))) = true ∧
    inMiyako base [52, 54, 57] = false ∧
    jiutaSlide (hon base) ⟨.ni, 3⟩ ⟨.ni, 2⟩ = some (60, 59) ∧
    jiutaSlide (hon base) ⟨.ni, 3⟩ ⟨.san, 2⟩ = none ∧
    jiutaSlide (hon base) ⟨.ni, 0⟩ ⟨.ni, 2⟩ = none := by decide +kernel

end Musiclib.Syntax.EastAsia.Shamisen
