import Math.Tuning.Basic
import Mathlib.Data.Fin.VecNotation

namespace Musiclib.Syntax.EastAsia.Qin
open Musiclib.Math.Tuning

abbrev StringNo := Fin 7
abbrev Hui := Fin 13
abbrev Tuning := StringNo → Ratio

def zheng : Tuning :=
  ![1, ⟨9/8, by norm_num⟩, ⟨4/3, by norm_num⟩, ⟨3/2, by norm_num⟩,
    ⟨27/16, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9/4, by norm_num⟩]

def node : Hui → ℚ := ![1/8, 1/6, 1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 5/6, 7/8]

def mirror (h : Hui) : Hui := ⟨12 - h.val, by omega⟩

theorem mirror_node : ∀ h : Hui, node (mirror h) + node h = 1 ∧
    (node (mirror h)).den = (node h).den := by decide +kernel

inductive Finger where
  | thumb | index | middle | ring
  deriving DecidableEq

inductive Stroke where
  | inward | outward
  deriving DecidableEq

def rightHand : Char → Option (Finger × Stroke)
  | '擘' => some (.thumb, .inward)
  | '托' => some (.thumb, .outward)
  | '抹' => some (.index, .inward)
  | '挑' => some (.index, .outward)
  | '勾' => some (.middle, .inward)
  | '剔' => some (.middle, .outward)
  | '打' => some (.ring, .inward)
  | '摘' => some (.ring, .outward)
  | _ => none

inductive Contact where
  | loose
  | press (finger : Finger) (hui : Hui)
  | touch (finger : Finger) (hui : Hui)
  deriving DecidableEq

structure Sign where
  course : StringNo
  left : Contact
  right : Finger × Stroke
  deriving DecidableEq

def readSign (left : Contact) (stroke : Char) : ℕ → Option Sign
  | 0 => none
  | n + 1 => if h : n < 7 then (rightHand stroke).map fun hand ↦ ⟨⟨n, h⟩, left, hand⟩
    else none

def factor : Contact → ℚ
  | .loose => 1
  | .press _ h => (node h)⁻¹
  | .touch _ h => (node h).den

def sound (t : Tuning) (s : Sign) : ℚ := (t s.course).val * factor s.left

def retune (t : Tuning) (adjust : StringNo → Ratio) : Tuning := fun i ↦ adjust i * t i

theorem sound_retune (t : Tuning) (adjust : StringNo → Ratio) (s : Sign) :
    sound (retune t adjust) s = (adjust s.course).val * sound t s := by
  change (adjust s.course).val * (t s.course).val * factor s.left = _
  exact mul_assoc _ _ _

theorem mirror_harmonic (t : Tuning) (s : Sign) (f : Finger) (h : Hui) :
    sound t { s with left := .touch f (mirror h) } = sound t { s with left := .touch f h } := by
  simp only [sound, factor, (mirror_node h).2]

theorem pressed_length (t : Tuning) (s : Sign) (f : Finger) (h : Hui) :
    sound t { s with left := .press f h } * node h = (t s.course).val := by
  have hn : ∀ i : Hui, node i ≠ 0 := by decide +kernel
  simp only [sound, factor, mul_assoc, inv_mul_cancel₀ (hn h), mul_one]

theorem meian_example :
    (readSign (.press .thumb 8) '勾' 2).map (sound zheng) = some (27/16) ∧
    (readSign (.press .thumb 8) '勾' 2).map (sound zheng) =
      (readSign .loose '挑' 5).map (sound zheng) ∧
    (readSign (.touch .thumb 8) '勾' 2).map (sound zheng) = some (27/8) ∧
    readSign .loose '挑' 8 = none ∧ readSign .loose '吟' 1 = none := by decide +kernel

theorem different_contacts :
    factor (.press .index 10) = 5/4 ∧ factor (.touch .index 10) = 5 ∧
    factor (.press .index 10) ≠ factor (.press .index (mirror 10)) := by decide +kernel

end Musiclib.Syntax.EastAsia.Qin
