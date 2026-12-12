import Core.Time
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

namespace Musiclib.Expectation.Segmentation
open Musiclib.Core

structure Tone where
  pitch : SpelledPitch
  duration : Duration
  restBefore : Duration
  deriving DecidableEq

def tones (silence : Duration) : List Event → List Tone
  | [] => []
  | .rest d :: es => tones (silence + d) es
  | .note p d :: es => ⟨p, d, silence⟩ :: tones 0 es

structure Cues where
  pitch : ℚ
  ioi : ℚ
  rest : ℚ
  deriving DecidableEq

def gap (a b : Tone) : Cues :=
  ⟨min 12 ((Interval.between a.pitch b.pitch).chromatic.natAbs : ℚ),
   min 4 ((a.duration : ℚ) + b.restBefore), min 4 (b.restBefore : ℚ)⟩

def intervals (xs : List Tone) : List Cues := List.zipWith gap xs xs.tail

def contrast (x y : ℚ) : ℚ := |x - y| / (x + y)

def strength (x y z : ℚ) : ℚ := y * (contrast x y + contrast y z)

theorem contrast_symm (x y : ℚ) : contrast x y = contrast y x := by
  rw [contrast, contrast, abs_sub_comm, add_comm x y]

theorem contrast_le_one {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) : contrast x y ≤ 1 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · simp [contrast, ← h]
  rw [contrast, div_le_iff₀ h, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem steady (x : ℚ) : strength x x x = 0 := by simp [strength, contrast]

theorem isolated_peak {x y : ℚ} (hx : 0 ≤ x) (h : x < y) :
    strength x x y < strength x y x ∧ strength y x x < strength x y x := by
  have hp : 0 < contrast x y :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr h.ne)) (by linarith)
  have hz : contrast x x = 0 := by simp [contrast]
  simp only [strength, contrast_symm y x, hz, zero_add, add_zero]
  constructor <;> nlinarith [mul_pos (sub_pos.mpr h) hp, mul_nonneg hx hp.le]

variable {α β : Type*}

def scan (f : α → α → α → β) (prev : α) : List α → List β
  | [] => []
  | x :: xs => f prev x (xs.head?.getD x) :: scan f x xs

def windows (f : α → α → α → β) : List α → List β
  | [] => []
  | x :: xs => scan f x (x :: xs)

theorem scan_length (f : α → α → α → β) (prev : α) (xs : List α) :
    (scan f prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

theorem windows_length (f : α → α → α → β) (xs : List α) :
    (windows f xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => exact scan_length f x (x :: xs)

def localCues (a b c : Cues) : Cues :=
  ⟨strength a.pitch b.pitch c.pitch, strength a.ioi b.ioi c.ioi, strength a.rest b.rest c.rest⟩

def maxima (xs : List Cues) : Cues :=
  xs.foldr (fun x y ↦ ⟨max x.pitch y.pitch, max x.ioi y.ioi, max x.rest y.rest⟩) ⟨0, 0, 0⟩

def combine (peak x : Cues) : ℚ :=
  (x.pitch / peak.pitch + 2 * (x.ioi / peak.ioi) + x.rest / peak.rest) / 4

def profile (xs : List Tone) : List ℚ :=
  let raw := windows localCues (intervals xs)
  raw.map (combine (maxima raw))

def cuts (xs : List Tone) : List Bool :=
  windows (fun x y z ↦ decide (x < y ∧ z < y)) (profile xs)

theorem cuts_length (xs : List Tone) : (cuts xs).length = xs.length - 1 := by
  simp only [cuts, profile, intervals, windows_length, List.length_map, List.length_zipWith,
    List.length_tail]
  omega

def attach (cut : Bool) (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | y :: ys => if cut then [x] :: y :: ys else (x :: y) :: ys

def splitAtCuts (flags : List Bool) : List α → List (List α)
  | [] => []
  | x :: xs => attach (flags.head?.getD false) x (splitAtCuts flags.tail xs)

def phrases (v : Voice) : List (List Tone) :=
  let xs := tones 0 v.events
  splitAtCuts (cuts xs) xs

theorem flatten_attach (b : Bool) (x : α) (ys : List (List α)) :
    (attach b x ys).flatten = x :: ys.flatten := by
  cases ys <;> cases b <;> simp [attach]

theorem flatten_splitAtCuts (flags : List Bool) (xs : List α) :
    (splitAtCuts flags xs).flatten = xs := by
  induction xs generalizing flags with
  | nil => rfl
  | cons x xs ih => rw [splitAtCuts, flatten_attach, ih]

theorem flatten_phrases (v : Voice) : (phrases v).flatten = tones 0 v.events :=
  flatten_splitAtCuts _ _

def wholeToneLine (middle : List Event) : Voice :=
  ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 1] ++ middle ++
    [.note ⟨.E, 0, 4⟩ 1, .note ⟨.F, 1, 4⟩ 1]⟩

theorem uninterrupted_line : (phrases (wholeToneLine [])).map List.length = [4] := by
  decide +kernel

theorem divided_line :
    (phrases (wholeToneLine [.rest 1])).map List.length = [2, 2] := by decide +kernel

end Musiclib.Expectation.Segmentation
