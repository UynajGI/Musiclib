import Core.Time
import Math.Cognition.InfoTheory
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

namespace Musiclib.Expectation.Corpus
open Musiclib.Core Musiclib.Cognition.InfoTheory

def pitchClasses (v : Voice) : List PitchClass12 :=
  v.events.filterMap fun e ↦ match e with
    | .note p _ => some p.pitchClass
    | .rest _ => none

variable {α : Type*} [DecidableEq α]

def collect (ctx recent : List α) : List α → List α
  | [] => []
  | x :: xs =>
    let rest := collect ctx ((x :: recent).take ctx.length) xs
    if recent = ctx.reverse then x :: rest else rest

def successors (pieces : List (List α)) (ctx : List α) : List α :=
  pieces.flatMap (collect ctx [])

theorem empty_context (xs : List α) : collect [] [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect, ih]

theorem pool (pieces : List (List α)) : successors pieces [] = pieces.flatten := by
  induction pieces with
  | nil => rfl
  | cons x xs ih =>
    unfold successors at ih ⊢
    rw [List.flatMap_cons, empty_context, ih, List.flatten_cons]

def hits : List α → α → ℕ
  | [], _ => 0
  | y :: ys, x => (if y = x then 1 else 0) + hits ys x

theorem hits_append (xs ys : List α) (x : α) : hits (xs ++ ys) x = hits xs x + hits ys x := by
  induction xs with
  | nil => simp [hits]
  | cons y xs ih => simp [hits, ih, add_assoc]

def frequency (xs : List α) (x : α) : ℚ := (hits xs x : ℚ) / xs.length

def estimate (pieces : List (List α)) (ctx : List α) (x : α) : Option ℚ :=
  let xs := successors pieces ctx
  if xs = [] then none else some (frequency xs x)

theorem frequency_nonneg (xs : List α) (x : α) : 0 ≤ frequency xs x := by
  unfold frequency
  positivity

variable [Fintype α]

theorem sum_hits (xs : List α) : ∑ x, hits xs x = xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons y ys ih => simp [hits, Finset.sum_add_distrib, ih, Nat.add_comm]

theorem sum_frequency (xs : List α) (h : xs ≠ []) : ∑ x, frequency xs x = 1 := by
  have hn : xs.length ≠ 0 := by simpa using h
  unfold frequency
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_hits, div_self (by exact_mod_cast hn)]

def variation (xs ys : List α) : ℚ := (∑ x, |frequency xs x - frequency ys x|) / 2

theorem variation_self (xs : List α) : variation xs xs = 0 := by simp [variation]

theorem variation_bounds (xs ys : List α) (hx : xs ≠ []) (hy : ys ≠ []) :
    0 ≤ variation xs ys ∧ variation xs ys ≤ 1 := by
  have h (x : α) : |frequency xs x - frequency ys x| ≤ frequency xs x + frequency ys x := by
    have := frequency_nonneg xs x
    have := frequency_nonneg ys x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ h x)
  rw [Finset.sum_add_distrib, sum_frequency xs hx, sum_frequency ys hy] at hs
  unfold variation
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num), by linarith⟩

noncomputable def empirical (xs : List α) (h : xs ≠ []) : Distribution α where
  prob x := (frequency xs x : ℝ)
  nonneg x := by exact_mod_cast frequency_nonneg xs x
  total := by exact_mod_cast sum_frequency xs h

noncomputable def observed (xs : List α) : Option (Distribution α) :=
  if h : xs = [] then none else some (empirical xs h)

noncomputable def train (order : ℕ) (pieces : List (List α)) (prior : Distribution α) :
    ContextModel α where
  maxOrder := order
  fallback := (observed pieces.flatten).getD prior
  lookup ctx := observed (successors pieces ctx)

theorem seen_first_order (pieces : List (List α)) (prior : Distribution α) (hist : List α)
    (x y : α) (h : successors pieces [x] ≠ []) :
    conditional (train 1 pieces prior) (hist ++ [x]) y =
      (frequency (successors pieces [x]) y : ℝ) := by
  simp [conditional, predict, train, backoff, observed, h, empirical]

theorem unseen_first_order (pieces : List (List α)) (prior : Distribution α) (hist : List α)
    (x : α) (h : successors pieces [x] = []) :
    predict (train 1 pieces prior) (hist ++ [x]) = (observed pieces.flatten).getD prior := by
  simp [predict, train, backoff, h, observed]

theorem style_support_gap {xs ys : List α} (hx : xs ≠ []) (hy : ys ≠ []) (x : α)
    (ha : 0 < hits xs x) (hb : hits ys x = 0) :
    crossEntropy (empirical xs hx) (empirical ys hy) = ⊤ ∧
      kl (empirical xs hx) (empirical ys hy) = ⊤ := by
  apply missing_support (x := x)
  · have hn : 0 < xs.length := List.length_pos_iff.mpr hx
    have hp : 0 < frequency xs x := by unfold frequency; positivity
    change 0 < (frequency xs x : ℝ)
    exact_mod_cast hp
  · simp [empirical, frequency, hb]

def cadenceA : List (List PitchClass12) := [[7, 0, 7, 0, 9]]
def cadenceB : List (List PitchClass12) := [[7, 9, 7, 0, 0]]

theorem same_tonic_rate : estimate cadenceA [] 0 = some (2 / 5) ∧
    estimate cadenceB [] 0 = some (2 / 5) := by decide +kernel

theorem different_dominant_context : estimate cadenceA [7] 0 = some 1 ∧
    estimate cadenceB [7] 0 = some (1 / 2) := by decide +kernel

theorem unseen_vs_zero : estimate cadenceA [11] 9 = none ∧
    estimate cadenceA [7] 9 = some 0 := by decide +kernel

theorem separate_pieces : estimate ([[0, 7], [0]] : List (List PitchClass12)) [7] 0 = none := by
  decide +kernel

end Musiclib.Expectation.Corpus
